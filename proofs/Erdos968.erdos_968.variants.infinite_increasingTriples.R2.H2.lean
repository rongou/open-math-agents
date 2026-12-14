import OMAReductions.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2

/-!
Linnik's least-prime theorem, adapted from Paul Pollack, The Missing Lin(ni)k,
and its accompanying Lean formalization by OpenAI Codex:
https://github.com/twonth/missing-linnik-lean

The proof combines a quadratic-character estimate from a triangular determinant
with two- and three-term Selberg symmetry estimates in a reduced residue class.
The character estimate excludes concentration on a quadratic character, and the
symmetry estimates then force a prime below a fixed power of the modulus.
-/

-- Step Erdos968.erdos_968.variants.infinite_increasingTriples.R2.H2
-- Credit: @apullin

namespace MissingLinnik

-- Mathlib v4.33 states the quadratic field criterion in terms of roots.
noncomputable instance quadraticFieldOfNonsquare {K : Type*} [Field K] {d : K}
    [h : Fact (¬ IsSquare d)] : Field (QuadraticAlgebra K d 0) := by
  letI : Fact (∀ r : K, r ^ 2 ≠ d + 0 * r) := ⟨fun r hr =>
    h.out ⟨r, by simpa [pow_two] using hr.symm⟩⟩
  infer_instance

private theorem sum_log_factorial (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

private theorem log_factorial_lower (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn' hn)
    rw [Real.log_div hn'.ne' hn.ne'] at hlog
    have hstep := mul_le_mul_of_nonneg_left hlog hn.le
    have hcancel := div_mul_cancel₀ ((n : ℝ) + 1) hn.ne'
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul hn'.ne' (by positivity)]
    nlinarith only [ih, hstep, hcancel]

end MissingLinnik

/- MissingLinnik.DeterminantDivisibility -/
section

namespace MissingLinnik

open scoped BigOperators

theorem product_row_factors_dvd_det {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (a : ι → R)
    (h : ∀ i j, a i ∣ M i j) : (∏ i, a i) ∣ M.det := by
  classical
  choose N hN using h
  have hM : M = Matrix.of (fun i j => a i * N i j) := by
    ext i j
    exact hN i j
  have hdet : M.det = (∏ i, a i) * (Matrix.of N).det := by
    rw [hM]
    exact Matrix.det_mul_column a (Matrix.of N)
  rw [hdet]
  exact dvd_mul_right _ _

theorem row_prime_powers_dvd_det {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (p : R) (h : ι → ℕ)
    (hrow : ∀ i j, p ^ h i ∣ M i j) : p ^ (∑ i, h i) ∣ M.det := by
  simpa only [Finset.prod_pow_eq_pow_sum] using
    product_row_factors_dvd_det M (fun i => p ^ h i) hrow

theorem dvd_iterate_derivative_mul {R : Type*} [CommRing R]
    (a z : R) (P Q : Polynomial R)
    (hP : ∀ j : ℕ, a ∣ (Polynomial.derivative^[j] P).eval z) (n : ℕ) :
    a ∣ (Polynomial.derivative^[n] (P * Q)).eval z := by
  rw [Polynomial.iterate_derivative_mul]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
    nsmul_eq_mul]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hP (n - j)) _) _

theorem pow_dvd_iterate_derivative_pow {R : Type*} [CommRing R]
    (a z : R) (P : Polynomial R)
    (hP : ∀ j : ℕ, a ∣ (Polynomial.derivative^[j] P).eval z) (h n : ℕ) :
    a ^ h ∣ (Polynomial.derivative^[n] (P ^ h)).eval z := by
  induction h generalizing n with
  | zero => simp
  | succ h ih =>
    rw [pow_succ P h, Polynomial.iterate_derivative_mul]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
      nsmul_eq_mul]
    apply Finset.dvd_sum
    intro j _
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (ih (n - j)) (hP j)) _

theorem frobenius_polynomial_derivatives_dvd {R : Type*} [CommRing R]
    (p : ℕ) (z w : R) (hf : (p : R) ∣ z ^ p - w) (n : ℕ) :
    (p : R) ∣ (Polynomial.derivative^[n]
      ((Polynomial.X : Polynomial R) ^ p - Polynomial.C w)).eval z := by
  cases n with
  | zero => simpa using hf
  | succ n =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
      Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    exact dvd_mul_right _ _

theorem modified_row_derivatives_dvd {R : Type*} [CommRing R]
    (p : ℕ) (z w : R) (hf : (p : R) ∣ z ^ p - w)
    (Q : Polynomial R) (h n : ℕ) :
    (p : R) ^ h ∣ (Polynomial.derivative^[n]
      (((Polynomial.X : Polynomial R) ^ p - Polynomial.C w) ^ h * Q)).eval z := by
  apply dvd_iterate_derivative_mul
  intro j
  exact pow_dvd_iterate_derivative_pow (p : R) z _
    (frobenius_polynomial_derivatives_dvd p z w hf) h j

end MissingLinnik

end

/- MissingLinnik.GradedTriangular -/
section

namespace MissingLinnik

theorem det_eq_one_of_degree_lower {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (U : Matrix ι ι R) (degree : ι → ℕ)
    (hdiag : ∀ i, U i i = 1)
    (hlower : ∀ i j, i ≠ j → degree i ≤ degree j → U i j = 0) : U.det = 1 := by
  classical
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hdiag]
  · intro σ _ hσ
    have hz : ∃ i, U (σ i) i = 0 := by
      by_contra hn
      push Not at hn
      have hle (i : ι) : degree i ≤ degree (σ i) := by
        by_cases he : σ i = i
        · simp [he]
        · exact Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hn i (hlower _ _ he h)))
      have hex : ∃ i, σ i ≠ i := by
        by_contra hh
        push Not at hh
        apply hσ
        ext i
        exact hh i
      obtain ⟨i, hi⟩ := hex
      have hlt : degree i < degree (σ i) :=
        Nat.lt_of_not_ge (fun h => hn i (hlower _ _ hi h))
      have hs := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hle j)
        ⟨i, Finset.mem_univ i, hlt⟩
      simpa [Equiv.sum_comp σ] using hs
    obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (f := fun j => U (σ j) j) (Finset.mem_univ i) hi, mul_zero]
  · simp

end MissingLinnik

end

/- MissingLinnik.RowDifference -/
section

namespace MissingLinnik

def rowDifference {V : Type*} [Sub V] (p : ℕ) (B : ℕ → ℕ → V) :
    ℕ → ℕ → ℕ → V
  | 0, r, s => B r s
  | h + 1, r, s => rowDifference p B h r s - rowDifference p B h (r - p) (s + 1)

def rowDifferenceCoeff {K : Type*} [Ring K] (p : ℕ) (h r s u v : ℕ) : K :=
  rowDifference p (fun r s => if r = u ∧ s = v then 1 else 0) h r s

theorem rowDifferenceCoeff_zero_of_lt {K : Type*} [Ring K]
    (p h r s u v : ℕ) (hr : r < u) :
    rowDifferenceCoeff (K := K) p h r s u v = 0 := by
  induction h generalizing r s with
  | zero => simp [rowDifferenceCoeff, rowDifference, Nat.ne_of_lt hr]
  | succ h ih =>
    change rowDifferenceCoeff p h r s u v - rowDifferenceCoeff p h (r-p) (s+1) u v = 0
    rw [ih r s hr, ih (r-p) (s+1) (lt_of_le_of_lt (Nat.sub_le _ _) hr), sub_self]

theorem rowDifferenceCoeff_at_or_above {K : Type*} [Ring K]
    (p h r s u v : ℕ) (hp : 0 < p) (hpr : p * h ≤ r) (hru : r ≤ u) :
    rowDifferenceCoeff (K := K) p h r s u v = if r = u ∧ s = v then 1 else 0 := by
  induction h generalizing r s with
  | zero => rfl
  | succ h ih =>
    have hpR : p ≤ r := by rw [Nat.mul_succ] at hpr; omega
    have hh : p * h ≤ r := by rw [Nat.mul_succ] at hpr; omega
    change rowDifferenceCoeff p h r s u v - rowDifferenceCoeff p h (r-p) (s+1) u v = _
    rw [ih r s hh hru, rowDifferenceCoeff_zero_of_lt p h (r-p) (s+1) u v (by omega), sub_zero]

theorem rowDifference_eq_sum {K : Type*} [CommRing K]
    (p h r s R S : ℕ) (B : ℕ → ℕ → K)
    (hr : r < R) (hs : s + h < S) :
    rowDifference p B h r s =
      ∑ i : Fin R × Fin S, rowDifferenceCoeff p h r s i.1.val i.2.val * B i.1.val i.2.val := by
  classical
  induction h generalizing r s with
  | zero =>
    simp only [rowDifference, rowDifferenceCoeff]
    rw [Finset.sum_eq_single (⟨r, hr⟩, ⟨s, by omega⟩)]
    · simp
    · intro i _ hi
      have hn : ¬(r = i.1.val ∧ s = i.2.val) := by
        rintro ⟨hu, hv⟩
        apply hi
        exact Prod.ext (Fin.ext hu.symm) (Fin.ext hv.symm)
      simp [hn]
    · simp
  | succ h ih =>
    change rowDifference p B h r s - rowDifference p B h (r-p) (s+1) = _
    rw [ih r s hr (by omega), ih (r-p) (s+1) (by omega) (by omega), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [rowDifferenceCoeff, rowDifference]
    ring

theorem rowDifference_polynomial {K : Type*} [CommRing K]
    (p h r s : ℕ) (w : K) (hr : p * h ≤ r) :
    rowDifference p (fun r s => (Polynomial.X : Polynomial K) ^ r * Polynomial.C (w ^ s)) h r s =
      (Polynomial.X ^ p - Polynomial.C w) ^ h *
        Polynomial.X ^ (r - p * h) * Polynomial.C (w ^ s) := by
  induction h generalizing r s with
  | zero => simp [rowDifference]
  | succ h ih =>
    have hh : p * h ≤ r := by rw [Nat.mul_succ] at hr; omega
    have hh' : p * h ≤ r - p := by rw [Nat.mul_succ] at hr; omega
    have he : r - p * h = p + (r - p * (h + 1)) := by rw [Nat.mul_succ] at *; omega
    have he' : r - p - p * h = r - p * (h + 1) := by omega
    rw [rowDifference, ih r s hh, ih (r-p) (s+1) hh', he, he', pow_add,
      pow_succ w s, Polynomial.C_mul, pow_succ]
    ring

theorem det_rowDifference {K : Type*} [CommRing K]
    (p R S : ℕ) (B : ℕ → ℕ → (Fin R × Fin S) → K)
    (h : (Fin R × Fin S) → ℕ) (hp : 0 < p)
    (hr : ∀ i, p * h i ≤ i.1.val) (hs : ∀ i, i.2.val + h i < S) :
    (Matrix.of (fun i j => rowDifference p (fun r s => B r s j) (h i) i.1.val i.2.val)).det =
      (Matrix.of (fun i j => B i.1.val i.2.val j)).det := by
  classical
  let U : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
    Matrix.of (fun i j => rowDifferenceCoeff p (h i) i.1.val i.2.val j.1.val j.2.val)
  have hU : U.det = 1 := by
    apply det_eq_one_of_degree_lower U (fun i => i.1.val)
    · intro i
      simp [U, rowDifferenceCoeff_at_or_above p (h i) i.1.val i.2.val
        i.1.val i.2.val hp (hr i) le_rfl]
    · intro i j hij hdeg
      change rowDifferenceCoeff p (h i) i.1.val i.2.val j.1.val j.2.val = 0
      rw [rowDifferenceCoeff_at_or_above p (h i) i.1.val i.2.val
        j.1.val j.2.val hp (hr i) hdeg]
      split_ifs with he
      · exact (hij (Prod.ext (Fin.ext he.1) (Fin.ext he.2))).elim
      · rfl
  have heq : Matrix.of (fun i j => rowDifference p (fun r s => B r s j) (h i) i.1.val i.2.val) =
      U * Matrix.of (fun i j => B i.1.val i.2.val j) := by
    apply Matrix.ext
    intro i j
    exact rowDifference_eq_sum p (h i) i.1.val i.2.val R S
      (fun r s => B r s j) i.1.isLt (hs i)
  rw [heq, Matrix.det_mul, hU, one_mul]

end MissingLinnik

end

/- MissingLinnik.JetDeterminant -/
section

namespace MissingLinnik

noncomputable def monomialJet {K : Type*} [CommRing K]
    (z w : K) (j r s : ℕ) : K :=
  (Polynomial.derivative^[j] ((Polynomial.X : Polynomial K) ^ r)).eval z * w ^ s

theorem map_monomialJet {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (z w : K) (j r s : ℕ) :
    f (monomialJet z w j r s) = monomialJet (f z) (f w) j r s := by
  unfold monomialJet
  rw [map_mul, map_pow]
  congr 1
  rw [← Polynomial.eval_map_apply, ← Polynomial.iterate_derivative_map]
  simp

theorem rowDifference_monomialJet {K : Type*} [CommRing K]
    (p h r s j : ℕ) (z w : K) :
    rowDifference p (monomialJet z w j) h r s =
      (Polynomial.derivative^[j]
        (rowDifference p (fun r s => (Polynomial.X : Polynomial K) ^ r * Polynomial.C (w ^ s))
          h r s)).eval z := by
  induction h generalizing r s with
  | zero =>
    simp only [rowDifference, monomialJet]
    rw [mul_comm (Polynomial.X ^ r), Polynomial.iterate_derivative_C_mul]
    simp [mul_comm]
  | succ h ih =>
    simp only [rowDifference, Polynomial.iterate_derivative_sub, Polynomial.eval_sub, ih]

theorem rowDifference_monomialJet_dvd {K : Type*} [CommRing K]
    (p h r s j : ℕ) (z w : K) (hr : p * h ≤ r) (hf : (p : K) ∣ z ^ p - w) :
    (p : K) ^ h ∣ rowDifference p (monomialJet z w j) h r s := by
  rw [rowDifference_monomialJet, rowDifference_polynomial p h r s w hr, mul_assoc]
  exact modified_row_derivatives_dvd p z w hf _ h j

theorem prime_power_dvd_jet_determinant {K : Type*} [CommRing K]
    (p R S : ℕ) (z w : (Fin R × Fin S) → K) (j : (Fin R × Fin S) → ℕ)
    (h : (Fin R × Fin S) → ℕ) (hp : 0 < p)
    (hr : ∀ i, p * h i ≤ i.1.val) (hs : ∀ i, i.2.val + h i < S)
    (hf : ∀ c, (p : K) ∣ z c ^ p - w c) :
    (p : K) ^ (∑ i, h i) ∣
      (Matrix.of (fun i c => monomialJet (z c) (w c) (j c) i.1.val i.2.val)).det := by
  let B := fun r s c => monomialJet (z c) (w c) (j c) r s
  rw [← det_rowDifference p R S B h hp hr hs]
  apply row_prime_powers_dvd_det
  intro i c
  exact rowDifference_monomialJet_dvd p (h i) i.1.val i.2.val (j c)
    (z c) (w c) (hr i) (hf c)

end MissingLinnik

end

/- MissingLinnik.Frobenius -/
section

namespace MissingLinnik

open scoped QuadraticAlgebra

noncomputable def quadraticReduction (p : ℕ) (d : ℤ) :
    Zsqrtd d →+* QuadraticAlgebra (ZMod p) (d : ZMod p) 0 where
  toFun x := ⟨(x.re : ZMod p), (x.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem integer_dvd_quadratic_iff {d : ℤ} (p : ℕ) (x : Zsqrtd d) :
    (p : Zsqrtd d) ∣ x ↔ (p : ℤ) ∣ x.re ∧ (p : ℤ) ∣ x.im := by
  constructor
  · rintro ⟨y, rfl⟩
    constructor
    · simp
    · simp
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨⟨u, v⟩, ?_⟩
    ext <;> simp [hu, hv]

theorem quadraticReduction_eq_zero_iff (p : ℕ) (d : ℤ) (x : Zsqrtd d) :
    quadraticReduction p d x = 0 ↔ (p : Zsqrtd d) ∣ x := by
  rw [integer_dvd_quadratic_iff]
  simp [QuadraticAlgebra.ext_iff, quadraticReduction,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem quadraticReduction_star (p : ℕ) (d : ℤ) (x : Zsqrtd d) :
    quadraticReduction p d (star x) = star (quadraticReduction p d x) := by
  ext <;> simp [quadraticReduction]

theorem quadratic_frobenius_eq_star (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (d : ℤ) (hd : legendreSym p d = -1)
    (x : QuadraticAlgebra (ZMod p) (d : ZMod p) 0) : x ^ p = star x := by
  let K := QuadraticAlgebra (ZMod p) (d : ZMod p) 0
  let root : K := QuadraticAlgebra.omega
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  let : CharP K p := charP_of_injective_algebraMap
    QuadraticAlgebra.algebraMap_injective p
  have hpodd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two Fact.out hp2
    omega
  have hpdecomp : p = 2 * (p / 2) + 1 := by omega
  have hdPow : (d : ZMod p) ^ (p / 2) = -1 := by
    rw [← legendreSym.eq_pow p d, hd]
    simp
  have hωsq : root ^ 2 = φ (d : ZMod p) := by
    ext <;> simp [root, φ, K, pow_two, QuadraticAlgebra.omega]
  have hω : root ^ p = -root := by
    calc
      root ^ p = (root ^ 2) ^ (p / 2) * root := by
        rw [← pow_mul, ← pow_succ, ← hpdecomp]
      _ = φ ((d : ZMod p) ^ (p / 2)) * root := by rw [hωsq, map_pow]
      _ = -root := by rw [hdPow, map_neg, map_one, neg_one_mul]
  have hφ : ∀ a : ZMod p, φ a ^ p = φ a := by
    intro a
    rw [← map_pow, ZMod.pow_card]
  have hx : x = φ x.re + φ x.im * root := by
    ext <;> simp [φ, root, K]
  rw [hx, add_pow_char, mul_pow, hφ, hφ, hω]
  ext <;> simp [φ, root, K]

theorem inert_frobenius_congruence (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (d : ℤ) (hd : legendreSym p d = -1) (x : Zsqrtd d) :
    (p : Zsqrtd d) ∣ x ^ p - star x := by
  rw [← quadraticReduction_eq_zero_iff p d]
  rw [map_sub, map_pow, quadraticReduction_star]
  exact sub_eq_zero.mpr (quadratic_frobenius_eq_star p hp2 d hd _)

end MissingLinnik

end

/- MissingLinnik.VanDijkPolynomial -/
section

namespace MissingLinnik.VanDijk

open scoped BigOperators

theorem exponent_injective {p R S : ℕ} (hp : 0 < p) (hR : R ≤ p) :
    Function.Injective (fun i : Fin R × Fin S => i.1.val + p * i.2.val) := by
  intro i j h
  change i.1.val + p * i.2.val = j.1.val + p * j.2.val at h
  have hi : i.1.val < p := i.1.isLt.trans_le hR
  have hj : j.1.val < p := j.1.isLt.trans_le hR
  have hr : i.1.val = j.1.val := by
    have hh := congrArg (fun n => n % p) h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hh
  have hs : i.2.val = j.2.val := by
    rw [hr] at h
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
  exact Prod.ext (Fin.ext hr) (Fin.ext hs)

theorem exponent_lt {p R S : ℕ} (hR : R ≤ p) (i : Fin R × Fin S) :
    i.1.val + p * i.2.val < p * S := by
  calc
    i.1.val + p * i.2.val < p + p * i.2.val :=
      Nat.add_lt_add_right (i.1.isLt.trans_le hR) _
    _ = p * (i.2.val + 1) := by ring
    _ ≤ p * S := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt i.2.isLt)

theorem multiplicity_card_le_degree {K : Type*} [Field K]
    (G : Polynomial K) (t : Finset K) {S : ℕ} (hS : 0 < S)
    (hm : ∀ a ∈ t, S ≤ G.rootMultiplicity a) :
    t.card * S ≤ G.natDegree := by
  classical
  have ht : t ⊆ G.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, Polynomial.count_roots]
    exact hS.trans_le (hm a ha)
  calc
    t.card * S = ∑ a ∈ t, S := by simp
    _ ≤ ∑ a ∈ t, G.roots.count a := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [Polynomial.count_roots] using hm a ha
    _ ≤ ∑ a ∈ G.roots.toFinset, G.roots.count a :=
      Finset.sum_le_sum_of_subset ht
    _ = G.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ G.natDegree := Polynomial.card_roots' _

theorem eq_zero_of_derivatives_vanish {K : Type*} [Field K]
    (G : Polynomial K) (t : Finset K) {S : ℕ} (hS : 0 < S)
    (hfac : ((S - 1).factorial : K) ≠ 0)
    (hv : ∀ a ∈ t, ∀ j < S, (Polynomial.derivative^[j] G).eval a = 0)
    (hdeg : G.natDegree < t.card * S) : G = 0 := by
  by_contra hG
  have hm : ∀ a ∈ t, S ≤ G.rootMultiplicity a := by
    intro a ha
    have hh := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
      hG (fun j hj => hv a ha j (by omega))
      (mem_nonZeroDivisors_iff_ne_zero.mpr hfac)
    omega
  exact (not_lt_of_ge (multiplicity_card_le_degree G t hS hm)) hdeg

noncomputable def encodedPolynomial {K : Type*} [Field K] (p R S : ℕ)
    (c : Fin R × Fin S → K) : Polynomial K :=
  ∑ i, Polynomial.monomial (i.1.val + p * i.2.val) (c i)

theorem coeff_encodedPolynomial {K : Type*} [Field K] {p R S : ℕ}
    (hp : 0 < p) (hR : R ≤ p) (c : Fin R × Fin S → K) (i : Fin R × Fin S) :
    (encodedPolynomial p R S c).coeff (i.1.val + p * i.2.val) = c i := by
  classical
  simp only [encodedPolynomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have he : j.1.val + p * j.2.val ≠ i.1.val + p * i.2.val := by
      intro he
      exact hji (exponent_injective hp hR he)
    simp [Polynomial.coeff_monomial, he]
  · simp

theorem encodedPolynomial_natDegree_lt {K : Type*} [Field K] {p R S : ℕ}
    (hp : 0 < p) (hS : 0 < S) (hR : R ≤ p) (c : Fin R × Fin S → K) :
    (encodedPolynomial p R S c).natDegree < p * S := by
  have hpos : 0 < p * S := Nat.mul_pos hp hS
  apply lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_)
    (Nat.sub_lt hpos (by decide : 0 < 1))
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (exponent_lt hR i))

theorem coefficients_zero_of_encoded_derivatives_vanish {K : Type*} [Field K]
    {p R S : ℕ} (hp : 0 < p) (hS : 0 < S) (hR : R ≤ p)
    (c : Fin R × Fin S → K) (t : Finset K) (ht : p ≤ t.card)
    (hfac : ((S - 1).factorial : K) ≠ 0)
    (hv : ∀ a ∈ t, ∀ j < S,
      (Polynomial.derivative^[j] (encodedPolynomial p R S c)).eval a = 0) :
    ∀ i, c i = 0 := by
  have hdeg : (encodedPolynomial p R S c).natDegree < t.card * S :=
    (encodedPolynomial_natDegree_lt hp hS hR c).trans_le (Nat.mul_le_mul_right S ht)
  have hz := eq_zero_of_derivatives_vanish (encodedPolynomial p R S c) t hS hfac hv hdeg
  intro i
  have hh := congrArg (fun G : Polynomial K => G.coeff (i.1.val + p * i.2.val)) hz
  simpa only [coeff_encodedPolynomial hp hR, Polynomial.coeff_zero] using hh

end MissingLinnik.VanDijk

end

/- MissingLinnik.VanDijkGrid -/
section

namespace MissingLinnik.VanDijk

open scoped BigOperators QuadraticAlgebra

noncomputable def gridPoint (p M : ℕ) (d : ℤ) (i : Fin M × Fin M) :
    QuadraticAlgebra (ZMod p) (d : ZMod p) 0 := ⟨i.1.val, i.2.val⟩

theorem gridPoint_injective {p M : ℕ} (d : ℤ) (hM : M ≤ p) :
    Function.Injective (gridPoint p M d) := by
  intro i j h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  have hre' := congrArg ZMod.val hre
  have him' := congrArg ZMod.val him
  simp only [gridPoint, ZMod.val_natCast_of_lt (i.1.isLt.trans_le hM),
    ZMod.val_natCast_of_lt (j.1.isLt.trans_le hM)] at hre'
  simp only [gridPoint, ZMod.val_natCast_of_lt (i.2.isLt.trans_le hM),
    ZMod.val_natCast_of_lt (j.2.isLt.trans_le hM)] at him'
  exact Prod.ext (Fin.ext hre') (Fin.ext him')

noncomputable def grid (p M : ℕ) (d : ℤ) :
    Finset (QuadraticAlgebra (ZMod p) (d : ZMod p) 0) := by
  classical
  exact Finset.univ.image (gridPoint p M d)

theorem grid_card {p M : ℕ} (d : ℤ) (hM : M ≤ p) :
    (grid p M d).card = M * M := by
  classical
  rw [grid, Finset.card_image_of_injective _ (gridPoint_injective d hM)]
  simp

theorem factorial_cast_ne_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {n : ℕ} (hn : n < p) : (n.factorial : K) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff K p, Nat.Prime.dvd_factorial Fact.out]
  omega

theorem grid_coefficients_zero (p M R S : ℕ) (d : ℤ) [Fact p.Prime]
    [Fact (¬ IsSquare (d : ZMod p))]
    (hM : M ≤ p) (hcard : p ≤ M * M) (hR : R ≤ p)
    (hS : 0 < S) (hSp : S < p)
    (c : Fin R × Fin S → QuadraticAlgebra (ZMod p) (d : ZMod p) 0)
    (hv : ∀ i : Fin M × Fin M, ∀ j < S,
      (Polynomial.derivative^[j] (encodedPolynomial p R S c)).eval
        (gridPoint p M d i) = 0) :
    ∀ i, c i = 0 := by
  let K := QuadraticAlgebra (ZMod p) (d : ZMod p) 0
  let : CharP K p := charP_of_injective_algebraMap
    QuadraticAlgebra.algebraMap_injective p
  apply coefficients_zero_of_encoded_derivatives_vanish
    (Nat.Prime.pos Fact.out) hS hR c (grid p M d)
  · simpa only [grid_card d hM] using hcard
  · exact factorial_cast_ne_zero p ((Nat.sub_le S 1).trans_lt hSp)
  · intro a ha j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hv i j hj

end MissingLinnik.VanDijk

end

/- MissingLinnik.VanDijkRows -/
section

namespace MissingLinnik.VanDijk

open scoped BigOperators QuadraticAlgebra

theorem iterate_derivative_mul_of_right_derivative_zero {K : Type*} [CommRing K]
    (P Q : Polynomial K) (hQ : Q.derivative = 0) (j : ℕ) :
    Polynomial.derivative^[j] (P * Q) = (Polynomial.derivative^[j] P) * Q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul, hQ, mul_zero,
      add_zero, Function.iterate_succ_apply']

theorem iterate_derivative_encoded_eval {K : Type*} [Field K]
    (p : ℕ) [CharP K p] (R S : ℕ) (c : Fin R × Fin S → K)
    (a w : K) (ha : a ^ p = w) (j : ℕ) :
    (Polynomial.derivative^[j] (encodedPolynomial p R S c)).eval a =
      ∑ i, c i * ((Polynomial.derivative^[j]
        ((Polynomial.X : Polynomial K) ^ i.1.val)).eval a * w ^ i.2.val) := by
  classical
  rw [encodedPolynomial, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.iterate_derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  have hz : Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (p * i.2.val)) = 0 := by
    simp [Polynomial.derivative_X_pow, Nat.cast_mul, CharP.cast_eq_zero]
  rw [pow_add, iterate_derivative_mul_of_right_derivative_zero _ _ hz,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, pow_mul, ha]

noncomputable def rowVector {K α : Type*} [CommRing K] [Star K]
    (R S : ℕ) (point : α → K) (i : Fin R × Fin S) (col : α × Fin S) : K :=
  (Polynomial.derivative^[col.2.val]
    ((Polynomial.X : Polynomial K) ^ i.1.val)).eval (point col.1) *
      (star (point col.1)) ^ i.2.val

theorem grid_rows_linearIndependent (p M R S : ℕ) (d : ℤ) [Fact p.Prime]
    [Fact (¬ IsSquare (d : ZMod p))] (hp2 : p ≠ 2) (hd : legendreSym p d = -1)
    (hM : M ≤ p) (hcard : p ≤ M * M) (hR : R ≤ p)
    (hS : 0 < S) (hSp : S < p) :
    LinearIndependent (QuadraticAlgebra (ZMod p) (d : ZMod p) 0)
      (rowVector R S (gridPoint p M d)) := by
  classical
  let K := QuadraticAlgebra (ZMod p) (d : ZMod p) 0
  let : CharP K p := charP_of_injective_algebraMap
    QuadraticAlgebra.algebraMap_injective p
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply grid_coefficients_zero p M R S d hM hcard hR hS hSp c
  intro a j hj
  rw [iterate_derivative_encoded_eval p R S c _ _
    (quadratic_frobenius_eq_star p hp2 d hd _) j]
  have hh := congrFun hc (a, ⟨j, hj⟩)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowVector, Pi.zero_apply]
    using hh

end MissingLinnik.VanDijk

end

/- MissingLinnik.NonzeroMinor -/
section

namespace MissingLinnik

open Matrix

theorem det_rectangular_mul {K m n : Type*} [CommRing K]
    [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n K) (B : Matrix n m K) :
    (A * B).det = ∑ f : m → n, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  classical
  have heq : A * B = fun i => ∑ j, A i j • B j := by
    ext i k
    simp [Matrix.mul_apply]
  rw [heq]
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ j, A i j • B j) = _
  rw [Matrix.detRowAlternating.toMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact Matrix.det_mul_column (fun i => A i (f i)) (B.submatrix f id)

theorem exists_nonzero_minor {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := A.vecMulLinear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Matrix.vecMul_injective_iff.mpr hA))
  let B : Matrix n m K := fun j i => g (Pi.single j 1) i
  have hprod : A * B = 1 := by
    ext i k
    have hgi : g (A.row i) = Pi.single i 1 := by
      have hh := LinearMap.congr_fun hg (Pi.single i 1)
      simpa using hh
    have hsum : A.row i = ∑ j, A i j • Pi.single j (1 : K) := by
      ext j
      simp [Matrix.row, Pi.single_apply]
    have hh := congrFun hgi k
    rw [hsum, map_sum] at hh
    change (∑ j, A i j * g (Pi.single j 1) k) = _
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hh
  by_contra hn
  push Not at hn
  have hz : (B.transpose * A.transpose).det = 0 := by
    rw [det_rectangular_mul]
    apply Finset.sum_eq_zero
    intro f _
    have heq : A.transpose.submatrix f id = (A.submatrix id f).transpose := rfl
    rw [heq, Matrix.det_transpose, hn f, mul_zero]
  rw [← Matrix.transpose_mul, hprod, Matrix.transpose_one, Matrix.det_one] at hz
  exact one_ne_zero hz

end MissingLinnik

end

/- MissingLinnik.VanDijkMinor -/
section

namespace MissingLinnik.VanDijk

open scoped QuadraticAlgebra

def integerGrid (M : ℕ) (d : ℤ) (a : Fin M × Fin M) : Zsqrtd d :=
  ⟨a.1.val, a.2.val⟩

theorem reduction_row (p M R S : ℕ) (d : ℤ)
    (i : Fin R × Fin S) (c : (Fin M × Fin M) × Fin S) :
    quadraticReduction p d (rowVector R S (integerGrid M d) i c) =
      rowVector R S (gridPoint p M d) i c := by
  unfold rowVector
  rw [map_mul, map_pow, quadraticReduction_star]
  congr 1
  · rw [← Polynomial.eval_map_apply, ← Polynomial.iterate_derivative_map]
    simp [integerGrid, gridPoint, quadraticReduction]
  · simp [integerGrid, gridPoint, quadraticReduction]

theorem exists_integer_minor (p M R S : ℕ) (d : ℤ) [Fact p.Prime]
    [Fact (¬ IsSquare (d : ZMod p))] (hp2 : p ≠ 2) (hd : legendreSym p d = -1)
    (hM : M ≤ p) (hcard : p ≤ M * M) (hR : R ≤ p)
    (hS : 0 < S) (hSp : S < p) :
    ∃ f : (Fin R × Fin S) → ((Fin M × Fin M) × Fin S),
      quadraticReduction p d
        (Matrix.det (Matrix.of (fun i j => rowVector R S (integerGrid M d) i (f j)))) ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_nonzero_minor
    (rowVector R S (gridPoint p M d))
    (grid_rows_linearIndependent p M R S d hp2 hd hM hcard hR hS hSp)
  refine ⟨f, ?_⟩
  rw [RingHom.map_det]
  convert hf using 1
  congr 1
  apply Matrix.ext
  intro i j
  exact reduction_row p M R S d i (f j)

end MissingLinnik.VanDijk

end

/- MissingLinnik.TriangleRows -/
section

namespace MissingLinnik.Triangle

def Row (L Y S : ℕ) := {i : Fin L × Fin S // i.1.val + Y*i.2.val < L}

instance (L Y S : ℕ) : Fintype (Row L Y S) := inferInstanceAs (Fintype {i : Fin L × Fin S // _})
instance (L Y S : ℕ) : DecidableEq (Row L Y S) := inferInstanceAs (DecidableEq {i : Fin L × Fin S // _})

theorem step_closed (L Y p r s : ℕ) (hp : Y ≤ p) (hpr : p ≤ r)
    (hrow : r+Y*s < L) : (r-p)+Y*(s+1) < L := by
  have he : r-p+p = r := Nat.sub_add_cancel hpr
  nlinarith

theorem rowDifference_eq_sum {K : Type*} [CommRing K]
    (L Y S p h r s : ℕ) (B : ℕ → ℕ → K)
    (hcover : L ≤ Y*S) (hp : Y ≤ p) (hpr : p*h ≤ r)
    (hrow : r+Y*s < L) :
    rowDifference p B h r s =
      ∑ i : Row L Y S, rowDifferenceCoeff p h r s i.val.1.val i.val.2.val *
        B i.val.1.val i.val.2.val := by
  classical
  induction h generalizing r s with
  | zero =>
    have hr : r < L := by omega
    have hs : s < S := by nlinarith
    let i : Row L Y S := ⟨(⟨r,hr⟩,⟨s,hs⟩),hrow⟩
    simp only [rowDifference, rowDifferenceCoeff]
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hj
      have hn : ¬(r=j.val.1.val ∧ s=j.val.2.val) := by
        rintro ⟨h1,h2⟩
        apply hj
        apply Subtype.ext
        exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
      simp [hn]
    · simp
  | succ h ih =>
    have hpr' : p*h ≤ r := by nlinarith
    have hpR : p ≤ r := by nlinarith
    have hpr'' : p*h ≤ r-p := by rw [Nat.mul_succ] at hpr; omega
    change rowDifference p B h r s - rowDifference p B h (r-p) (s+1) = _
    rw [ih r s hpr' hrow, ih (r-p) (s+1) hpr''
      (step_closed L Y p r s hp hpR hrow), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [rowDifferenceCoeff, rowDifference]
    ring

theorem det_rowDifference {K : Type*} [CommRing K]
    (L Y S p : ℕ) (B : ℕ → ℕ → Row L Y S → K)
    (hcover : L ≤ Y*S) (hp : Y ≤ p) (hp0 : 0 < p) :
    (Matrix.of (fun i c : Row L Y S => rowDifference p (fun r s => B r s c)
      (i.val.1.val / p) i.val.1.val i.val.2.val)).det =
    (Matrix.of (fun i c : Row L Y S => B i.val.1.val i.val.2.val c)).det := by
  classical
  let U : Matrix (Row L Y S) (Row L Y S) K := fun i j =>
    rowDifferenceCoeff p (i.val.1.val/p) i.val.1.val i.val.2.val j.val.1.val j.val.2.val
  have hr (i : Row L Y S) : p*(i.val.1.val/p) ≤ i.val.1.val := Nat.mul_div_le _ _
  have hU : U.det = 1 := by
    apply det_eq_one_of_degree_lower U (fun i => i.val.1.val)
    · intro i
      simp [U, rowDifferenceCoeff_at_or_above p _ _ _ _ _ hp0 (hr i) le_rfl]
    · intro i j hij hdeg
      change rowDifferenceCoeff p _ _ _ _ _ = 0
      rw [rowDifferenceCoeff_at_or_above p _ _ _ _ _ hp0 (hr i) hdeg]
      split_ifs with he
      · exact (hij (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))).elim
      · rfl
  have heq : Matrix.of (fun i c : Row L Y S => rowDifference p (fun r s => B r s c)
      (i.val.1.val/p) i.val.1.val i.val.2.val) =
      U * Matrix.of (fun i c : Row L Y S => B i.val.1.val i.val.2.val c) := by
    apply Matrix.ext
    intro i c
    exact rowDifference_eq_sum L Y S p _ _ _ (fun r s => B r s c)
      hcover hp (hr i) i.property
  rw [heq, Matrix.det_mul, hU, one_mul]

theorem prime_power_dvd_jet_det {K : Type*} [CommRing K]
    (L Y S p : ℕ) (z w : Row L Y S → K) (j : Row L Y S → ℕ)
    (hcover : L ≤ Y*S) (hp : Y ≤ p) (hp0 : 0 < p)
    (hf : ∀ c, (p:K) ∣ z c ^ p - w c) :
    (p:K) ^ (∑ i : Row L Y S, i.val.1.val/p) ∣
      (Matrix.of (fun i c : Row L Y S =>
        monomialJet (z c) (w c) (j c) i.val.1.val i.val.2.val)).det := by
  rw [← det_rowDifference L Y S p
    (fun r s c => monomialJet (z c) (w c) (j c) r s) hcover hp hp0]
  apply row_prime_powers_dvd_det
  intro i c
  exact rowDifference_monomialJet_dvd p _ _ _ _ _ _ (Nat.mul_div_le _ _) (hf c)

theorem exists_integer_minor (L Y S M : ℕ) (d : ℤ) [Fact L.Prime]
    [Fact (¬ IsSquare (d : ZMod L))] (hL2 : L ≠ 2) (hd : legendreSym L d = -1)
    (hM : M ≤ L) (hcard : L ≤ M*M) (hS : 0 < S) (hSL : S < L) :
    ∃ f : Row L Y S → ((Fin M × Fin M) × Fin S),
      quadraticReduction L d
        (Matrix.of (fun i j : Row L Y S =>
          VanDijk.rowVector L S (VanDijk.integerGrid M d) i.val (f j))).det ≠ 0 := by
  classical
  have hLI := (VanDijk.grid_rows_linearIndependent L M L S d hL2 hd hM hcard
    le_rfl hS hSL).comp (fun i : Row L Y S => i.val) Subtype.val_injective
  obtain ⟨f,hf⟩ := exists_nonzero_minor
    (fun i : Row L Y S => VanDijk.rowVector L S (VanDijk.gridPoint L M d) i.val) hLI
  refine ⟨f,?_⟩
  rw [RingHom.map_det]
  convert hf using 1
  congr 1
  apply Matrix.ext
  intro i j
  exact VanDijk.reduction_row L M L S d i.val (f j)

end MissingLinnik.Triangle

end

/- MissingLinnik.QuadraticNorm -/
section

namespace MissingLinnik

theorem prime_power_dvd_quadratic_norm {d : ℤ} (p h : ℕ) (Δ : Zsqrtd d)
    (hΔ : (p : Zsqrtd d) ^ h ∣ Δ) :
    (p : ℤ) ^ (2 * h) ∣ Δ.norm := by
  obtain ⟨u, hu⟩ := hΔ
  refine ⟨u.norm, ?_⟩
  rw [hu, Zsqrtd.norm_mul]
  congr 1
  rw [← Nat.cast_pow, Zsqrtd.norm_natCast, Nat.cast_pow, ← pow_add]
  congr 1
  omega

theorem quadratic_norm_natAbs_pos {d : ℤ}
    (hd : ∀ n : ℤ, d ≠ n * n) (Δ : Zsqrtd d) (hΔ : Δ ≠ 0) :
    0 < Δ.norm.natAbs := by
  exact Int.natAbs_pos.mpr ((Zsqrtd.norm_eq_zero hd Δ).not.mpr hΔ)

end MissingLinnik

end

/- MissingLinnik.QuadraticEmbedding -/
section

namespace MissingLinnik

noncomputable def quadraticComplexEmbedding (d : ℤ) (a : ℂ) (ha : a ^ 2 = d) :
    Zsqrtd d →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * a
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul]
    calc
      _ = (x.re : ℂ) * y.re + x.im * y.im * (d : ℂ) +
        ((x.re : ℂ) * y.im + x.im * y.re) * a := by ring
      _ = _ := by rw [← ha]; ring

theorem quadratic_norm_complex_product (d : ℤ) (a : ℂ) (ha : a ^ 2 = d)
    (x : Zsqrtd d) :
    (x.norm : ℂ) = quadraticComplexEmbedding d a ha x *
      quadraticComplexEmbedding d (-a) (by simpa using ha) x := by
  simp only [quadraticComplexEmbedding, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Zsqrtd.norm_def, Int.cast_sub, Int.cast_mul]
  rw [← ha]
  ring

theorem quadratic_norm_natAbs_eq (d : ℤ) (a : ℂ) (ha : a ^ 2 = d)
    (x : Zsqrtd d) :
    (x.norm.natAbs : ℝ) = ‖quadraticComplexEmbedding d a ha x‖ *
      ‖quadraticComplexEmbedding d (-a) (by simpa using ha) x‖ := by
  have hh := congrArg norm (quadratic_norm_complex_product d a ha x)
  simpa using hh

theorem quadraticComplexEmbedding_bound (d : ℤ) (a : ℂ) (ha : a ^ 2 = d)
    (x : Zsqrtd d) (M A : ℝ) (hM : 0 ≤ M)
    (hre : |(x.re : ℝ)| ≤ M) (him : |(x.im : ℝ)| ≤ M) (haA : ‖a‖ ≤ A) :
    ‖quadraticComplexEmbedding d a ha x‖ ≤ M * (1 + A) := by
  change ‖(x.re : ℂ) + (x.im : ℂ) * a‖ ≤ _
  calc
    _ ≤ ‖(x.re : ℂ)‖ + ‖(x.im : ℂ) * a‖ := norm_add_le _ _
    _ = |(x.re : ℝ)| + |(x.im : ℝ)| * ‖a‖ := by simp
    _ ≤ M + M * A := add_le_add hre (mul_le_mul him haA (norm_nonneg _) hM)
    _ = _ := by ring

end MissingLinnik

end

/- MissingLinnik.DeterminantBound -/
section

namespace MissingLinnik

theorem norm_det_le_factorial_mul_row_bounds {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * ∏ i, b i := by
  classical
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  calc
    ‖∑ σ : Equiv.Perm ι, _‖ ≤ ∑ σ : Equiv.Perm ι, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, b i := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [norm_mul, norm_prod]
      have hs : ‖(↑(Equiv.Perm.sign σ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hA i (σ i))
    _ = _ := by simp [Fintype.card_perm]

end MissingLinnik

end

/- MissingLinnik.DerivativeBound -/
section

namespace MissingLinnik

theorem norm_derivative_monomial_le (R S r s j : ℕ) (z w : ℂ) (B : ℝ)
    (hR : 1 ≤ R) (hr : r ≤ R) (hj : j ≤ S)
    (hB : 1 ≤ B) (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖(Polynomial.derivative^[j] ((Polynomial.X : Polynomial ℂ) ^ r)).eval z * w ^ s‖
      ≤ (R : ℝ) ^ S * B ^ (r + s) := by
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, norm_mul, norm_pow, Complex.norm_natCast]
  have hc : (r.descFactorial j : ℝ) ≤ (R : ℝ) ^ S := by
    have hn : r.descFactorial j ≤ R ^ S :=
      (Nat.descFactorial_le_pow r j).trans
        ((Nat.pow_le_pow_left hr j).trans (Nat.pow_le_pow_right hR hj))
    exact_mod_cast hn
  have hz' : ‖z‖ ^ (r - j) ≤ B ^ r :=
    (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_right₀ hB (Nat.sub_le r j))
  have hw' : ‖w‖ ^ s ≤ B ^ s := pow_le_pow_left₀ (norm_nonneg _) hw _
  rw [pow_add]
  exact (mul_le_mul (mul_le_mul hc hz' (by positivity) (by positivity)) hw'
    (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _)

end MissingLinnik

end

/- MissingLinnik.QuadraticDeterminantBound -/
section

namespace MissingLinnik

theorem quadraticComplexEmbedding_star (d : ℤ) (a : ℂ) (ha : a ^ 2 = d) (x : Zsqrtd d) :
    quadraticComplexEmbedding d a ha (star x) =
      quadraticComplexEmbedding d (-a) (by simpa using ha) x := by
  simp [quadraticComplexEmbedding]

theorem norm_mapped_jet_det_le (R S : ℕ) (d : ℤ)
    (f : Zsqrtd d →+* ℂ) (z : (Fin R × Fin S) → Zsqrtd d)
    (j : (Fin R × Fin S) → ℕ) (B : ℝ) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hz : ∀ c, ‖f (z c)‖ ≤ B) (hw : ∀ c, ‖f (star (z c))‖ ≤ B)
    (hj : ∀ c, j c ≤ S) :
    ‖f ((Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c) i.1.val i.2.val)).det)‖ ≤
      (R * S).factorial * ∏ i : Fin R × Fin S, (R : ℝ) ^ S * B ^ (i.1.val + i.2.val) := by
  rw [RingHom.map_det]
  have hc : Fintype.card (Fin R × Fin S) = R * S := by simp
  rw [← hc]
  apply norm_det_le_factorial_mul_row_bounds
  · intro i; positivity
  · intro i c
    change ‖f (monomialJet (z c) (star (z c)) (j c) i.1.val i.2.val)‖ ≤ _
    rw [map_monomialJet]
    exact norm_derivative_monomial_le R S i.1.val i.2.val (j c) _ _ B hR
      (Nat.le_of_lt i.1.isLt) (hj c) hB (hz c) (hw c)

theorem log_norm_jet_det_le (R S : ℕ) (d : ℤ) (a : ℂ) (ha : a ^ 2 = d)
    (z : (Fin R × Fin S) → Zsqrtd d) (j : (Fin R × Fin S) → ℕ)
    (B : ℝ) (hR : 1 ≤ R) (hB : 1 ≤ B) (hj : ∀ c, j c ≤ S)
    (hz : ∀ c, ‖quadraticComplexEmbedding d a ha (z c)‖ ≤ B)
    (hw : ∀ c, ‖quadraticComplexEmbedding d (-a) (by simpa using ha) (z c)‖ ≤ B)
    (hD : 0 < ((Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c)
      i.1.val i.2.val)).det).norm.natAbs) :
    Real.log (((Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c)
      i.1.val i.2.val)).det).norm.natAbs : ℝ) ≤
      2 * Real.log ((R * S).factorial : ℝ) +
      2 * ∑ i : Fin R × Fin S, ((S : ℝ) * Real.log R +
        ((i.1.val + i.2.val : ℕ) : ℝ) * Real.log B) := by
  let Δ := (Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c) i.1.val i.2.val)).det
  let U : ℝ := (R * S).factorial * ∏ i : Fin R × Fin S, (R : ℝ) ^ S * B ^ (i.1.val + i.2.val)
  have hRp : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hU : 0 < U := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos (R*S)
    · exact Finset.prod_pos (fun i _ => mul_pos (pow_pos hRp _) (pow_pos hBp _))
  have hplus : ‖quadraticComplexEmbedding d a ha Δ‖ ≤ U := by
    apply norm_mapped_jet_det_le R S d _ z j B hR hB hz _ hj
    intro c
    simpa only [quadraticComplexEmbedding_star] using hw c
  have hminus : ‖quadraticComplexEmbedding d (-a) (by simpa using ha) Δ‖ ≤ U := by
    apply norm_mapped_jet_det_le R S d _ z j B hR hB hw _ hj
    intro c
    simpa only [quadraticComplexEmbedding_star, neg_neg] using hz c
  have hDU : (Δ.norm.natAbs : ℝ) ≤ U ^ 2 := by
    rw [quadratic_norm_natAbs_eq d a ha Δ]
    exact (mul_le_mul hplus hminus (norm_nonneg _) hU.le).trans_eq (pow_two U).symm
  have hl : Real.log (Δ.norm.natAbs : ℝ) ≤ 2 * Real.log U := by
    have hh := Real.log_le_log (by exact_mod_cast hD) hDU
    simpa [Real.log_pow] using hh
  have hlogU : Real.log U = Real.log ((R * S).factorial : ℝ) +
      ∑ i : Fin R × Fin S, ((S : ℝ) * Real.log R +
        ((i.1.val + i.2.val : ℕ) : ℝ) * Real.log B) := by
    dsimp only [U]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_prod]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    · intro i _; positivity
  rw [hlogU, mul_add] at hl
  exact hl

end MissingLinnik

end

/- MissingLinnik.GeneralJetBound -/
section

namespace MissingLinnik.GeneralJet

theorem norm_mapped_jet_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r s : ι → ℕ) (R S : ℕ) (d : ℤ)
    (f : Zsqrtd d →+* ℂ) (z : ι → Zsqrtd d)
    (j : ι → ℕ) (B : ℝ) (hR : 1 ≤ R) (hr : ∀ i, r i ≤ R) (hB : 1 ≤ B)
    (hz : ∀ c, ‖f (z c)‖ ≤ B) (hw : ∀ c, ‖f (star (z c))‖ ≤ B)
    (hj : ∀ c, j c ≤ S) :
    ‖f ((Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c) (r i) (s i))).det)‖ ≤
      (Fintype.card ι).factorial * ∏ i : ι, (R : ℝ) ^ S * B ^ (r i + s i) := by
  rw [RingHom.map_det]
  apply norm_det_le_factorial_mul_row_bounds
  · intro i; positivity
  · intro i c
    change ‖f (monomialJet (z c) (star (z c)) (j c) (r i) (s i))‖ ≤ _
    rw [map_monomialJet]
    exact norm_derivative_monomial_le R S (r i) (s i) (j c) _ _ B hR
      (hr i) (hj c) hB (hz c) (hw c)

theorem log_norm_jet_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r s : ι → ℕ) (R S : ℕ) (d : ℤ) (a : ℂ) (ha : a ^ 2 = d)
    (z : ι → Zsqrtd d) (j : ι → ℕ)
    (B : ℝ) (hR : 1 ≤ R) (hr : ∀ i, r i ≤ R) (hB : 1 ≤ B) (hj : ∀ c, j c ≤ S)
    (hz : ∀ c, ‖quadraticComplexEmbedding d a ha (z c)‖ ≤ B)
    (hw : ∀ c, ‖quadraticComplexEmbedding d (-a) (by simpa using ha) (z c)‖ ≤ B)
    (hD : 0 < ((Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c)
      (r i) (s i))).det).norm.natAbs) :
    Real.log (((Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c)
      (r i) (s i))).det).norm.natAbs : ℝ) ≤
      2 * Real.log ((Fintype.card ι).factorial : ℝ) +
      2 * ∑ i : ι, ((S : ℝ) * Real.log R +
        ((r i + s i : ℕ) : ℝ) * Real.log B) := by
  let Δ := (Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c) (r i) (s i))).det
  let U : ℝ := (Fintype.card ι).factorial * ∏ i : ι, (R : ℝ) ^ S * B ^ (r i + s i)
  have hRp : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hU : 0 < U := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos (Fintype.card ι)
    · exact Finset.prod_pos (fun i _ => mul_pos (pow_pos hRp _) (pow_pos hBp _))
  have hplus : ‖quadraticComplexEmbedding d a ha Δ‖ ≤ U := by
    apply norm_mapped_jet_det_le r s R S d _ z j B hR hr hB hz _ hj
    intro c
    simpa only [quadraticComplexEmbedding_star] using hw c
  have hminus : ‖quadraticComplexEmbedding d (-a) (by simpa using ha) Δ‖ ≤ U := by
    apply norm_mapped_jet_det_le r s R S d _ z j B hR hr hB hw _ hj
    intro c
    simpa only [quadraticComplexEmbedding_star, neg_neg] using hz c
  have hDU : (Δ.norm.natAbs : ℝ) ≤ U ^ 2 := by
    rw [quadratic_norm_natAbs_eq d a ha Δ]
    exact (mul_le_mul hplus hminus (norm_nonneg _) hU.le).trans_eq (pow_two U).symm
  have hl : Real.log (Δ.norm.natAbs : ℝ) ≤ 2 * Real.log U := by
    have hh := Real.log_le_log (by exact_mod_cast hD) hDU
    simpa [Real.log_pow] using hh
  have hlogU : Real.log U = Real.log ((Fintype.card ι).factorial : ℝ) +
      ∑ i : ι, ((S : ℝ) * Real.log R +
        ((r i + s i : ℕ) : ℝ) * Real.log B) := by
    dsimp only [U]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_prod]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    · intro i _; positivity
  rw [hlogU, mul_add] at hl
  exact hl

end MissingLinnik.GeneralJet

end

/- MissingLinnik.DeterminantHeights -/
section

namespace MissingLinnik

def vanDijkHeight (p T : ℕ) (i : ℕ × ℕ) : ℕ := if i.2 < T then i.1 / p else 0

theorem vanDijkHeight_mul_le (p T : ℕ) (i : ℕ × ℕ) : p * vanDijkHeight p T i ≤ i.1 := by
  unfold vanDijkHeight
  split_ifs
  · exact Nat.mul_div_le _ _
  · simp

theorem vanDijkHeight_add_lt (p m T S : ℕ) (i : ℕ × ℕ)
    (hp : 0 < p) (hr : i.1 < p * m) (hs : i.2 < S) (hT : T + m ≤ S) :
    i.2 + vanDijkHeight p T i < S := by
  have hd : i.1 / p < m := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using hr)
  unfold vanDijkHeight
  split_ifs <;> omega

theorem vanDijkHeight_sum (p R S T : ℕ) (hT : T ≤ S) :
    (∑ i : Fin R × Fin S, vanDijkHeight p T (i.1.val, i.2.val)) =
      T * ∑ r ∈ Finset.range R, r / p := by
  have hf : (Finset.range S).filter (fun s => s < T) = Finset.range T := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hinner (r : Fin R) : (∑ s : Fin S, if s.val < T then r.val / p else 0) = T * (r.val / p) := by
    rw [Fin.sum_univ_eq_sum_range (fun s => if s < T then r.val / p else 0) S]
    rw [← Finset.sum_filter, hf]
    simp
  rw [Fintype.sum_prod_type]
  change (∑ r : Fin R, ∑ s : Fin S, if s.val < T then r.val / p else 0) = _
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun r => T * (r / p)) R, Finset.mul_sum]
theorem vanDijk_norm_dvd (p m R S T : ℕ) (d : ℤ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hd : legendreSym p d = -1) (hR : R ≤ p * m) (hT : T + m ≤ S)
    (z : (Fin R × Fin S) → Zsqrtd d) (j : (Fin R × Fin S) → ℕ) :
    (p : ℤ) ^ (2 * (T * ∑ r ∈ Finset.range R, r / p)) ∣
      ((Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c) i.1.val i.2.val)).det).norm := by
  rw [← vanDijkHeight_sum p R S T (by omega)]
  apply prime_power_dvd_quadratic_norm
  apply prime_power_dvd_jet_determinant p R S z (fun c => star (z c)) j
    (fun i => vanDijkHeight p T (i.1.val, i.2.val)) (Nat.Prime.pos Fact.out)
  · intro i; exact vanDijkHeight_mul_le p T _
  · intro i
    exact vanDijkHeight_add_lt p m T S (i.1.val, i.2.val)
      (Nat.Prime.pos Fact.out) (lt_of_lt_of_le i.1.isLt hR) i.2.isLt hT
  · intro c; exact inert_frobenius_congruence p hp2 d hd (z c)

end MissingLinnik

end

/- MissingLinnik.VanDijkDeterminant -/
section

namespace MissingLinnik.VanDijk

theorem nonsquare_integer_of_inert (p : ℕ) (d : ℤ)
    [Fact (¬ IsSquare (d : ZMod p))] : ∀ n : ℤ, d ≠ n * n := by
  intro n hn
  apply (Fact.out : ¬ IsSquare (d : ZMod p))
  refine ⟨(n : ZMod p), ?_⟩
  simpa only [Int.cast_mul] using congrArg (fun t : ℤ => (t : ZMod p)) hn

theorem integerGrid_embedding_bound (M : ℕ) (d : ℤ) (a : ℂ) (ha : a ^ 2 = d)
    (i : Fin M × Fin M) :
    ‖quadraticComplexEmbedding d a ha (integerGrid M d i)‖ ≤ (M : ℝ) * (1 + ‖a‖) := by
  apply quadraticComplexEmbedding_bound d a ha _ M ‖a‖ (by positivity)
  · change |(i.1.val : ℝ)| ≤ (M : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.le_of_lt i.1.isLt
  · change |(i.2.val : ℝ)| ≤ (M : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.le_of_lt i.2.isLt
  · exact le_rfl

theorem exists_positive_determinant_norm
    (p₀ M R S : ℕ) (d : ℤ) [Fact p₀.Prime] [Fact (¬ IsSquare (d : ZMod p₀))]
    (hp₂ : p₀ ≠ 2) (hd : legendreSym p₀ d = -1)
    (hM : M ≤ p₀) (hcard : p₀ ≤ M * M) (hR : R ≤ p₀)
    (hRpos : 1 ≤ R) (hS : 0 < S) (hSp : S < p₀)
    (a : ℂ) (ha : a ^ 2 = d) (B : ℝ) (hB : 1 ≤ B)
    (hMB : (M : ℝ) * (1 + ‖a‖) ≤ B) :
    ∃ D : ℕ, 0 < D ∧
      (∀ (p m T : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩;
        p ≠ 2 → legendreSym p d = -1 →
        R ≤ p * m → T + m ≤ S →
        p ^ (2 * (T * ∑ r ∈ Finset.range R, r / p)) ∣ D) ∧
      Real.log (D : ℝ) ≤ 2 * Real.log ((R * S).factorial : ℝ) +
        2 * ∑ i : Fin R × Fin S, ((S : ℝ) * Real.log R +
          ((i.1.val + i.2.val : ℕ) : ℝ) * Real.log B) := by
  classical
  obtain ⟨f, hf⟩ := exists_integer_minor p₀ M R S d hp₂ hd hM hcard hR hS hSp
  let z : (Fin R × Fin S) → Zsqrtd d := fun c => integerGrid M d (f c).1
  let j : (Fin R × Fin S) → ℕ := fun c => (f c).2.val
  let Δ := (Matrix.of (fun i c => monomialJet (z c) (star (z c)) (j c) i.1.val i.2.val)).det
  have hΔ : Δ ≠ 0 := by
    intro hh
    apply hf
    change quadraticReduction p₀ d Δ = 0
    rw [hh, map_zero]
  have hD : 0 < Δ.norm.natAbs :=
    quadratic_norm_natAbs_pos (nonsquare_integer_of_inert p₀ d) Δ hΔ
  refine ⟨Δ.norm.natAbs, hD, ?_, ?_⟩
  · intro p m T hp hpFact hp2 hdp hRp hT
    letI : Fact p.Prime := ⟨hp⟩
    have hv := vanDijk_norm_dvd p m R S T d hp2 hdp hRp hT z j
    have habs := Int.natAbs_dvd_natAbs.mpr hv
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using habs
  · apply log_norm_jet_det_le R S d a ha z j B hRpos hB _ _ _ hD
    · intro c; exact Nat.le_of_lt (f c).2.isLt
    · intro c
      exact (integerGrid_embedding_bound M d a ha (f c).1).trans hMB
    · intro c
      have hh := integerGrid_embedding_bound M d (-a) (by simpa using ha) (f c).1
      simp only [norm_neg] at hh
      exact hh.trans hMB

end MissingLinnik.VanDijk

end

/- MissingLinnik.TriangleDeterminant -/
section

namespace MissingLinnik.Triangle

theorem exists_positive_determinant_norm
    (L Y S M : ℕ) (d : ℤ) [Fact L.Prime] [Fact (¬ IsSquare (d : ZMod L))]
    (hL2 : L ≠ 2) (hd : legendreSym L d = -1)
    (hM : M ≤ L) (hcard : L ≤ M*M) (hS : 0 < S) (hSL : S < L)
    (hcover : L ≤ Y*S)
    (a : ℂ) (ha : a^2=d) (B : ℝ) (hB : 1 ≤ B)
    (hMB : (M:ℝ)*(1+‖a‖) ≤ B) :
    ∃ D : ℕ, 0 < D ∧
      (∀ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩;
        p ≠ 2 → legendreSym p d = -1 → Y ≤ p →
        p ^ (2 * ∑ i : Row L Y S, i.val.1.val/p) ∣ D) ∧
      Real.log (D:ℝ) ≤ 2*Real.log ((Fintype.card (Row L Y S)).factorial:ℝ) +
        2 * ∑ i : Row L Y S,
          ((S:ℝ)*Real.log L + ((i.val.1.val+i.val.2.val:ℕ):ℝ)*Real.log B) := by
  classical
  obtain ⟨f,hf⟩ := exists_integer_minor L Y S M d hL2 hd hM hcard hS hSL
  let z : Row L Y S → Zsqrtd d := fun c => VanDijk.integerGrid M d (f c).1
  let j : Row L Y S → ℕ := fun c => (f c).2.val
  let Δ := (Matrix.of (fun i c : Row L Y S =>
    monomialJet (z c) (star (z c)) (j c) i.val.1.val i.val.2.val)).det
  have hΔ : Δ ≠ 0 := by
    intro hh
    apply hf
    change quadraticReduction L d Δ = 0
    rw [hh,map_zero]
  have hD : 0 < Δ.norm.natAbs :=
    quadratic_norm_natAbs_pos (VanDijk.nonsquare_integer_of_inert L d) Δ hΔ
  refine ⟨Δ.norm.natAbs,hD,?_,?_⟩
  · intro p hp hpFact hp2 hdp hY
    letI : Fact p.Prime := ⟨hp⟩
    have hv : (p:ℤ) ^ (2 * ∑ i : Row L Y S, i.val.1.val/p) ∣ Δ.norm := by
      apply prime_power_dvd_quadratic_norm
      apply prime_power_dvd_jet_det L Y S p z (fun c => star (z c)) j hcover hY hp.pos
      intro c
      exact inert_frobenius_congruence p hp2 d hdp (z c)
    have habs := Int.natAbs_dvd_natAbs.mpr hv
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using habs
  · apply GeneralJet.log_norm_jet_det_le
      (fun i : Row L Y S => i.val.1.val) (fun i => i.val.2.val)
      L S d a ha z j B (Fact.out : L.Prime).one_le
      (fun i => Nat.le_of_lt i.val.1.isLt) hB _ _ _ hD
    · intro c; exact Nat.le_of_lt (f c).2.isLt
    · intro c
      exact (VanDijk.integerGrid_embedding_bound M d a ha (f c).1).trans hMB
    · intro c
      have hh := VanDijk.integerGrid_embedding_bound M d (-a) (by simpa using ha) (f c).1
      simp only [norm_neg] at hh
      exact hh.trans hMB

end MissingLinnik.Triangle

end

/- MissingLinnik.FloorSum -/
section

namespace MissingLinnik

end MissingLinnik

end

/- MissingLinnik.PrimeValuationBound -/
section

namespace MissingLinnik

theorem sum_valuation_log_le (s : Finset ℕ) (e : ℕ → ℕ) (D : ℕ)
    (hD : 0 < D) (hprime : ∀ p ∈ s, p.Prime)
    (hdiv : ∀ p ∈ s, p ^ e p ∣ D) :
    (∑ p ∈ s, (e p : ℝ) * Real.log p) ≤ Real.log D := by
  have hprod : (∏ p ∈ s, p ^ e p) ∣ D := by
    apply Finset.prod_dvd_of_isRelPrime _ hdiv
    intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact ((hprime p hp).coprime_iff_not_dvd.mpr
      (fun hd => hpq ((hprime q hq).eq_one_or_self_of_dvd p hd |>.resolve_left
        (hprime p hp).ne_one))).pow _ _
  have hpos : (0 : ℝ) < (∏ p ∈ s, p ^ e p : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => pow_pos (hprime p hp).pos _)
  have hle : ((∏ p ∈ s, p ^ e p : ℕ) : ℝ) ≤ D := by
    exact_mod_cast Nat.le_of_dvd hD hprod
  have hl := Real.log_le_log hpos hle
  rw [Nat.cast_prod, Real.log_prod] at hl
  · simpa only [Nat.cast_pow, Real.log_pow] using hl
  · intro p hp
    exact_mod_cast pow_ne_zero _ (hprime p hp).ne_zero

end MissingLinnik

end

/- MissingLinnik.WeightedFloorBound -/
section

namespace MissingLinnik

end MissingLinnik

end

/- MissingLinnik.TriangleFiniteBound -/
section

namespace MissingLinnik.Triangle

theorem row_floor_sum_lower {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (p : ℕ) (hp : 0 < p) :
    (∑ i, (r i:ℝ)) / p - Fintype.card ι ≤ ∑ i, ((r i/p:ℕ):ℝ) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have ht (i : ι) : (r i:ℝ) ≤ (p:ℝ)*((r i/p:ℕ):ℝ)+p := by
    have hm := Nat.mod_lt (r i) hp
    have he := Nat.mod_add_div (r i) p
    exact_mod_cast (show r i ≤ p*(r i/p)+p by omega)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hpR).mpr
  nlinarith only [hs]

theorem weighted_floor_lower {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p) :
    2*(∑ i, (r i:ℝ))*(∑ p ∈ P, Real.log p/p) -
      2*(Fintype.card ι:ℝ)*(∑ p ∈ P, Real.log p) ≤
      ∑ p ∈ P, ((2 * ∑ i, r i/p:ℕ):ℝ)*Real.log p := by
  have ht (p : ℕ) (hmem : p ∈ P) :
      2*(∑ i, (r i:ℝ))*(Real.log p/p) - 2*(Fintype.card ι:ℝ)*Real.log p ≤
      ((2 * ∑ i, r i/p:ℕ):ℝ)*Real.log p := by
    have hh := mul_le_mul_of_nonneg_right (row_floor_sum_lower r p (hp p hmem))
      (show 0 ≤ 2*Real.log p by positivity)
    push_cast at ⊢
    convert hh using 1 <;> (first | rfl | ring)
  have hs := Finset.sum_le_sum (fun p hmem => ht p hmem)
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hs

theorem finite_inert_prime_bound
    (L Y S M : ℕ) (d : ℤ) [Fact L.Prime] [Fact (¬ IsSquare (d : ZMod L))]
    (hL2 : L ≠ 2) (hd : legendreSym L d = -1)
    (hM : M ≤ L) (hcard : L ≤ M*M) (hS : 0 < S) (hSL : S < L)
    (hcover : L ≤ Y*S)
    (a : ℂ) (ha : a^2=d) (B : ℝ) (hB : 1 ≤ B)
    (hMB : (M:ℝ)*(1+‖a‖) ≤ B)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hpodd : ∀ p ∈ P, p ≠ 2)
    (hinert : ∀ p (hp : p ∈ P), @legendreSym p ⟨hprime p hp⟩ d = -1)
    (hY : ∀ p ∈ P, Y ≤ p) :
    (∑ i : Row L Y S, (i.val.1.val:ℝ))*(∑ p ∈ P, Real.log p/p) ≤
      Real.log ((Fintype.card (Row L Y S)).factorial:ℝ) +
      (∑ i : Row L Y S,
        ((S:ℝ)*Real.log L + ((i.val.1.val+i.val.2.val:ℕ):ℝ)*Real.log B)) +
      (Fintype.card (Row L Y S):ℝ)*(∑ p ∈ P, Real.log p) := by
  obtain ⟨D,hD,hdiv,hupper⟩ := exists_positive_determinant_norm L Y S M d
    hL2 hd hM hcard hS hSL hcover a ha B hB hMB
  have hval := sum_valuation_log_le P
    (fun p => 2*∑ i : Row L Y S, i.val.1.val/p) D hD hprime
    (fun p hp => hdiv p (hprime p hp) (hpodd p hp) (hinert p hp) (hY p hp))
  have hlower := weighted_floor_lower (fun i : Row L Y S => i.val.1.val)
    P (fun p hp => (hprime p hp).pos)
  linarith

end MissingLinnik.Triangle

end

/- MissingLinnik.TriangleGeometry -/
section

namespace MissingLinnik.Triangle

theorem card_le_rectangle (L Y S : ℕ) : Fintype.card (Row L Y S) ≤ L*S := by
  simpa using Fintype.card_le_of_injective
    (fun i : Row L Y S => i.val) Subtype.val_injective

theorem degree_sum_lower (L Y S a b : ℕ) (hb : b ≤ S)
    (hinside : 2*a+Y*b ≤ L) :
    a*a*b ≤ ∑ i : Row L Y S, i.val.1.val := by
  classical
  let f : (Fin a × Fin b) → Row L Y S := fun i =>
    ⟨(⟨a+i.1.val,by have := i.1.isLt; omega⟩,
      ⟨i.2.val,lt_of_lt_of_le i.2.isLt hb⟩),by
      change a+i.1.val+Y*i.2.val < L
      have h1 := i.1.isLt
      have h2 := Nat.mul_le_mul_left Y (Nat.le_of_lt i.2.isLt)
      omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have h1 := congrArg (fun v : Row L Y S => v.val.1.val) he
    have h2 := congrArg (fun v : Row L Y S => v.val.2.val) he
    apply Prod.ext
    · apply Fin.ext
      dsimp [f] at h1
      omega
    · exact Fin.ext h2
  have hs : (∑ i : Fin a × Fin b, a) ≤ ∑ i : Row L Y S, i.val.1.val := by
    calc
      _ ≤ ∑ i : Fin a × Fin b, (f i).val.1.val :=
        Finset.sum_le_sum (fun i _ => by change a ≤ a + i.1.val; omega)
      _ = ∑ i ∈ Finset.univ.image f, i.val.1.val := by
        rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  simpa [mul_comm,mul_left_comm,mul_assoc] using hs

theorem degree_sum_dominates_card (L Y S : ℕ) (hL : 8 ≤ L) (hS : 8 ≤ S)
    (hYS : Y*S ≤ 2*L) :
    (L:ℝ)*(Fintype.card (Row L Y S):ℝ) ≤
      512 * ∑ i : Row L Y S, (i.val.1.val:ℝ) := by
  have ha : L ≤ 8*(L/4) := by omega
  have hb : S ≤ 8*(S/4) := by omega
  have ha4 : 4*(L/4) ≤ L := Nat.mul_div_le _ _
  have hb4 : 4*(S/4) ≤ S := Nat.mul_div_le _ _
  have hinside : 2*(L/4)+Y*(S/4) ≤ L := by nlinarith
  have he := degree_sum_lower L Y S (L/4) (S/4) (Nat.div_le_self _ _) hinside
  have hc := card_le_rectangle L Y S
  have hprod : L*L*S ≤ (8*(L/4))*(8*(L/4))*(8*(S/4)) :=
    Nat.mul_le_mul (Nat.mul_le_mul ha ha) hb
  have hn : L*Fintype.card (Row L Y S) ≤ 512*∑ i : Row L Y S, i.val.1.val := by
    nlinarith
  exact_mod_cast hn

theorem second_degree_sum_le (L Y S : ℕ) :
    (∑ i : Row L Y S, (i.val.2.val:ℝ)) ≤ S*(Fintype.card (Row L Y S):ℝ) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Row L Y S) _ => (show (i.val.2.val:ℝ) ≤ S by exact_mod_cast Nat.le_of_lt i.val.2.isLt))
  simpa [mul_comm] using hs

end MissingLinnik.Triangle

end

/- MissingLinnik.RectangleSums -/
section

namespace MissingLinnik

end MissingLinnik

end

/- MissingLinnik.DeterminantEstimate -/
section

namespace MissingLinnik

theorem log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
  have hh : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hl := Real.log_le_log (show (0:ℝ) < n.factorial by exact_mod_cast Nat.factorial_pos n) hh
  simpa only [Real.log_pow] using hl

theorem prime_log_sum_le (P : Finset ℕ) (S : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hS : ∀ p ∈ P, p ≤ S) :
    (∑ p ∈ P, Real.log p) ≤ Real.log 4 * S := by
  have hsub : P ⊆ Nat.primesLE S := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨hS p h, hp p h⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log p) hsub
    (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
  exact hh.trans (by simpa only [Chebyshev.theta_eq_sum_primesLE_log] using
    Chebyshev.theta_le_log4_mul_x (x := (S : ℝ)) (by positivity))

end MissingLinnik

end

/- MissingLinnik.TriangleEstimate -/
section

namespace MissingLinnik.Triangle

theorem normalized_bound (L Y S : ℕ) (B M θ : ℝ)
    (hL : 8 ≤ L) (hS : 8 ≤ S) (hSL : S ≤ L) (hYS : Y*S ≤ 2*L)
    (hB : 1 ≤ B) (hθ : θ ≤ 2*L)
    (hbound : (∑ i : Row L Y S, (i.val.1.val:ℝ))*M ≤
      Real.log ((Fintype.card (Row L Y S)).factorial:ℝ) +
      (∑ i : Row L Y S,
        ((S:ℝ)*Real.log L + ((i.val.1.val+i.val.2.val:ℕ):ℝ)*Real.log B)) +
      (Fintype.card (Row L Y S):ℝ)*θ) :
    M ≤ (1+512*(S:ℝ)/L)*Real.log B +
      (512*((S:ℝ)+2)/L)*Real.log L + 1024 := by
  classical
  let N := Fintype.card (Row L Y S)
  let E : ℝ := ∑ i : Row L Y S, (i.val.1.val:ℝ)
  have hL0 : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  have hN0 : 0 < N := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨(⟨0,by omega⟩,⟨0,by omega⟩),by simpa using (show 0<L by omega)⟩⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  have hc : (N:ℝ) ≤ (L:ℝ)^2 := by
    have hh := card_le_rectangle L Y S
    exact_mod_cast (show N ≤ L^2 by dsimp [N]; nlinarith)
  have hE := degree_sum_dominates_card L Y S hL hS hYS
  change (L:ℝ)*N ≤ 512*E at hE
  have hE0 : 0 < E := by nlinarith [mul_pos hL0 hNr]
  have hlogL : 0 ≤ Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤L by omega))
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogN : Real.log (N:ℝ) ≤ 2*Real.log L := by
    have hh := Real.log_le_log hNr hc
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hfac := (log_factorial_le N).trans
    (mul_le_mul_of_nonneg_left hlogN hNr.le)
  have hs := second_degree_sum_le L Y S
  have hsum : (∑ i : Row L Y S,
      ((S:ℝ)*Real.log L + ((i.val.1.val+i.val.2.val:ℕ):ℝ)*Real.log B)) ≤
      S*N*Real.log L + (E+S*N)*Real.log B := by
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, add_mul, ← Finset.sum_mul]
    dsimp only [E,N] at *
    nlinarith [mul_le_mul_of_nonneg_right hs hlogB]
  have hθ' := mul_le_mul_of_nonneg_left hθ hNr.le
  have hh : E*M ≤ E*Real.log B + N*((S+2)*Real.log L + S*Real.log B + 2*L) := by
    dsimp only [N,E] at *
    nlinarith only [hbound,hfac,hsum,hθ']
  have hcoef : 0 ≤ ((S:ℝ)+2)*Real.log L + S*Real.log B + 2*L := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hE hcoef
  have hscaled' := mul_le_mul_of_nonneg_left hh hL0.le
  apply (mul_le_mul_iff_right₀ hE0).mp
  apply (mul_le_mul_iff_right₀ hL0).mp
  have he : ((1+512*(S:ℝ)/L)*Real.log B +
      (512*((S:ℝ)+2)/L)*Real.log L + 1024)*E*L =
      E*((L+512*S)*Real.log B + 512*(S+2)*Real.log L + 1024*L) := by
    field_simp
    <;> (first | rfl | ring)
  nlinarith only [hscaled,hscaled',he]

end MissingLinnik.Triangle

end

/- MissingLinnik.TriangleParameters -/
section

namespace MissingLinnik.Triangle

theorem slope_parameters (Y L : ℕ) (hY : 1024 ≤ Y) (hL : 8*Y ≤ L) :
    8 ≤ L/Y+1 ∧ L/Y+1 < L ∧ L ≤ Y*(L/Y+1) ∧ Y*(L/Y+1) ≤ 2*L := by
  have hY0 : 0 < Y := by omega
  have hdiv : 8 ≤ L/Y := (Nat.le_div_iff_mul_le hY0).mpr (by nlinarith)
  have hlow := Nat.mul_div_le L Y
  have he := Nat.mod_add_div L Y
  have hm := Nat.mod_lt L hY0
  constructor
  · omega
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem scalar_bound (Y L S b l Q M : ℝ)
    (hY : 1024 ≤ Y) (hL : 8*Y ≤ L) (hS : 0 ≤ S) (hYS : Y*S ≤ 2*L)
    (hl : 0 ≤ l) (hQ : 0 ≤ Q) (hb : b ≤ l/2+Q/2+3)
    (hM : M ≤ (1+512*S/L)*b + (512*(S+2)/L)*l+1024) :
    M ≤ (1/2+2048/Y)*l + Q + 1030 := by
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < L := by linarith
  have hu : 512*S/L ≤ 1 := (div_le_iff₀ hL0).mpr (by nlinarith)
  have hc : 768*S/L + 1024/L ≤ 2048/Y := by
    apply (le_div_iff₀ hY0).mpr
    have he : (768*S/L + 1024/L)*Y = (768*S*Y+1024*Y)/L := by ring
    rw [he]
    apply (div_le_iff₀ hL0).mpr
    nlinarith
  have hbm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+512*S/L by positivity)
  have hlm := mul_le_mul_of_nonneg_right hc hl
  have hqm := mul_le_mul_of_nonneg_right hu hQ
  have hu3 := mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 3)
  have he : (1+512*S/L)*(l/2+Q/2+3)+(512*(S+2)/L)*l+1024 =
      l/2+(768*S/L+1024/L)*l+Q/2+(512*S/L)*Q/2+3+3*(512*S/L)+1024 := by ring
  nlinarith only [hM,hbm,hlm,hqm,hu3,he]

end MissingLinnik.Triangle

end

/- MissingLinnik.GridSizeEstimates -/
section

namespace MissingLinnik

theorem sqrt_grid_bounds (p : ℕ) (hp : 2 ≤ p) :
    p ≤ (p.sqrt+1)*(p.sqrt+1) ∧ p.sqrt+1 ≤ p ∧
      ((p.sqrt+1 : ℕ) : ℝ) ≤ 2*Real.sqrt p := by
  refine ⟨(Nat.succ_le_succ_sqrt p).trans' (Nat.le_succ p), ?_, ?_⟩
  · exact Nat.succ_le_of_lt (Nat.sqrt_lt_self (by omega))
  · have hs : (p.sqrt : ℝ)^2 ≤ (p : ℝ) := by exact_mod_cast Nat.sqrt_le' p
    have hroot := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
    have hroot0 := Real.sqrt_nonneg (p:ℝ)
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hroot1 : 1 ≤ Real.sqrt (p:ℝ) := by nlinarith
    have hle : (p.sqrt : ℝ) ≤ Real.sqrt p := by nlinarith [Nat.cast_nonneg (α := ℝ) p.sqrt]
    push_cast
    linarith

theorem grid_archimedean_bound (p : ℕ) (hp : 2 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (a : ℂ) (ha : ‖a‖^2 ≤ q) :
    1 ≤ 4*Real.sqrt p*Real.sqrt q ∧
      (((p.sqrt+1 : ℕ) : ℝ) * (1+‖a‖) ≤ 4*Real.sqrt p*Real.sqrt q) ∧
      Real.log (4*Real.sqrt p*Real.sqrt q) ≤
        Real.log p/2 + Real.log q/2 + Real.log 8 := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hsp : 1 ≤ Real.sqrt (p:ℝ) := by simpa using Real.sqrt_le_sqrt hp1
  have hsq : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  have haq : ‖a‖ ≤ Real.sqrt q := by
    nlinarith [Real.sq_sqrt (show 0 ≤ q by linarith), Real.sqrt_nonneg q, norm_nonneg a]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul hsp hsq (by norm_num) (by positivity : 0 ≤ Real.sqrt (p:ℝ))]
  · have hh := mul_le_mul (sqrt_grid_bounds p hp).2.2
      (show 1+‖a‖ ≤ 2*Real.sqrt q by linarith) (by positivity) (by positivity)
    nlinarith
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt (show (0:ℝ) ≤ p by positivity), Real.log_sqrt (show 0 ≤ q by linarith)]
    have hh : Real.log (4:ℝ) ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
    linarith

end MissingLinnik

end

/- MissingLinnik.TriangleWindowBound -/
section

namespace MissingLinnik.Triangle

theorem window_prime_bound (Y L : ℕ) (hY : 1024 ≤ Y) (hL : 8*Y ≤ L)
    [Fact L.Prime] (d : ℤ) (hd : legendreSym L d = -1)
    (a : ℂ) (ha : a^2=d) (q : ℝ) (hq : 1 ≤ q) (haq : ‖a‖^2 ≤ q)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hlower : ∀ p ∈ P, Y ≤ p) (hupper : ∀ p ∈ P, p ≤ L)
    (hinert : ∀ p (hp : p ∈ P), @legendreSym p ⟨hprime p hp⟩ d = -1) :
    (∑ p ∈ P, Real.log p/p) ≤
      (1/2+2048/(Y:ℝ))*Real.log L + Real.log q + 1030 := by
  let S := L/Y+1
  obtain ⟨hS,hSL,hcover,hYS⟩ := slope_parameters Y L hY hL
  have hL8 : 8 ≤ L := by omega
  have hp2 : 2 ≤ L := by omega
  letI : Fact (¬ IsSquare (d : ZMod L)) := ⟨(legendreSym.eq_neg_one_iff L).mp hd⟩
  let B := 4*Real.sqrt L*Real.sqrt q
  obtain ⟨hB,hMB,hlogB⟩ := grid_archimedean_bound L hp2 q hq a haq
  obtain ⟨hcard,hM,_⟩ := sqrt_grid_bounds L hp2
  have hfinite := finite_inert_prime_bound L Y S (L.sqrt+1) d (by omega) hd
    hM hcard (by dsimp [S]; omega) hSL hcover a ha B hB hMB P hprime
    (fun p hp => by have := hlower p hp; omega) hinert hlower
  have hl4 : Real.log (4:ℝ) ≤ 2 := by
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have hθ : (∑ p ∈ P, Real.log p) ≤ 2*(L:ℝ) :=
    (prime_log_sum_le P L hprime hupper).trans
      (mul_le_mul_of_nonneg_right hl4 (Nat.cast_nonneg _))
  have hn := normalized_bound L Y S B (∑ p ∈ P, Real.log p/p)
    (∑ p ∈ P, Real.log p) hL8 hS (Nat.le_of_lt hSL) hYS hB hθ hfinite
  have hl8 : Real.log (8:ℝ) ≤ 3 := by
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
    linarith
  apply scalar_bound (Y:ℝ) L S (Real.log B) (Real.log L) (Real.log q)
    (∑ p ∈ P, Real.log p/p) (by exact_mod_cast hY) (by exact_mod_cast hL)
    (by positivity) (by exact_mod_cast hYS)
    (Real.log_nonneg (by exact_mod_cast (show 1≤L by omega))) (Real.log_nonneg hq)
    (by dsimp only [B]; linarith) hn

end MissingLinnik.Triangle

end

/- MissingLinnik.PrimeTailBounds -/
section

namespace MissingLinnik

theorem prime_mass_tail_le (P : Finset ℕ) (X : ℕ) (Y : ℝ)
    (hY : 0 < Y) (hp : ∀ p ∈ P, p.Prime)
    (hlower : ∀ p ∈ P, Y ≤ p) (hupper : ∀ p ∈ P, p ≤ X) :
    (∑ p ∈ P, Real.log p / p) ≤ Real.log 4 * X / Y := by
  calc
    _ ≤ ∑ p ∈ P, Real.log p / Y := by
      apply Finset.sum_le_sum
      intro p h
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (hp p h).one_le))
        hY (hlower p h)
    _ = (∑ p ∈ P, Real.log p) / Y := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (prime_log_sum_le P X hp hupper) hY.le

theorem prime_mass_small_le (P : Finset ℕ) (X : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hupper : ∀ p ∈ P, p ≤ X) :
    (∑ p ∈ P, Real.log p / p) ≤ Real.log 4 * X := by
  simpa using prime_mass_tail_le P X 1 (by norm_num) hp
    (fun p h => by exact_mod_cast (hp p h).one_le) hupper

end MissingLinnik

end

/- LinearTriangle -/
section

namespace MissingLinnik.CurrentPaper

theorem prime_set_bound_linear (Y X : ℕ) (hY : 1024 ≤ Y) (hX : 1 ≤ X)
    (d : ℤ) (a : ℂ) (ha : a^2=d) (q : ℝ) (hq : 1 ≤ q) (haq : ‖a‖^2 ≤ q)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) (hupper : ∀ p ∈ P, p ≤ X)
    (hinert : ∀ p (hp : p ∈ P), @legendreSym p ⟨hprime p hp⟩ d = -1) :
    (∑ p ∈ P, Real.log p/p) ≤
      (1/2+2048/(Y:ℝ))*Real.log X + Real.log q + 32*(Y:ℝ) := by
  classical
  have hYr : (1024:ℝ) ≤ Y := by exact_mod_cast hY
  have hlogX := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hlogq := Real.log_nonneg hq
  have hmain : 0 ≤ (1/2+2048/(Y:ℝ))*Real.log X := by positivity
  have hl4 : Real.log (4:ℝ) ≤ 2 := by
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  by_cases hP : P.Nonempty
  · let L := P.max' hP
    have hLP : L ∈ P := Finset.max'_mem P hP
    have hPL : ∀ p ∈ P, p ≤ L := fun p hp => Finset.le_max' P p hp
    letI : Fact L.Prime := ⟨hprime L hLP⟩
    by_cases hL : 8*Y ≤ L
    · let Q := P.filter (fun p => Y ≤ p)
      have hh := Triangle.window_prime_bound Y L hY hL d (hinert L hLP) a ha q hq haq Q
        (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => hPL p (Finset.mem_filter.mp hp).1)
        (fun p hp => hinert p (Finset.mem_filter.mp hp).1)
      have hsmall := prime_mass_small_le (P.filter (fun p => ¬Y ≤ p)) Y
        (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
        (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
      have hsmall' := mul_le_mul_of_nonneg_right hl4 (Nat.cast_nonneg Y : (0:ℝ) ≤ Y)
      have he := Finset.sum_filter_add_sum_filter_not P (fun p => Y ≤ p)
        (fun p : ℕ => Real.log p/p)
      have hlog := Real.log_le_log
        (show (0:ℝ) < L by exact_mod_cast (hprime L hLP).pos)
        (show (L:ℝ) ≤ X by exact_mod_cast hupper L hLP)
      have hm := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 1/2+2048/(Y:ℝ) by positivity)
      dsimp only [Q] at hh
      nlinarith
    · have hsmall := prime_mass_small_le P (8*Y) hprime (fun p hp => by
        have := hPL p hp; omega)
      have hh := mul_le_mul_of_nonneg_right hl4 (show (0:ℝ) ≤ 8*Y by positivity)
      push_cast at hsmall
      nlinarith
  · have he : P=∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    rw [he,Finset.sum_empty]
    positivity

end MissingLinnik.CurrentPaper

end

/- MissingLinnik.RealCharacterLift -/
section

namespace MissingLinnik

theorem real_character_quadratic {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℝ N) : ψ.IsQuadratic := by
  intro x
  by_cases hx : IsUnit x
  · let χ := ψ.ringHomComp Complex.ofRealHom
    have hn := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity hx.unit)
    change ‖(ψ (hx.unit:ZMod N):ℂ)‖ = 1 at hn
    rw [hx.unit_spec] at hn
    have habs : |ψ x| = 1 := by
      simpa using hn
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp habs with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit ψ hx)

end MissingLinnik

end

/- MissingLinnik.MontgomeryVaughanLocal -/
section

namespace MissingLinnik

open Classical

theorem real_character_unique_of_cyclic {N : ℕ} [NeZero N]
    [IsCyclic (ZMod N)ˣ] (χ ψ : DirichletCharacter ℝ N)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) : χ = ψ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod N)ˣ)
  have neg (θ : DirichletCharacter ℝ N) (hθ : θ ≠ 1) : θ (g : ZMod N) = -1 := by
    rcases real_character_quadratic θ (g : ZMod N) with hz | ho | hn
    · exact ((MulChar.apply_ne_zero_iff.mpr g.isUnit) hz).elim
    · apply False.elim
      apply hθ
      apply (MulChar.eq_iff hg θ 1).mpr
      simpa using ho
    · exact hn
  exact (MulChar.eq_iff hg χ ψ).mpr ((neg χ hχ).trans (neg ψ hψ).symm)

noncomputable def realLegendreCharacter (p : ℕ) [Fact p.Prime] :
    DirichletCharacter ℝ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℝ)

theorem realLegendreCharacter_nonprincipal (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    realLegendreCharacter p ≠ 1 := by
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (by simpa only [ZMod.ringChar_zmod_n] using hp : ringChar (ZMod p) ≠ 2)
  intro he
  have hh := congrArg (fun χ : DirichletCharacter ℝ p => χ (u : ZMod p)) he
  change ((quadraticChar (ZMod p) (u : ZMod p) : ℤ) : ℝ) = (1 : DirichletCharacter ℝ p) u at hh
  rw [hu] at hh
  norm_num at hh

theorem real_character_prime_eq_legendre (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (ψ : DirichletCharacter ℝ p) (hψ : ψ ≠ 1) :
    ψ = realLegendreCharacter p := by
  letI := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  exact real_character_unique_of_cyclic ψ _ hψ (realLegendreCharacter_nonprincipal p hp)

theorem real_character_prime_power_eq_legendre (p k : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hk : 1 ≤ k) (ψ : DirichletCharacter ℝ (p^k)) (hψ : ψ ≠ 1) :
    ψ = DirichletCharacter.changeLevel (dvd_pow_self p (by omega : k ≠ 0))
      (realLegendreCharacter p) := by
  letI : NeZero (p^k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  letI := ZMod.isCyclic_units_of_prime_pow p (Fact.out : p.Prime) hp k
  apply real_character_unique_of_cyclic ψ _ hψ
  simpa using realLegendreCharacter_nonprincipal p hp

end MissingLinnik

end

/- MissingLinnik.MontgomeryVaughanTwo -/
section

namespace MissingLinnik

@[simp] private theorem eight_ne_0_1 : (0 : ZMod 8) ≠ 1 := by decide
@[simp] private theorem eight_ne_0_2 : (0 : ZMod 8) ≠ 2 := by decide
@[simp] private theorem eight_ne_0_3 : (0 : ZMod 8) ≠ 3 := by decide
@[simp] private theorem eight_ne_0_4 : (0 : ZMod 8) ≠ 4 := by decide
@[simp] private theorem eight_ne_0_5 : (0 : ZMod 8) ≠ 5 := by decide
@[simp] private theorem eight_ne_0_6 : (0 : ZMod 8) ≠ 6 := by decide
@[simp] private theorem eight_ne_0_7 : (0 : ZMod 8) ≠ 7 := by decide
@[simp] private theorem eight_ne_1_0 : (1 : ZMod 8) ≠ 0 := by decide
@[simp] private theorem eight_ne_1_2 : (1 : ZMod 8) ≠ 2 := by decide
@[simp] private theorem eight_ne_1_3 : (1 : ZMod 8) ≠ 3 := by decide
@[simp] private theorem eight_ne_1_4 : (1 : ZMod 8) ≠ 4 := by decide
@[simp] private theorem eight_ne_1_5 : (1 : ZMod 8) ≠ 5 := by decide
@[simp] private theorem eight_ne_1_6 : (1 : ZMod 8) ≠ 6 := by decide
@[simp] private theorem eight_ne_1_7 : (1 : ZMod 8) ≠ 7 := by decide
@[simp] private theorem eight_ne_2_0 : (2 : ZMod 8) ≠ 0 := by decide
@[simp] private theorem eight_ne_2_1 : (2 : ZMod 8) ≠ 1 := by decide
@[simp] private theorem eight_ne_2_3 : (2 : ZMod 8) ≠ 3 := by decide
@[simp] private theorem eight_ne_2_4 : (2 : ZMod 8) ≠ 4 := by decide
@[simp] private theorem eight_ne_2_5 : (2 : ZMod 8) ≠ 5 := by decide
@[simp] private theorem eight_ne_2_6 : (2 : ZMod 8) ≠ 6 := by decide
@[simp] private theorem eight_ne_2_7 : (2 : ZMod 8) ≠ 7 := by decide
@[simp] private theorem eight_ne_3_0 : (3 : ZMod 8) ≠ 0 := by decide
@[simp] private theorem eight_ne_3_1 : (3 : ZMod 8) ≠ 1 := by decide
@[simp] private theorem eight_ne_3_2 : (3 : ZMod 8) ≠ 2 := by decide
@[simp] private theorem eight_ne_3_4 : (3 : ZMod 8) ≠ 4 := by decide
@[simp] private theorem eight_ne_3_5 : (3 : ZMod 8) ≠ 5 := by decide
@[simp] private theorem eight_ne_3_6 : (3 : ZMod 8) ≠ 6 := by decide
@[simp] private theorem eight_ne_3_7 : (3 : ZMod 8) ≠ 7 := by decide
@[simp] private theorem eight_ne_4_0 : (4 : ZMod 8) ≠ 0 := by decide
@[simp] private theorem eight_ne_4_1 : (4 : ZMod 8) ≠ 1 := by decide
@[simp] private theorem eight_ne_4_2 : (4 : ZMod 8) ≠ 2 := by decide
@[simp] private theorem eight_ne_4_3 : (4 : ZMod 8) ≠ 3 := by decide
@[simp] private theorem eight_ne_4_5 : (4 : ZMod 8) ≠ 5 := by decide
@[simp] private theorem eight_ne_4_6 : (4 : ZMod 8) ≠ 6 := by decide
@[simp] private theorem eight_ne_4_7 : (4 : ZMod 8) ≠ 7 := by decide
@[simp] private theorem eight_ne_5_0 : (5 : ZMod 8) ≠ 0 := by decide
@[simp] private theorem eight_ne_5_1 : (5 : ZMod 8) ≠ 1 := by decide
@[simp] private theorem eight_ne_5_2 : (5 : ZMod 8) ≠ 2 := by decide
@[simp] private theorem eight_ne_5_3 : (5 : ZMod 8) ≠ 3 := by decide
@[simp] private theorem eight_ne_5_4 : (5 : ZMod 8) ≠ 4 := by decide
@[simp] private theorem eight_ne_5_6 : (5 : ZMod 8) ≠ 6 := by decide
@[simp] private theorem eight_ne_5_7 : (5 : ZMod 8) ≠ 7 := by decide
@[simp] private theorem eight_ne_6_0 : (6 : ZMod 8) ≠ 0 := by decide
@[simp] private theorem eight_ne_6_1 : (6 : ZMod 8) ≠ 1 := by decide
@[simp] private theorem eight_ne_6_2 : (6 : ZMod 8) ≠ 2 := by decide
@[simp] private theorem eight_ne_6_3 : (6 : ZMod 8) ≠ 3 := by decide
@[simp] private theorem eight_ne_6_4 : (6 : ZMod 8) ≠ 4 := by decide
@[simp] private theorem eight_ne_6_5 : (6 : ZMod 8) ≠ 5 := by decide
@[simp] private theorem eight_ne_6_7 : (6 : ZMod 8) ≠ 7 := by decide
@[simp] private theorem eight_ne_7_0 : (7 : ZMod 8) ≠ 0 := by decide
@[simp] private theorem eight_ne_7_1 : (7 : ZMod 8) ≠ 1 := by decide
@[simp] private theorem eight_ne_7_2 : (7 : ZMod 8) ≠ 2 := by decide
@[simp] private theorem eight_ne_7_3 : (7 : ZMod 8) ≠ 3 := by decide
@[simp] private theorem eight_ne_7_4 : (7 : ZMod 8) ≠ 4 := by decide
@[simp] private theorem eight_ne_7_5 : (7 : ZMod 8) ≠ 5 := by decide
@[simp] private theorem eight_ne_7_6 : (7 : ZMod 8) ≠ 6 := by decide
@[simp] private theorem eight_unit_0 : ¬ IsUnit (0 : ZMod 8) := by decide
@[simp] private theorem eight_cast_0 : (ZMod.cast (0 : ZMod 8) : ZMod 4) = 0 := by decide
@[simp] private theorem eight_one_0 : (1 : DirichletCharacter ℝ 8) (0 : ZMod 8) = 0 := by
  exact MulChar.map_nonunit _ eight_unit_0
@[simp] private theorem eight_unit_1 : IsUnit (1 : ZMod 8) := by decide
@[simp] private theorem eight_cast_1 : (ZMod.cast (1 : ZMod 8) : ZMod 4) = 1 := by decide
@[simp] private theorem eight_one_1 : (1 : DirichletCharacter ℝ 8) (1 : ZMod 8) = 1 := by
  exact MulChar.one_apply eight_unit_1
@[simp] private theorem eight_unit_2 : ¬ IsUnit (2 : ZMod 8) := by decide
@[simp] private theorem eight_cast_2 : (ZMod.cast (2 : ZMod 8) : ZMod 4) = 2 := by decide
@[simp] private theorem eight_one_2 : (1 : DirichletCharacter ℝ 8) (2 : ZMod 8) = 0 := by
  exact MulChar.map_nonunit _ eight_unit_2
@[simp] private theorem eight_unit_3 : IsUnit (3 : ZMod 8) := by decide
@[simp] private theorem eight_cast_3 : (ZMod.cast (3 : ZMod 8) : ZMod 4) = 3 := by decide
@[simp] private theorem eight_one_3 : (1 : DirichletCharacter ℝ 8) (3 : ZMod 8) = 1 := by
  exact MulChar.one_apply eight_unit_3
@[simp] private theorem eight_unit_4 : ¬ IsUnit (4 : ZMod 8) := by decide
@[simp] private theorem eight_cast_4 : (ZMod.cast (4 : ZMod 8) : ZMod 4) = 0 := by decide
@[simp] private theorem eight_one_4 : (1 : DirichletCharacter ℝ 8) (4 : ZMod 8) = 0 := by
  exact MulChar.map_nonunit _ eight_unit_4
@[simp] private theorem eight_unit_5 : IsUnit (5 : ZMod 8) := by decide
@[simp] private theorem eight_cast_5 : (ZMod.cast (5 : ZMod 8) : ZMod 4) = 1 := by decide
@[simp] private theorem eight_one_5 : (1 : DirichletCharacter ℝ 8) (5 : ZMod 8) = 1 := by
  exact MulChar.one_apply eight_unit_5
@[simp] private theorem eight_unit_6 : ¬ IsUnit (6 : ZMod 8) := by decide
@[simp] private theorem eight_cast_6 : (ZMod.cast (6 : ZMod 8) : ZMod 4) = 2 := by decide
@[simp] private theorem eight_one_6 : (1 : DirichletCharacter ℝ 8) (6 : ZMod 8) = 0 := by
  exact MulChar.map_nonunit _ eight_unit_6
@[simp] private theorem eight_unit_7 : IsUnit (7 : ZMod 8) := by decide
@[simp] private theorem eight_cast_7 : (ZMod.cast (7 : ZMod 8) : ZMod 4) = 3 := by decide
@[simp] private theorem eight_one_7 : (1 : DirichletCharacter ℝ 8) (7 : ZMod 8) = 1 := by
  exact MulChar.one_apply eight_unit_7

noncomputable def realFourCharacter : DirichletCharacter ℝ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℝ)

noncomputable def realEightCharacter : DirichletCharacter ℝ 8 :=
  ZMod.χ₈.ringHomComp (Int.castRingHom ℝ)

noncomputable def realEightCharacter' : DirichletCharacter ℝ 8 :=
  ZMod.χ₈'.ringHomComp (Int.castRingHom ℝ)

private theorem enumerate_eight (x : ZMod 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem real_character_four (ψ : DirichletCharacter ℝ 4) (hψ : ψ ≠ 1) :
    ψ = realFourCharacter := by
  letI := ZMod.isCyclic_units_four
  apply real_character_unique_of_cyclic ψ _ hψ
  intro he
  have hh := congrArg (fun χ : DirichletCharacter ℝ 4 => χ (3 : ZMod 4)) he
  norm_num [realFourCharacter, MulChar.ringHomComp_apply, ZMod.χ₄, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at hh

theorem real_character_eight_table (ψ : DirichletCharacter ℝ 8) :
    ∀ x : ZMod 8, ψ x =
      if x = 1 then 1 else if x = 3 then ψ 3 else
      if x = 5 then ψ 5 else if x = 7 then ψ 3 * ψ 5 else 0 := by
  have h7 : ψ (7 : ZMod 8) = ψ 3 * ψ 5 := by
    rw [← map_mul]
    rfl
  intro x
  rcases enumerate_eight x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [h7, MulChar.map_nonunit ψ (by decide : ¬ IsUnit (0 : ZMod 8)),
    MulChar.map_nonunit ψ (by decide : ¬ IsUnit (2 : ZMod 8)),
    MulChar.map_nonunit ψ (by decide : ¬ IsUnit (4 : ZMod 8)),
    MulChar.map_nonunit ψ (by decide : ¬ IsUnit (6 : ZMod 8))]

theorem real_character_eight_cases (ψ : DirichletCharacter ℝ 8) :
    ψ = 1 ∨ ψ = DirichletCharacter.changeLevel (by decide : 4 ∣ 8) realFourCharacter ∨
    ψ = realEightCharacter ∨ ψ = realEightCharacter' := by
  have h3 : ψ (3 : ZMod 8) = 1 ∨ ψ 3 = -1 := by
    rcases real_character_quadratic ψ (3 : ZMod 8) with hz | hp | hn
    · exact ((MulChar.apply_ne_zero_iff.mpr (by decide : IsUnit (3 : ZMod 8))) hz).elim
    · exact Or.inl hp
    · exact Or.inr hn
  have h5 : ψ (5 : ZMod 8) = 1 ∨ ψ 5 = -1 := by
    rcases real_character_quadratic ψ (5 : ZMod 8) with hz | hp | hn
    · exact ((MulChar.apply_ne_zero_iff.mpr (by decide : IsUnit (5 : ZMod 8))) hz).elim
    · exact Or.inl hp
    · exact Or.inr hn
  rcases h3 with h3 | h3 <;> rcases h5 with h5 | h5
  · left
    apply DFunLike.ext
    intro x
    rw [real_character_eight_table]
    rcases enumerate_eight x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [h3,h5]
  · right; right; right
    apply DFunLike.ext
    intro x
    rw [real_character_eight_table]
    rcases enumerate_eight x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [h3,h5,realEightCharacter',MulChar.ringHomComp_apply,ZMod.χ₈']
  · right; left
    apply MulChar.ext
    intro u
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    have hu := u.isUnit
    generalize he : (u : ZMod 8) = x at *
    rw [real_character_eight_table]
    rcases enumerate_eight x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (eight_unit_0 hu).elim
      | exact (eight_unit_2 hu).elim
      | exact (eight_unit_4 hu).elim
      | exact (eight_unit_6 hu).elim
      | norm_num [h3, h5, realFourCharacter, MulChar.ringHomComp_apply, ZMod.χ₄]
  · right; right; left
    apply DFunLike.ext
    intro x
    rw [real_character_eight_table]
    rcases enumerate_eight x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [h3,h5,realEightCharacter,MulChar.ringHomComp_apply,ZMod.χ₈]

end MissingLinnik

end

/- MissingLinnik.MontgomeryVaughanTwoPower -/
section

namespace MissingLinnik

theorem square_root_two_power (a : ℤ) (ha : 8 ∣ a-1) (n : ℕ) :
    ∃ b : ℤ, Odd b ∧ (2:ℤ)^(n+3) ∣ b^2-a := by
  induction n with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    norm_num
    convert dvd_neg.mpr ha using 1 <;> (first | rfl | ring)
  | succ n ih =>
    obtain ⟨b, hb, t, ht⟩ := ih
    obtain ⟨c, hc⟩ := hb
    let e : ℤ := t % 2
    have he : 2 ∣ t + b*e := by
      refine ⟨t/2 + e*(c+1), ?_⟩
      have hmod := Int.emod_add_ediv_mul t 2
      dsimp [e]
      rw [hc]
      nlinarith
    obtain ⟨v, hv⟩ := he
    refine ⟨b + 2^(n+2)*e, ?_, ?_⟩
    · refine ⟨c + 2^(n+1)*e, ?_⟩
      rw [hc]
      ring
    · refine ⟨v + 2^n*e^2, ?_⟩
      have hh : b^2-a = 2^(n+3)*t := ht
      calc
        (b+2^(n+2)*e)^2-a =
            2^(n+3)*(t+b*e) + 2^(2*n+4)*e^2 := by
          rw [show 2*n+4 = (n+2)+(n+2) by omega]
          simp only [pow_add] at hh ⊢
          nlinarith only [hh]
        _ = 2^(n+1+3)*(v+2^n*e^2) := by
          rw [hv]
          simp only [pow_add, pow_one]
          ring

theorem isSquare_of_cast_eight_eq_one (n : ℕ) (x : ZMod (2^(n+3)))
    (hx : (ZMod.cast x : ZMod 8) = 1) : IsSquare x := by
  have hd : 8 ∣ 2^(n+3) := by
    exact Nat.pow_dvd_pow 2 (show 3 ≤ n + 3 by omega)
  have ha : (8:ℤ) ∣ (x.val:ℤ)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    have he : ((x.val:ℕ):ZMod 8) = 1 := by
      calc
        (x.val:ZMod 8) = ZMod.cast (x.val:ZMod (2^(n+3))) :=
          (ZMod.cast_natCast hd x.val).symm
        _ = 1 := by simpa only [ZMod.natCast_zmod_val] using hx
    rw [he, sub_self]
  obtain ⟨b, _, hb⟩ := square_root_two_power (x.val:ℤ) ha n
  have hb' : ((b^2-(x.val:ℤ):ℤ):ZMod (2^(n+3))) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa using hb
  push_cast at hb'
  rw [ZMod.natCast_val, sub_eq_zero] at hb'
  exact ⟨(b:ZMod (2^(n+3))), by simpa [pow_two] using hb'.symm⟩

theorem real_character_two_power_factors_eight (n : ℕ)
    (ψ : DirichletCharacter ℝ (2^(n+3))) : ψ.FactorsThrough 8 := by
  have hd : 8 ∣ 2^(n+3) := by
    exact Nat.pow_dvd_pow 2 (show 3 ≤ n + 3 by omega)
  letI : NeZero (2^(n+3)) := ⟨by positivity⟩
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := ψ) hd).mpr
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have hu' : (ZMod.cast (u:ZMod (2^(n+3))) : ZMod 8) = 1 := by
    have hh := congrArg (fun v : (ZMod 8)ˣ => (v:ZMod 8)) hu
    simpa only [ZMod.unitsMap_val, Units.val_one] using hh
  obtain ⟨b, hb⟩ := isSquare_of_cast_eight_eq_one n _ hu'
  apply Units.ext
  change ψ (u:ZMod (2^(n+3))) = 1
  have hn : ψ (u:ZMod (2^(n+3))) ≠ 0 := MulChar.apply_ne_zero_iff.mpr u.isUnit
  rw [hb, map_mul]
  rcases real_character_quadratic ψ b with h | h | h
  · rw [hb, map_mul, h, zero_mul] at hn
    exact (hn rfl).elim
  · rw [h]; norm_num
  · rw [h]; norm_num

end MissingLinnik

end

/- MissingLinnik.MontgomeryVaughanReciprocity -/
section

namespace MissingLinnik

def primeDiscriminant (p : ℕ) : ℤ := (-1)^(p/2) * p

theorem primeDiscriminant_natAbs (p : ℕ) : (primeDiscriminant p).natAbs = p := by
  simp [primeDiscriminant, Int.natAbs_mul, Int.natAbs_pow]

theorem primeDiscriminant_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q (primeDiscriminant p) = legendreSym p q := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr hq
  have hpow : legendreSym q ((-1:ℤ)^(p/2)) = (legendreSym q (-1))^(p/2) :=
    map_pow (legendreSym.hom q) (-1) (p/2)
  rw [primeDiscriminant, legendreSym.mul, hpow, legendreSym.at_neg_one hq,
    ZMod.χ₄_eq_neg_one_pow hodd, ← pow_mul, Nat.mul_comm (q/2) (p/2),
    legendreSym.quadratic_reciprocity' hp hq, ← mul_assoc, ← pow_two,
    ← pow_mul, Nat.mul_comm _ 2, pow_mul]
  norm_num

theorem real_character_prime_discriminant (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (ψ : DirichletCharacter ℝ p) (hψ : ψ ≠ 1) :
    ψ (q : ZMod p) = (legendreSym q (primeDiscriminant p) : ℝ) := by
  rw [real_character_prime_eq_legendre p hp ψ hψ, primeDiscriminant_reciprocity p q hp hq]
  simp [realLegendreCharacter, legendreSym]

end MissingLinnik

end

/- MissingLinnik.MontgomeryVaughanProduct -/
section

namespace MissingLinnik

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def characterFirstFactor (χ : MulChar (R × S) ℝ) : MulChar R ℝ where
  toFun r := χ (r,1)
  map_one' := χ.map_one
  map_mul' r t := by simpa using χ.map_mul (r,1) (t,1)
  map_nonunit' r hr := by
    apply χ.map_nonunit
    intro hu
    exact hr (hu.map (RingHom.fst R S))

noncomputable def characterSecondFactor (χ : MulChar (R × S) ℝ) : MulChar S ℝ where
  toFun s := χ (1,s)
  map_one' := χ.map_one
  map_mul' s t := by simpa using χ.map_mul (1,s) (1,t)
  map_nonunit' s hs := by
    apply χ.map_nonunit
    intro hu
    exact hs (hu.map (RingHom.snd R S))

theorem character_product_decomposition (χ : MulChar (R × S) ℝ) (r : R) (s : S) :
    χ (r,s) = characterFirstFactor χ r * characterSecondFactor χ s := by
  change χ (r,s) = χ (r,1) * χ (1,s)
  simpa using χ.map_mul (r,1) (1,s)

noncomputable def characterTransport (e : R ≃+* S) (χ : MulChar R ℝ) : MulChar S ℝ where
  toFun s := χ (e.symm s)
  map_one' := by simp
  map_mul' s t := by simp
  map_nonunit' s hs := by
    apply χ.map_nonunit
    intro hu
    apply hs
    simpa using hu.map e.toMonoidHom

theorem real_character_crt_decomposition (m n : ℕ) (hmn : m.Coprime n)
    (ψ : DirichletCharacter ℝ (m*n)) :
    ∃ χ : DirichletCharacter ℝ m, ∃ θ : DirichletCharacter ℝ n,
      ∀ a : ℤ, ψ (a : ZMod (m*n)) = χ (a : ZMod m) * θ (a : ZMod n) := by
  let e := ZMod.chineseRemainder hmn
  let η := characterTransport e ψ
  refine ⟨characterFirstFactor η, characterSecondFactor η, ?_⟩
  intro a
  have ht : η ((a : ZMod m),(a : ZMod n)) = ψ (a : ZMod (m*n)) := by
    change ψ (e.symm (a : ZMod m × ZMod n)) = ψ (a : ZMod (m*n))
    rw [map_intCast]
  rw [← ht]
  exact character_product_decomposition η _ _

end MissingLinnik

end

/- MissingLinnik.MontgomeryVaughanAssembly -/
section

namespace MissingLinnik

def HasWeakQuadraticRepresentative {f : ℕ} (ψ : DirichletCharacter ℝ f) : Prop :=
  ∃ d : ℤ, d.natAbs ≤ f ∧
    ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ψ (p : ZMod f) = -1 →
      @legendreSym p ⟨hp⟩ d = -1

def HasCoprimeQuadraticRepresentative {N : ℕ} (χ : DirichletCharacter ℝ N) : Prop :=
  ∃ d : ℤ, d.natAbs ≤ N ∧ ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → p.Coprime N →
    χ (p:ZMod N) = (@legendreSym p ⟨hp⟩ d : ℝ)

theorem principal_coprime_representative (N : ℕ) (hN : 1 ≤ N) :
    HasCoprimeQuadraticRepresentative (1 : DirichletCharacter ℝ N) := by
  refine ⟨1, by simpa, ?_⟩
  intro p hp _ hc
  letI : Fact p.Prime := ⟨hp⟩
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p N).mpr hc), legendreSym.at_one]
  norm_num

theorem coprime_representative_changeLevel {m N : ℕ} (hm : m ∣ N)
    (χ : DirichletCharacter ℝ m) (hχ : HasCoprimeQuadraticRepresentative χ) :
    HasCoprimeQuadraticRepresentative (DirichletCharacter.changeLevel hm χ) := by
  by_cases hN : N = 0
  · subst N
    obtain ⟨d, hd, hh⟩ := hχ
    refine ⟨0, by simp, ?_⟩
    intro p hp hp2 hc
    simp only [Nat.coprime_zero_right] at hc
    exact (hp.ne_one hc).elim
  obtain ⟨d, hd, hh⟩ := hχ
  refine ⟨d, hd.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hm), ?_⟩
  intro p hp hp2 hc
  have hu := (ZMod.isUnit_iff_coprime p N).mpr hc
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hm hu.unit
  rw [hu.unit_spec, ZMod.cast_natCast hm] at he
  rw [he]
  exact hh p hp hp2 (hc.of_dvd_right hm)

theorem coprime_representative_odd_prime_power (p k : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hk : 0 < k) (χ : DirichletCharacter ℝ (p^k)) :
    HasCoprimeQuadraticRepresentative χ := by
  by_cases hχ : χ = 1
  · rw [hχ]; exact principal_coprime_representative _ (one_le_pow₀ (Fact.out : p.Prime).one_le)
  rw [real_character_prime_power_eq_legendre p k hp hk χ hχ]
  apply coprime_representative_changeLevel
  refine ⟨primeDiscriminant p, (primeDiscriminant_natAbs p).le, ?_⟩
  intro q hq hq2 _
  letI : Fact q.Prime := ⟨hq⟩
  exact real_character_prime_discriminant p q hp hq2 _ (realLegendreCharacter_nonprincipal p hp)

theorem coprime_representative_four (χ : DirichletCharacter ℝ 4) :
    HasCoprimeQuadraticRepresentative χ := by
  by_cases hχ : χ = 1
  · rw [hχ]; exact principal_coprime_representative _ (by norm_num)
  refine ⟨-1, by norm_num, ?_⟩
  intro p hp hp2 _
  letI : Fact p.Prime := ⟨hp⟩
  rw [real_character_four χ hχ, legendreSym.at_neg_one hp2]
  rfl

theorem coprime_representative_eight (χ : DirichletCharacter ℝ 8) :
    HasCoprimeQuadraticRepresentative χ := by
  rcases real_character_eight_cases χ with h | h | h | h
  · rw [h]; exact principal_coprime_representative _ (by norm_num)
  · rw [h]; exact coprime_representative_changeLevel _ _ (coprime_representative_four _)
  · refine ⟨2, by norm_num, ?_⟩
    intro p hp hp2 _
    letI : Fact p.Prime := ⟨hp⟩
    rw [h, legendreSym.at_two hp2]
    rfl
  · refine ⟨-2, by norm_num, ?_⟩
    intro p hp hp2 _
    letI : Fact p.Prime := ⟨hp⟩
    rw [h, legendreSym.at_neg_two hp2]
    rfl

theorem coprime_representative_two_power (k : ℕ) (χ : DirichletCharacter ℝ (2^k)) :
    HasCoprimeQuadraticRepresentative χ := by
  rcases k with _ | _ | _ | k
  · rw [DirichletCharacter.level_one' χ (by norm_num)]
    exact principal_coprime_representative _ (by norm_num)
  · have he : χ = 1 := by
      apply MulChar.ext
      intro u
      have hu : u = 1 := by
        apply Units.ext
        have hunit := u.isUnit
        generalize he : (u : ZMod (2^(0+1))) = x at *
        fin_cases x
        · exact ((by decide : ¬ IsUnit (0 : ZMod (2^(0+1)))) hunit).elim
        · rfl
      rw [hu]
      simp
    rw [he]
    exact principal_coprime_representative _ (by norm_num)
  · exact coprime_representative_four χ
  · have hf := real_character_two_power_factors_eight k χ
    rw [hf.eq_changeLevel]
    exact coprime_representative_changeLevel _ _ (coprime_representative_eight _)

theorem coprime_representative_product (m n : ℕ) (hmn : m.Coprime n)
    (hm : ∀ χ : DirichletCharacter ℝ m, HasCoprimeQuadraticRepresentative χ)
    (hn : ∀ χ : DirichletCharacter ℝ n, HasCoprimeQuadraticRepresentative χ)
    (ψ : DirichletCharacter ℝ (m*n)) : HasCoprimeQuadraticRepresentative ψ := by
  obtain ⟨χ, θ, he⟩ := real_character_crt_decomposition m n hmn ψ
  obtain ⟨d, hd, hχ⟩ := hm χ
  obtain ⟨e, hd', hθ⟩ := hn θ
  refine ⟨d*e, ?_, ?_⟩
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hd hd'
  · intro p hp hp2 hc
    letI : Fact p.Prime := ⟨hp⟩
    have hh := he (p:ℤ)
    push_cast at hh
    rw [hh, hχ p hp hp2 (hc.of_dvd_right (dvd_mul_right m n)),
      hθ p hp hp2 (hc.of_dvd_right (dvd_mul_left n m)), legendreSym.mul, Int.cast_mul]

theorem montgomeryVaughan_coprime_representative (N : ℕ) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℝ N) : HasCoprimeQuadraticRepresentative χ := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    rw [DirichletCharacter.level_one χ]
    exact principal_coprime_representative _ (by norm_num)
  | prime_pow p k hp hk =>
    letI : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst p; exact coprime_representative_two_power k χ
    · exact coprime_representative_odd_prime_power p k hp2 hk χ
  | coprime m n hm hn hmn ih ih' =>
    exact coprime_representative_product m n hmn (ih (by omega)) (ih' (by omega)) χ

theorem montgomeryVaughan_representative (N : ℕ) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℝ N) : HasWeakQuadraticRepresentative χ := by
  obtain ⟨d, hd, hh⟩ := montgomeryVaughan_coprime_representative N hN χ
  refine ⟨d, hd, ?_⟩
  intro p hp hp2 hneg
  have hu : IsUnit (p:ZMod N) := MulChar.apply_ne_zero_iff.mp (by rw [hneg]; norm_num)
  have he := hh p hp hp2 ((ZMod.isUnit_iff_coprime p N).mp hu)
  rw [hneg] at he
  exact_mod_cast he.symm

end MissingLinnik

end

/- MissingLinnik.Statements -/
section

namespace MissingLinnik

noncomputable section

def negativePrimeMass {f : ℕ} (ψ : DirichletCharacter ℝ f) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter
    (fun p => Nat.Prime p ∧ ψ (p : ZMod f) = -1), Real.log p / p

def AntiConcentrationBounds (A : ℕ → ℕ) : Prop :=
  ∀ (k f : ℕ), 1 ≤ f → ∀ (ψ : DirichletCharacter ℝ f),
    ψ.IsPrimitive → ψ ≠ 1 → ∀ x : ℝ,
    (f : ℝ) ^ A k ≤ x →
      negativePrimeMass ψ x ≤ (1 / 2 + 1 / ((k : ℝ) + 1)) * Real.log x

end
end MissingLinnik

end

/- MissingLinnik.QuadraticRoot -/
section

namespace MissingLinnik

theorem exists_quadratic_root (d : ℤ) :
    ∃ a : ℂ, a^2 = d ∧ ‖a‖^2 = (d.natAbs : ℝ) := by
  have hex : ∃ a : ℂ, a^2 = d := by
    by_cases hd : (0:ℝ) ≤ d
    · refine ⟨(Real.sqrt (d:ℝ):ℂ), ?_⟩
      have hs := Real.sq_sqrt hd
      exact_mod_cast hs
    · refine ⟨(Real.sqrt (-(d:ℝ)):ℂ)*Complex.I, ?_⟩
      rw [mul_pow, Complex.I_sq]
      have hs := Real.sq_sqrt (show 0 ≤ -(d:ℝ) by linarith)
      have hc : (Real.sqrt (-(d:ℝ)):ℂ)^2 = -(d:ℂ) := by exact_mod_cast hs
      rw [hc]
      ring
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,ha,?_⟩
  have hh := congrArg norm ha
  simpa using hh

end MissingLinnik

end

/- OneParameter -/
section

namespace MissingLinnik.CurrentPaper

set_option maxHeartbeats 800000 in
theorem one_parameter (t f : ℕ) (ht : 3 ≤ t) (hf : 2 ≤ f)
    (ψ : DirichletCharacter ℝ f) (hprim : ψ.IsPrimitive)
    (x : ℝ) (hx : (f : ℝ)^(t^2) ≤ x) :
    negativePrimeMass ψ x ≤ (1/2 + 70000/(t:ℝ))*Real.log x := by
  classical
  have htr : (3:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hfr : (2:ℝ) ≤ f := by exact_mod_cast hf
  have hf1 : (1:ℝ) ≤ f := by linarith
  have hx1 : 1 ≤ x := (one_le_pow₀ hf1).trans hx
  obtain ⟨d,hdq,hchar⟩ := montgomeryVaughan_representative f (by omega) ψ
  obtain ⟨a,ha,hasize⟩ := exists_quadratic_root d
  let T := (Finset.range (Nat.floor x+1)).filter
    (fun p => Nat.Prime p ∧ ψ (p:ZMod f) = -1)
  let P := T.erase 2
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1
  have hupper : ∀ p ∈ P, (p:ℝ) ≤ x := by
    intro p hp
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
    exact (show (p:ℝ) ≤ ⌊x⌋₊ by exact_mod_cast (show p ≤ ⌊x⌋₊ by omega)).trans
      (Nat.floor_le (by linarith))
  have hinert : ∀ p (hp : p ∈ P), @legendreSym p ⟨hprime p hp⟩ d = -1 := by
    intro p hp
    exact hchar p (hprime p hp) (Finset.mem_erase.mp hp).1
      (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.2
  have hh := prime_set_bound_linear (1024*t) ⌊x⌋₊ (by omega)
    (Nat.le_floor (by simpa using hx1)) d a ha (f:ℝ) hf1
    (by rw [hasize]; exact_mod_cast hdq) P hprime
    (fun p hp => Nat.le_floor (hupper p hp)) hinert
  have hlog := Real.log_le_log
    (show (0:ℝ) < ⌊x⌋₊ by exact_mod_cast (show 0 < ⌊x⌋₊ by
      have hflo : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx1); omega))
    (Nat.floor_le (by linarith : 0 ≤ x))
  have hm := mul_le_mul_of_nonneg_left hlog
    (show (0:ℝ) ≤ 1/2+2048/((1024*t:ℕ):ℝ) by positivity)
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hsplit : negativePrimeMass ψ x ≤ (∑ p ∈ P, Real.log p/p)+1/2 := by
    change (∑ p ∈ T, Real.log p/p) ≤ _
    by_cases h2 : 2 ∈ T
    · have he := Finset.sum_erase_add T (fun p : ℕ => Real.log p/p) h2
      dsimp only [P]
      norm_num at he
      linarith
    · simp only [P,Finset.erase_eq_of_notMem h2]
      linarith
  have hlogf : 1/2 ≤ Real.log (f:ℝ) := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hm := Real.log_le_log (by norm_num : (0:ℝ)<2) hfr
    norm_num at hh
    linarith
  have hscale := Real.log_le_log (pow_pos (by linarith : (0:ℝ)<f) _) hx
  rw [Real.log_pow] at hscale
  push_cast at hh hm hscale
  have hcoef : 2048 / (1024*(t:ℝ)) = 2/(t:ℝ) := by field_simp; ring
  rw [hcoef] at hh hm
  have hpre : negativePrimeMass ψ x ≤
      (1/2+2/(t:ℝ))*Real.log x + Real.log f + 32768*(t:ℝ)+1/2 := by
    linarith
  have hsmall : (t:ℝ)*Real.log f ≤ Real.log x := by
    nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)^2-t by nlinarith) (show 0 ≤ Real.log (f:ℝ) by linarith)]
  have hlarge : (t:ℝ)^2/2 ≤ Real.log x := by nlinarith
  apply (mul_le_mul_iff_right₀ ht0).mp
  have hpre' := mul_le_mul_of_nonneg_right hpre (le_of_lt ht0)
  have htwo : (2/(t:ℝ))*(t:ℝ) = 2 := div_mul_cancel₀ _ (ne_of_gt ht0)
  have hseven : (70000/(t:ℝ))*(t:ℝ) = 70000 := div_mul_cancel₀ _ (ne_of_gt ht0)
  nlinarith [htwo,hseven]

end MissingLinnik.CurrentPaper

end

/- MissingLinnik.SelbergIdentity -/
section

namespace MissingLinnik

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

noncomputable def logWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩

@[simp] theorem logWeight_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logWeight f n = Real.log n * f n := rfl

theorem logWeight_mul (f g : ArithmeticFunction ℝ) :
    logWeight (f * g) = logWeight f * g + f * logWeight g := by
  ext n
  simp only [logWeight_apply, ArithmeticFunction.mul_apply,
    ArithmeticFunction.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have hd1 : d.1 ≠ 0 := by intro h; simp [h] at hprod; exact hn hprod.symm
  have hd2 : d.2 ≠ 0 := by intro h; simp [h] at hprod; exact hn hprod.symm
  rw [← hprod, Nat.cast_mul, Real.log_mul (by exact_mod_cast hd1) (by exact_mod_cast hd2)]
  ring

theorem logWeight_zeta : logWeight (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [logWeight, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn, hn]

theorem selberg_identity :
    (μ : ArithmeticFunction ℝ) * logWeight ArithmeticFunction.log =
      logWeight Λ + Λ * Λ := by
  have h := logWeight_mul (ζ : ArithmeticFunction ℝ) Λ
  rw [ArithmeticFunction.zeta_mul_vonMangoldt, logWeight_zeta] at h
  rw [h, mul_add, ← mul_assoc,
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,
    ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul, add_comm]

end MissingLinnik

end

/- MissingLinnik.SelbergSquare -/
section

namespace MissingLinnik

open Finset

theorem selberg_square_majorant (P : ℕ) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ P) (h1 : 1 ∈ D)
    (ρ : ℕ → ℝ) (hρ : ρ 1 = 1) (n : ℕ) :
    (if n.Coprime P then (1:ℝ) else 0) ≤
      (∑ d ∈ D, if d ∣ n then ρ d else 0)^2 := by
  classical
  split_ifs with hn
  · have he : (∑ d ∈ D, if d ∣ n then ρ d else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [hρ]
      · intro d hd hd1
        have hdn : ¬ d ∣ n := by
          intro hdn
          have hh : d ∣ 1 := by
            rw [← hn]
            exact Nat.dvd_gcd hdn (hD d hd)
          exact hd1 (Nat.dvd_one.mp hh)
        simp [hdn]
      · exact fun h => (h h1).elim
    rw [he]; norm_num
  · exact sq_nonneg _

theorem sum_selberg_square (A D : Finset ℕ) (ρ : ℕ → ℝ) :
    (∑ n ∈ A, (∑ d ∈ D, if d ∣ n then ρ d else 0)^2) =
      ∑ d ∈ D, ∑ e ∈ D, ρ d * ρ e *
        ((A.filter (fun n => d.lcm e ∣ n)).card:ℝ) := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [show ((A.filter (fun n => d.lcm e ∣ n)).card:ℝ) =
      ∑ n ∈ A, if d.lcm e ∣ n then (1:ℝ) else 0 by simp]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Nat.lcm_dvd_iff]
  split_ifs <;> simp_all [mul_comm]

theorem selberg_square_bound (A D : Finset ℕ) (P : ℕ)
    (hD : ∀ d ∈ D, d ∣ P) (h1 : 1 ∈ D)
    (ρ : ℕ → ℝ) (hρ : ρ 1 = 1) (t : ℝ)
    (hcount : ∀ d ∈ D, ∀ e ∈ D,
      |((A.filter (fun n => d.lcm e ∣ n)).card:ℝ) - t/(d.lcm e)| ≤ 1) :
    ((A.filter (fun n => n.Coprime P)).card:ℝ) ≤
      t*(∑ d ∈ D, ∑ e ∈ D, ρ d * ρ e / (d.lcm e)) +
        (∑ d ∈ D, |ρ d|)^2 := by
  classical
  have hmajor : ((A.filter (fun n => n.Coprime P)).card:ℝ) ≤
      ∑ n ∈ A, (∑ d ∈ D, if d ∣ n then ρ d else 0)^2 := by
    calc
      _ = ∑ n ∈ A, if n.Coprime P then (1:ℝ) else 0 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun n _ => selberg_square_majorant P D hD h1 ρ hρ n)
  rw [sum_selberg_square] at hmajor
  have ht (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
      ρ d*ρ e*((A.filter (fun n => d.lcm e ∣ n)).card:ℝ) ≤
        t*(ρ d*ρ e/(d.lcm e)) + |ρ d| *|ρ e| := by
    have hh := mul_le_mul_of_nonneg_left (hcount d hd e he) (abs_nonneg (ρ d*ρ e))
    have hl := le_abs_self (ρ d*ρ e*
      (((A.filter (fun n => d.lcm e ∣ n)).card:ℝ)-t/(d.lcm e)))
    simp only [abs_mul] at hl hh
    have heq : ρ d*ρ e*(t/(d.lcm e)) = t*(ρ d*ρ e/(d.lcm e)) := by ring
    nlinarith only [hh,hl,heq]
  have hs := Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => ht d hd e he))
  have heq : (∑ d ∈ D, ∑ e ∈ D, (t*(ρ d*ρ e/(d.lcm e)) + |ρ d| *|ρ e|)) =
      t*(∑ d ∈ D, ∑ e ∈ D, ρ d*ρ e/(d.lcm e))+(∑ d ∈ D, |ρ d|)^2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, pow_two, Finset.sum_mul]
  exact hmajor.trans (heq ▸ hs)

end MissingLinnik

end

/- MissingLinnik.ProgressionCount -/
section

namespace MissingLinnik

theorem progression_count_error (N q b : ℕ) (hq : 0 < q) :
    |(((Finset.range N).filter (fun n => Nat.ModEq q n b)).card:ℝ) - (N:ℝ)/q| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hq b]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hmod : ((N % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt N hq
  have hmod0 : (0 : ℝ) ≤ ((N % q : ℕ) : ℝ) := Nat.cast_nonneg _
  have he : (N:ℝ) = (N/q:ℕ)*q + (N%q:ℕ) := by
    exact_mod_cast (show N = N/q*q+N%q by simpa [Nat.mul_comm] using (Nat.div_add_mod N q).symm)
  have hdiv : (N:ℝ)/q*q = N := div_mul_cancel₀ _ hqR.ne'
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [he,hmod,hmod0,hdiv,hqR]

theorem progression_multiples_filter (N q b d : ℕ) (hc : q.Coprime d) :
    (((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter (fun n => d ∣ n)) =
      (Finset.range N).filter (fun n => Nat.ModEq (q*d) n (Nat.chineseRemainder hc b 0)) := by
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hN,hq⟩,hd⟩
    exact ⟨hN,Nat.chineseRemainder_modEq_unique hc hq (Nat.modEq_zero_iff_dvd.mpr hd)⟩
  · rintro ⟨hN,h⟩
    have hq := h.of_dvd (dvd_mul_right q d)
    have hd := h.of_dvd (dvd_mul_left d q)
    exact ⟨⟨hN,hq.trans (Nat.chineseRemainder hc b 0).property.1⟩,
      Nat.modEq_zero_iff_dvd.mp (hd.trans (Nat.chineseRemainder hc b 0).property.2)⟩

theorem progression_multiples_count_error (N q b d : ℕ) (hq : 0 < q)
    (hd : 0 < d) (hc : q.Coprime d) :
    |((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => d ∣ n)).card:ℝ) - (N:ℝ)/(q*d)| ≤ 1 := by
  rw [progression_multiples_filter N q b d hc]
  simpa only [Nat.cast_mul] using progression_count_error N (q*d)
    (Nat.chineseRemainder hc b 0) (Nat.mul_pos hq hd)

theorem selberg_progression_square_bound (N q b P : ℕ) (hq : 0 < q) (hP : 0 < P)
    (hcop : q.Coprime P) (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ P) (h1 : 1 ∈ D)
    (ρ : ℕ → ℝ) (hρ : ρ 1 = 1) :
    ((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => n.Coprime P)).card:ℝ) ≤
      ((N:ℝ)/q)*(∑ d ∈ D, ∑ e ∈ D, ρ d*ρ e/(d.lcm e)) + (∑ d ∈ D, |ρ d|)^2 := by
  apply selberg_square_bound _ D P hD h1 ρ hρ
  intro d hd e he
  have hl : d.lcm e ∣ P := Nat.lcm_dvd (hD d hd) (hD e he)
  have hl0 : 0 < d.lcm e := Nat.pos_of_dvd_of_pos hl hP
  have hh := progression_multiples_count_error N q b (d.lcm e) hq hl0
    (hcop.of_dvd_right hl)
  simpa only [div_div] using hh

end MissingLinnik

end

/- MissingLinnik.SelbergDiagonal -/
section

namespace MissingLinnik

open Finset

theorem sum_totient_common_divisors (P d e : ℕ) (hP : P ≠ 0)
    (hd : d ∣ P) (he : e ∣ P) :
    (∑ r ∈ P.divisors, if r ∣ d ∧ r ∣ e then (r.totient:ℝ) else 0) = d.gcd e := by
  simp_rw [← Nat.dvd_gcd_iff]
  rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP ((Nat.gcd_dvd_left d e).trans hd)]
  exact_mod_cast Nat.sum_totient (d.gcd e)

theorem reciprocal_lcm_eq_gcd (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) :
    (1:ℝ)/(d.lcm e) = (d.gcd e:ℝ)/((d:ℝ)*e) := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have heR : (e:ℝ) ≠ 0 := by exact_mod_cast he
  have hlR : (d.lcm e:ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_ne_zero hd he)
  have hh : (d.gcd e:ℝ)*(d.lcm e) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  field_simp
  nlinarith only [hh]

theorem selberg_diagonalization (P : ℕ) (hP : P ≠ 0) (ρ : ℕ → ℝ) :
    (∑ d ∈ P.divisors, ∑ e ∈ P.divisors, ρ d*ρ e/(d.lcm e)) =
      ∑ r ∈ P.divisors, (r.totient:ℝ)*
        (∑ d ∈ P.divisors, if r ∣ d then ρ d/d else 0)^2 := by
  have hterm (d : ℕ) (hd : d ∈ P.divisors) (e : ℕ) (he : e ∈ P.divisors) :
      ρ d*ρ e/(d.lcm e) = ∑ r ∈ P.divisors,
        if r ∣ d ∧ r ∣ e then (r.totient:ℝ)*(ρ d/d)*(ρ e/e) else 0 := by
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP (Nat.dvd_of_mem_divisors hd)
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hP (Nat.dvd_of_mem_divisors he)
    have hh := sum_totient_common_divisors P d e hP
      (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
    calc
      _ = ((1:ℝ)/(d.lcm e))*(ρ d*ρ e) := by ring
      _ = ((d.gcd e:ℝ)/((d:ℝ)*e))*(ρ d*ρ e) := by rw [reciprocal_lcm_eq_gcd d e hd0 he0]
      _ = (∑ r ∈ P.divisors, if r ∣ d ∧ r ∣ e then (r.totient:ℝ) else 0)*
          (ρ d/d)*(ρ e/e) := by rw [hh]; ring
      _ = _ := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r hr
        split_ifs <;> simp
  calc
    _ = ∑ d ∈ P.divisors, ∑ e ∈ P.divisors, ∑ r ∈ P.divisors,
        if r ∣ d ∧ r ∣ e then (r.totient:ℝ)*(ρ d/d)*(ρ e/e) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.sum_congr rfl (fun e he => hterm d hd e he)
    _ = ∑ r ∈ P.divisors, ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
        if r ∣ d ∧ r ∣ e then (r.totient:ℝ)*(ρ d/d)*(ρ e/e) else 0 := by
      trans ∑ d ∈ P.divisors, ∑ r ∈ P.divisors, ∑ e ∈ P.divisors,
        if r ∣ d ∧ r ∣ e then (r.totient:ℝ)*(ρ d/d)*(ρ e/e) else 0
      · exact Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
      · exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> simp_all <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.UpperMobius -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem sum_over_divisor_multiples (P r : ℕ) (hP : P ≠ 0) (hr : r ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if r ∣ d then f (P/d) else 0) =
      ∑ k ∈ (P/r).divisors, f k := by
  rw [← Nat.sum_div_divisors P (fun d => if r ∣ d then f (P/d) else 0)]
  have he : (∑ d ∈ P.divisors, if r ∣ P/d then f (P/(P/d)) else 0) =
      ∑ d ∈ P.divisors, if d ∣ P/r then f d else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdP := Nat.dvd_of_mem_divisors hd
    have hiff : r ∣ P/d ↔ d ∣ P/r := by
      rw [Nat.dvd_div_iff_mul_dvd hdP, Nat.dvd_div_iff_mul_dvd hr, Nat.mul_comm]
    simp only [hiff, Nat.div_div_self hdP hP]
  rw [he, ← Finset.sum_filter,
    Nat.divisors_filter_dvd_of_dvd hP (Nat.div_dvd_of_dvd hr)]

noncomputable def upperMobiusWeight (P : ℕ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  (d:ℝ) * ∑ x ∈ (P/d).divisorsAntidiagonal, (μ x.1:ℝ) * g (P/x.2)

theorem upperMobiusWeight_transform (P r : ℕ) (hP : P ≠ 0) (hr : r ∣ P)
    (g : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if r ∣ d then upperMobiusWeight P g d/d else 0) = g r := by
  let f : ℕ → ℝ := fun n => ∑ x ∈ n.divisorsAntidiagonal, (μ x.1:ℝ)*g (P/x.2)
  have hinv : ∀ n > 0, ∑ k ∈ n.divisors, f k = g (P/n) :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun n _ => rfl)
  have he : (∑ d ∈ P.divisors, if r ∣ d then upperMobiusWeight P g d/d else 0) =
      ∑ d ∈ P.divisors, if r ∣ d then f (P/d) else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    simp only [upperMobiusWeight, mul_div_cancel_left₀ _ hdR]
    rfl
  rw [he, sum_over_divisor_multiples P r hP hr f,
    hinv (P/r) (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hr) (Nat.pos_of_ne_zero hP)),
    Nat.div_div_self hr hP]

theorem upperMobiusWeight_one (P : ℕ) (hP : P ≠ 0) (g : ℕ → ℝ) :
    upperMobiusWeight P g 1 = ∑ d ∈ P.divisors, (μ d:ℝ)*g d := by
  simp only [upperMobiusWeight, Nat.cast_one, one_mul, Nat.div_one,
    ]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a:ℝ)*g (P/b))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

theorem upperMobiusWeight_abs_le (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (g : ℕ → ℝ) :
    |upperMobiusWeight P g d| ≤ (d:ℝ)*∑ r ∈ P.divisors, |g r| := by
  have hsub : (P/d).divisors ⊆ P.divisors := by
    intro k hk
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hk).trans (Nat.div_dvd_of_dvd hd),hP⟩
  have hsum : |∑ x ∈ (P/d).divisorsAntidiagonal, (μ x.1:ℝ)*g (P/x.2)| ≤
      ∑ r ∈ P.divisors, |g r| := by
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a:ℝ)*g (P/b))]
    calc
      _ ≤ ∑ k ∈ (P/d).divisors, |(μ ((P/d)/k):ℝ)*g (P/k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (P/d).divisors, |g (P/k)| := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        have hm : |(μ ((P/d)/k):ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := (P/d)/k))
        simpa using mul_le_mul_of_nonneg_right hm (abs_nonneg (g (P/k)))
      _ ≤ ∑ k ∈ P.divisors, |g (P/k)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = _ := Nat.sum_div_divisors P (fun r => |g r|)
  simpa only [upperMobiusWeight, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)] using
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d)

theorem upperMobiusWeight_support (P d R : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (g : ℕ → ℝ) (hg : ∀ r, R < r → g r = 0) (hdR : R < d) :
    upperMobiusWeight P g d = 0 := by
  unfold upperMobiusWeight
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a:ℝ)*g (P/b))]
  have hs : (∑ k ∈ (P/d).divisors, (μ ((P/d)/k):ℝ)*g (P/k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkP : k ∣ P := (Nat.dvd_of_mem_divisors hk).trans (Nat.div_dvd_of_dvd hd)
    have hdk : d ∣ P/k := by
      rw [Nat.dvd_div_iff_mul_dvd hkP, Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.dvd_of_mem_divisors hk)
    have hle : d ≤ P/k := Nat.le_of_dvd
      (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hkP) (Nat.pos_of_ne_zero hP)) hdk
    rw [hg _ (hdR.trans_le hle), mul_zero]
  rw [hs, mul_zero]

end MissingLinnik

end

/- MissingLinnik.SelbergWeights -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def sieveH (P R : ℕ) : ℝ :=
  ∑ r ∈ P.divisors, if r ≤ R then (1:ℝ)/r.totient else 0

noncomputable def sieveTarget (P R r : ℕ) : ℝ :=
  if r ≤ R then (μ r:ℝ)/((r.totient:ℝ)*sieveH P R) else 0

noncomputable def sieveWeight (P R : ℕ) : ℕ → ℝ :=
  upperMobiusWeight P (sieveTarget P R)

theorem sieveH_pos (P R : ℕ) (hP : P ≠ 0) (hR : 1 ≤ R) : 0 < sieveH P R := by
  have hh : (1:ℝ) ≤ sieveH P R := by
    have h1 : 1 ∈ P.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hP⟩
    have hs := Finset.single_le_sum (s := P.divisors)
      (f := fun r => if r ≤ R then (1:ℝ)/r.totient else 0)
      (fun r _ => by split_ifs <;> positivity) h1
    simpa only [sieveH, if_pos hR, Nat.totient_one, Nat.cast_one, div_one] using hs
  linarith

theorem sieveTarget_abs_sum (P R : ℕ) (hP : Squarefree P) (hR : 1 ≤ R) :
    (∑ r ∈ P.divisors, |sieveTarget P R r|) = 1 := by
  have hH := sieveH_pos P R hP.ne_zero hR
  calc
    _ = (∑ r ∈ P.divisors, if r ≤ R then (1:ℝ)/r.totient else 0)/sieveH P R := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hsf : Squarefree r := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
      have hm : |(μ r:ℝ)| = 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsf
      have hφ : (0:ℝ) ≤ r.totient := Nat.cast_nonneg _
      simp only [sieveTarget]
      split_ifs <;> simp [abs_div,abs_mul,hm,abs_of_nonneg hφ,abs_of_pos hH,div_mul_eq_div_div,div_eq_mul_inv,mul_comm]
    _ = 1 := div_self hH.ne'

theorem sieveTarget_moebius_sum (P R : ℕ) (hP : Squarefree P) (hR : 1 ≤ R) :
    (∑ r ∈ P.divisors, (μ r:ℝ)*sieveTarget P R r) = 1 := by
  have hH := sieveH_pos P R hP.ne_zero hR
  calc
    _ = (∑ r ∈ P.divisors, if r ≤ R then (1:ℝ)/r.totient else 0)/sieveH P R := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hsf : Squarefree r := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
      have hm : (μ r:ℝ)^2 = 1 := by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      simp only [sieveTarget]
      split_ifs
      · rw [← mul_div_assoc, ← pow_two, hm, div_mul_eq_div_div]
        simp only [div_eq_mul_inv]
      · simp
    _ = 1 := div_self hH.ne'

theorem sieveTarget_quad_sum (P R : ℕ) (hP : Squarefree P) (hR : 1 ≤ R) :
    (∑ r ∈ P.divisors, (r.totient:ℝ)*(sieveTarget P R r)^2) = 1/sieveH P R := by
  have hH := sieveH_pos P R hP.ne_zero hR
  calc
    _ = (∑ r ∈ P.divisors, if r ≤ R then (1:ℝ)/r.totient else 0)/(sieveH P R)^2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hsf : Squarefree r := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
      have hm : (μ r:ℝ)^2 = 1 := by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      have hφ : (r.totient:ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hr)).ne'
      simp only [sieveTarget]
      split_ifs
      · rw [div_pow,hm,mul_pow]
        field_simp
      · simp
    _ = 1/sieveH P R := by change sieveH P R / (sieveH P R)^2 = _; field_simp

theorem sieveWeight_one (P R : ℕ) (hP : Squarefree P) (hR : 1 ≤ R) :
    sieveWeight P R 1 = 1 := by
  rw [sieveWeight, upperMobiusWeight_one P hP.ne_zero, sieveTarget_moebius_sum P R hP hR]

theorem sieveWeight_abs_le (P R d : ℕ) (hP : Squarefree P) (hR : 1 ≤ R)
    (hd : d ∣ P) : |sieveWeight P R d| ≤ d := by
  have hh := upperMobiusWeight_abs_le P d hP.ne_zero hd (sieveTarget P R)
  rwa [sieveTarget_abs_sum P R hP hR,mul_one] at hh

theorem sieveWeight_support (P R d : ℕ) (hP : P ≠ 0) (hd : d ∣ P) (hRd : R < d) :
    sieveWeight P R d = 0 := by
  apply upperMobiusWeight_support P d R hP hd
  · intro r hr; simp [sieveTarget,not_le.mpr hr]
  · exact hRd

theorem sieveWeight_quad_sum (P R : ℕ) (hP : Squarefree P) (hR : 1 ≤ R) :
    (∑ d ∈ P.divisors, ∑ e ∈ P.divisors, sieveWeight P R d*sieveWeight P R e/(d.lcm e)) =
      1/sieveH P R := by
  rw [selberg_diagonalization P hP.ne_zero]
  have he : (∑ r ∈ P.divisors, (r.totient:ℝ)*
      (∑ d ∈ P.divisors, if r ∣ d then sieveWeight P R d/d else 0)^2) =
      ∑ r ∈ P.divisors, (r.totient:ℝ)*(sieveTarget P R r)^2 := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [sieveWeight,upperMobiusWeight_transform P r hP.ne_zero (Nat.dvd_of_mem_divisors hr)]
  rw [he,sieveTarget_quad_sum P R hP hR]

theorem sieveWeight_abs_sum_le (P R : ℕ) (hP : Squarefree P) (hR : 1 ≤ R) :
    (∑ d ∈ P.divisors, |sieveWeight P R d|) ≤ (R:ℝ)^2 := by
  let D := P.divisors.filter (fun d => d ≤ R)
  have he : (∑ d ∈ P.divisors, |sieveWeight P R d|) = ∑ d ∈ D, |sieveWeight P R d| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hn
    have hgt : R < d := by
      simp only [D,Finset.mem_filter,hd,true_and,not_le] at hn
      exact hn
    rw [sieveWeight_support P R d hP.ne_zero (Nat.dvd_of_mem_divisors hd) hgt,abs_zero]
  have hsub : D ⊆ Finset.Icc 1 R := by
    intro d hd
    obtain ⟨hd,hle⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hle⟩
  have hc : D.card ≤ R := by
    have hh := Finset.card_le_card hsub
    simpa using hh
  have hs : (∑ d ∈ D, |sieveWeight P R d|) ≤ (D.card:ℝ)*R := by
    calc
      _ ≤ ∑ _d ∈ D, (R:ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hd,hle⟩ := Finset.mem_filter.mp hd
        exact (sieveWeight_abs_le P R d hP hR (Nat.dvd_of_mem_divisors hd)).trans
          (by exact_mod_cast hle)
      _ = _ := by simp
  rw [he]
  have hcR : (D.card:ℝ) ≤ R := by exact_mod_cast hc
  nlinarith [mul_le_mul_of_nonneg_right hcR (Nat.cast_nonneg R : (0:ℝ) ≤ R)]

theorem selberg_progression_upper (N q b P R : ℕ) (hq : 0 < q)
    (hP : Squarefree P) (hcop : q.Coprime P) (hR : 1 ≤ R) :
    ((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => n.Coprime P)).card:ℝ) ≤
      (N:ℝ)/(q*sieveH P R) + (R:ℝ)^4 := by
  have hh := selberg_progression_square_bound N q b P hq
    (Nat.pos_of_ne_zero hP.ne_zero) hcop P.divisors
    (fun d hd => Nat.dvd_of_mem_divisors hd)
    (Nat.mem_divisors.mpr ⟨one_dvd _,hP.ne_zero⟩) (sieveWeight P R)
    (sieveWeight_one P R hP hR)
  rw [sieveWeight_quad_sum P R hP hR] at hh
  have hs := sieveWeight_abs_sum_le P R hP hR
  have hs0 : 0 ≤ ∑ d ∈ P.divisors, |sieveWeight P R d| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have he : (N:ℝ)/q*(1/sieveH P R) = (N:ℝ)/(q*sieveH P R) := by ring
  rw [he] at hh
  nlinarith [sq_nonneg ((R:ℝ)^2 - ∑ d ∈ P.divisors, |sieveWeight P R d|)]

end MissingLinnik

end

/- MissingLinnik.SieveEulerProduct -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

noncomputable def weightedTotientReciprocal (α : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ)^α / n.totient, by simp⟩

theorem weightedTotientReciprocal_multiplicative (α : ℝ) :
    (weightedTotientReciprocal α).IsMultiplicative := by
  constructor
  · simp [weightedTotientReciprocal]
  · intro m n hmn
    change ((m*n:ℕ):ℝ)^α / (m*n).totient =
      ((m:ℝ)^α/m.totient)*((n:ℝ)^α/n.totient)
    rw [Nat.totient_mul hmn, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

theorem weighted_totient_divisor_product (P : ℕ) (hP : Squarefree P) (α : ℝ) :
    (∑ r ∈ P.divisors, (r:ℝ)^α/r.totient) =
      ∏ p ∈ P.primeFactors, (1+(p:ℝ)^α/((p:ℝ)-1)) := by
  have hh := (weightedTotientReciprocal_multiplicative α).prodPrimeFactors_one_add_of_squarefree hP
  change (∏ p ∈ P.primeFactors, (1+(p:ℝ)^α/p.totient)) =
    (∑ r ∈ P.divisors, (r:ℝ)^α/r.totient) at hh
  rw [← hh]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one]

noncomputable def fullSieveH (P : ℕ) : ℝ := ∑ r ∈ P.divisors, (1:ℝ)/r.totient

theorem fullSieveH_product (P : ℕ) (hP : Squarefree P) :
    fullSieveH P = ∏ p ∈ P.primeFactors, (1-1/(p:ℝ))⁻¹ := by
  have hh := weighted_totient_divisor_product P hP 0
  simp only [Real.rpow_zero] at hh
  rw [fullSieveH,hh]
  apply Finset.prod_congr rfl
  intro p hp
  have hpR : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem fullSieveH_pos (P : ℕ) (hP : P ≠ 0) : 0 < fullSieveH P := by
  apply Finset.sum_pos'
  · intro r hr; positivity
  · exact ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hP⟩,by norm_num⟩

theorem sieveH_tail_rankin (P R : ℕ) (hR : 1 ≤ R) (α : ℝ) (hα : 0 ≤ α) :
    fullSieveH P - sieveH P R ≤
      (R:ℝ)^(-α) * ∑ r ∈ P.divisors, (r:ℝ)^α/r.totient := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast (show 0<R by omega)
  have hpow : 0 < (R:ℝ)^α := Real.rpow_pos_of_pos hR0 _
  rw [fullSieveH,sieveH,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  by_cases hle : r ≤ R
  · rw [if_pos hle,sub_self]
    positivity
  · rw [if_neg hle,sub_zero,Real.rpow_neg hR0.le]
    have hm : (R:ℝ)^α ≤ (r:ℝ)^α := Real.rpow_le_rpow hR0.le (by exact_mod_cast (Nat.le_of_lt (not_le.mp hle))) hα
    have hh : (1:ℝ) ≤ ((R:ℝ)^α)⁻¹*(r:ℝ)^α := by
      rw [← div_eq_inv_mul,le_div_iff₀ hpow]
      simpa using hm
    have hn : (0:ℝ) ≤ (r.totient:ℝ)⁻¹ := by positivity
    have ht := mul_le_mul_of_nonneg_right hh hn
    convert ht using 1 <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.PrimeLogMass -/
section

namespace MissingLinnik

theorem prime_log_mass_pow_two (k : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hupper : ∀ p ∈ P, p ≤ 2^k) :
    (∑ p ∈ P, Real.log p/p) ≤ 2*Real.log 4*(k:ℝ) := by
  classical
  induction k generalizing P with
  | zero =>
    have hP : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hpP
      have hh := hupper p hpP
      have h2 := (hp p hpP).two_le
      norm_num at hh
      omega
    simp [hP]
  | succ k ih =>
    let A := P.filter (fun p => p ≤ 2^k)
    let B := P.filter (fun p => ¬ p ≤ 2^k)
    have hA := ih A (fun p h => hp p (Finset.mem_filter.mp h).1)
      (fun p h => (Finset.mem_filter.mp h).2)
    have hB := prime_mass_tail_le B (2^(k+1)) ((2:ℝ)^k) (by positivity)
      (fun p h => hp p (Finset.mem_filter.mp h).1)
      (fun p h => by exact_mod_cast (Nat.le_of_lt (not_le.mp (Finset.mem_filter.mp h).2)))
      (fun p h => hupper p (Finset.mem_filter.mp h).1)
    have hpow : (2:ℝ)^k ≠ 0 := by positivity
    have hB' : (∑ p ∈ B, Real.log p/p) ≤ 2*Real.log 4 := by
      convert hB using 1
      push_cast
      rw [pow_succ]
      field_simp
    have hs : (∑ p ∈ A, Real.log p/p)+(∑ p ∈ B, Real.log p/p) =
        ∑ p ∈ P, Real.log p/p := by
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    push_cast
    linarith

theorem prime_log_mass_le_eight_log (P : Finset ℕ) (X : ℕ) (hX : 2 ≤ X)
    (hp : ∀ p ∈ P, p.Prime) (hupper : ∀ p ∈ P, p ≤ X) :
    (∑ p ∈ P, Real.log p/p) ≤ 8*Real.log X := by
  have hX0 : X ≠ 0 := by omega
  have hbound : X < 2^(Nat.log 2 X+1) := Nat.lt_pow_of_log_lt (by norm_num) (by omega)
  have hh := prime_log_mass_pow_two (Nat.log 2 X+1) P hp
    (fun p h => (hupper p h).trans hbound.le)
  have hpow : (2:ℝ)^(Nat.log 2 X) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hX0
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^(Nat.log 2 X)) hpow
  rw [Real.log_pow] at hl
  have hl2 : Real.log (2:ℝ) ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hl4 : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [hl4] at hh
  push_cast at hh
  nlinarith only [hh,hl,hl2]

end MissingLinnik

end

/- MissingLinnik.RankinSieve -/
section

namespace MissingLinnik

open Finset

theorem weighted_totient_product_ratio (P : ℕ) (hP : Squarefree P) (α : ℝ) :
    (∑ r ∈ P.divisors, (r:ℝ)^α/r.totient) =
      fullSieveH P * ∏ p ∈ P.primeFactors, (1+((p:ℝ)^α-1)/p) := by
  rw [weighted_totient_divisor_product P hP α,fullSieveH_product P hP,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpR : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem weighted_totient_sum_le_exp (P : ℕ) (hP : Squarefree P) (α : ℝ) (hα : 0 ≤ α) :
    (∑ r ∈ P.divisors, (r:ℝ)^α/r.totient) ≤
      fullSieveH P * Real.exp (∑ p ∈ P.primeFactors, ((p:ℝ)^α-1)/p) := by
  rw [weighted_totient_product_ratio P hP α,Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (fullSieveH_pos P hP.ne_zero).le
  apply Finset.prod_le_prod
  · intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hm := Real.one_le_rpow hp1 hα
    have : 0 ≤ ((p:ℝ)^α-1)/p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    linarith
  · intro p hp
    simpa [add_comm] using Real.add_one_le_exp (((p:ℝ)^α-1)/p)

theorem prime_rpow_sub_one_le (p z : ℕ) (hp : 2 ≤ p) (hpz : p ≤ z) :
    (p:ℝ)^((Real.log z)⁻¹)-1 ≤ 2*Real.log p/Real.log z := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
  have hz1 : (1:ℝ) < z := by exact_mod_cast (show 1<z by omega)
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos hz1
  have hlp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))
  have hle : Real.log (p:ℝ) ≤ Real.log z := Real.log_le_log hp0 (by exact_mod_cast hpz)
  have hu0 : 0 ≤ Real.log (p:ℝ)/Real.log z := div_nonneg hlp hlz.le
  have hu1 : Real.log (p:ℝ)/Real.log z ≤ 1 := (div_le_one hlz).mpr hle
  have hh := Real.abs_exp_sub_one_le (x := Real.log (p:ℝ)/Real.log z)
    (by rwa [abs_of_nonneg hu0])
  have he := (le_abs_self (Real.exp (Real.log (p:ℝ)/Real.log z)-1)).trans hh
  rw [abs_of_nonneg hu0] at he
  rw [Real.rpow_def_of_pos hp0]
  simpa [div_eq_mul_inv,mul_assoc] using he

theorem rankin_euler_product_bound (P z : ℕ) (hP : Squarefree P) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, p ≤ z) :
    (∑ r ∈ P.divisors, (r:ℝ)^((Real.log z)⁻¹)/r.totient) ≤
      fullSieveH P * Real.exp 16 := by
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have hh := weighted_totient_sum_le_exp P hP ((Real.log z)⁻¹) (by positivity)
  have hs : (∑ p ∈ P.primeFactors, ((p:ℝ)^((Real.log z)⁻¹)-1)/p) ≤ 16 := by
    calc
      _ ≤ ∑ p ∈ P.primeFactors, (2/Real.log z)*(Real.log p/p) := by
        apply Finset.sum_le_sum
        intro p hp
        have ht := div_le_div_of_nonneg_right
          (prime_rpow_sub_one_le p z (Nat.prime_of_mem_primeFactors hp).two_le (hpz p hp))
          (Nat.cast_nonneg p : (0:ℝ) ≤ p)
        convert ht using 1 <;> (first | rfl | ring)
      _ = (2/Real.log z)*(∑ p ∈ P.primeFactors, Real.log p/p) := by rw [Finset.mul_sum]
      _ ≤ (2/Real.log z)*(8*Real.log z) :=
        mul_le_mul_of_nonneg_left
          (prime_log_mass_le_eight_log P.primeFactors z hz
            (fun p hp => Nat.prime_of_mem_primeFactors hp) hpz) (by positivity)
      _ = 16 := by field_simp; norm_num
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (fullSieveH_pos P hP.ne_zero).le)

theorem inverse_truncation_bound (H H₀ δ : ℝ) (hH : 0 < H) (hH₀ : 0 < H₀)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/2) (htail : H₀-H ≤ H₀*δ) :
    1/H ≤ (1+2*δ)/H₀ := by
  apply (div_le_div_iff₀ hH hH₀).mpr
  have ht := mul_le_mul_of_nonneg_left (show H₀*(1-δ) ≤ H by nlinarith)
    (show 0 ≤ 1+2*δ by linarith)
  have he := mul_nonneg hδ0 (show 0 ≤ 1-2*δ by linarith)
  have he' := mul_nonneg hH₀.le he
  nlinarith only [ht,he']

theorem exp_sixteen_sub_le_half (h : ℕ) (hh : 17 ≤ h) :
    Real.exp (16-(h:ℝ)) ≤ 1/2 := by
  have hhR : (17:ℝ) ≤ h := by exact_mod_cast hh
  have hm : Real.exp (16-(h:ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he := Real.add_one_le_exp (1:ℝ)
  have he0 := Real.exp_pos (1:ℝ)
  have hi : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ Real.exp 1 by linarith)
  exact hm.trans hi

end MissingLinnik

end

/- MissingLinnik.SieveKernel -/
section

namespace MissingLinnik

open Finset

theorem inverse_prime_factor_le_exp (p : ℕ) (hp : 2 ≤ p) :
    (1-1/(p:ℝ))⁻¹ ≤ Real.exp (2/(p:ℝ)) := by
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hi : 1/((p:ℝ)-1) ≤ 2/p := by
    apply (div_le_div_iff₀ hp1 hp0).mpr
    nlinarith
  have he : (1-1/(p:ℝ))⁻¹ = 1+1/((p:ℝ)-1) := by field_simp; ring
  rw [he]
  calc
    _ ≤ 1+2/(p:ℝ) := by linarith only [hi]
    _ ≤ _ := by linarith [Real.add_one_le_exp (2/(p:ℝ))]

theorem prime_interval_product_bound (P : Finset ℕ) (p z : ℕ) (hp : 2 ≤ p)
    (hz : p ≤ z) (hprime : ∀ l ∈ P, l.Prime)
    (hlower : ∀ l ∈ P, p ≤ l) (hupper : ∀ l ∈ P, l ≤ z) :
    (∏ l ∈ P, (1-1/(l:ℝ))⁻¹) ≤ Real.exp (16*Real.log z/Real.log p) := by
  have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have hmass := prime_log_mass_le_eight_log P z (hp.trans hz) hprime hupper
  have hs : (∑ l ∈ P, 2/(l:ℝ)) ≤ (2/Real.log p)*(∑ l ∈ P, Real.log l/l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hl0 : (0:ℝ) < l := by exact_mod_cast (hprime l hl).pos
    have hlog : Real.log (p:ℝ) ≤ Real.log l :=
      Real.log_le_log (by exact_mod_cast (show 0<p by omega)) (by exact_mod_cast hlower l hl)
    have hh : (2:ℝ) ≤ (2/Real.log p)*Real.log l := by
      apply (mul_le_mul_iff_right₀ hlp).mp
      field_simp
      linarith
    have ht := div_le_div_of_nonneg_right hh hl0.le
    convert ht using 1 <;> (first | rfl | ring)
  have hb : (∑ l ∈ P, 2/(l:ℝ)) ≤ 16*Real.log z/Real.log p := by
    have ht := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2/Real.log (p:ℝ) by positivity)
    calc
      _ ≤ (2/Real.log p)*(∑ l ∈ P, Real.log l/l) := hs
      _ ≤ (2/Real.log p)*(8*Real.log z) := ht
      _ = _ := by ring
  calc
    _ ≤ ∏ l ∈ P, Real.exp (2/(l:ℝ)) := by
      apply Finset.prod_le_prod
      · intro l hl
        have hh : (1:ℝ) < l := by exact_mod_cast (hprime l hl).one_lt
        have hi : 1/(l:ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        exact inv_nonneg.mpr (by linarith)
      · intro l hl; exact inverse_prime_factor_le_exp l (hprime l hl).two_le
    _ = Real.exp (∑ l ∈ P, 2/(l:ℝ)) := by rw [Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr hb

theorem exp_decay_kernel (a u : ℝ) (ha : 1 ≤ a) (hu : 1 ≤ u) :
    u*Real.exp (-a*u) ≤ Real.exp (-a) := by
  have he : u ≤ Real.exp (a*(u-1)) := by
    have ht := Real.add_one_le_exp (a*(u-1))
    have hm := mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ u-1 by linarith)
    nlinarith
  have ht := mul_le_mul_of_nonneg_right he (Real.exp_pos (-a*u)).le
  rw [← Real.exp_add] at ht
  convert ht using 1 <;> congr 1 <;> (first | rfl | ring)

theorem prime_rankin_kernel_sum (P : Finset ℕ) (z : ℕ) (hz : 2 ≤ z)
    (hprime : ∀ p ∈ P, p.Prime) (hupper : ∀ p ∈ P, p ≤ z)
    (a : ℝ) (ha : 1 ≤ a) :
    (∑ p ∈ P, (1/(p:ℝ))*Real.exp (-a*(Real.log z/Real.log p))) ≤
      8*Real.exp (-a) := by
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have hs : (∑ p ∈ P, (1/(p:ℝ))*Real.exp (-a*(Real.log z/Real.log p))) ≤
      (Real.exp (-a)/Real.log z)*(∑ p ∈ P, Real.log p/p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast (hprime p hp).pos
    have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (hprime p hp).one_lt)
    have hlog : Real.log (p:ℝ) ≤ Real.log z := Real.log_le_log hp0 (by exact_mod_cast hupper p hp)
    have hu : 1 ≤ Real.log (z:ℝ)/Real.log p := (le_div_iff₀ hlp).mpr (by simpa)
    have ht := exp_decay_kernel a (Real.log z/Real.log p) ha hu
    apply (mul_le_mul_iff_right₀ (show 0 < (p:ℝ)*Real.log z by positivity)).mp
    have ht' := mul_le_mul_of_nonneg_right ht hlp.le
    field_simp at ht' ⊢
    nlinarith only [ht']
  have hm := mul_le_mul_of_nonneg_left (prime_log_mass_le_eight_log P z hz hprime hupper)
    (show 0 ≤ Real.exp (-a)/Real.log z by positivity)
  calc
    _ ≤ _ := hs
    _ ≤ (Real.exp (-a)/Real.log z)*(8*Real.log z) := hm
    _ = _ := by field_simp

end MissingLinnik

end

/- MissingLinnik.BuchstabPartition -/
section

namespace MissingLinnik

open Finset

theorem first_divisor_indicator (P : Finset ℕ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n ∧ ∀ l ∈ P, l < p → ¬ l ∣ n then (1:ℕ) else 0) =
      if ∀ p ∈ P, ¬ p ∣ n then 0 else 1 := by
  classical
  by_cases hn : ∀ p ∈ P, ¬ p ∣ n
  · simp only [if_pos hn]
    apply Finset.sum_eq_zero
    intro p hp
    simp [(hn p hp)]
  · rw [if_neg hn]
    have hne : (P.filter (fun p => p ∣ n)).Nonempty := by
      push_neg at hn
      obtain ⟨p,hp,hpn⟩ := hn
      exact ⟨p,Finset.mem_filter.mpr ⟨hp,hpn⟩⟩
    let p := (P.filter (fun p => p ∣ n)).min' hne
    have hpm := Finset.min'_mem (P.filter (fun p => p ∣ n)) hne
    have hpP : p ∈ P := (Finset.mem_filter.mp hpm).1
    have hpn : p ∣ n := (Finset.mem_filter.mp hpm).2
    have hmin (l : ℕ) (hl : l ∈ P) (hln : l ∣ n) : p ≤ l :=
      Finset.min'_le _ l (Finset.mem_filter.mpr ⟨hl,hln⟩)
    rw [Finset.sum_eq_single p]
    · rw [if_pos ⟨hpn,fun l hl hlp hln => (not_lt_of_ge (hmin l hl hln)) hlp⟩]
    · intro l hl hlp
      apply if_neg
      rintro ⟨hln,hfirst⟩
      have hpl : p < l := lt_of_le_of_ne (hmin l hl hln) (Ne.symm hlp)
      exact hfirst p hpP hpl hpn
    · exact fun hp => (hp hpP).elim

theorem buchstab_partition (A P : Finset ℕ) :
    (A.filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card +
      ∑ p ∈ P, (A.filter (fun n => p ∣ n ∧ ∀ l ∈ P, l < p → ¬ l ∣ n)).card =
      A.card := by
  classical
  have hc (Q : ℕ → Prop) [DecidablePred Q] :
      (A.filter Q).card = ∑ n ∈ A, if Q n then (1:ℕ) else 0 := by simp
  rw [hc]
  simp_rw [hc]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  simp_rw [first_divisor_indicator]
  calc
    _ = ∑ n ∈ A, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> norm_num
    _ = _ := by simp

theorem coprime_prime_product_iff (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) (n : ℕ) :
    n.Coprime (∏ p ∈ P, p) ↔ ∀ p ∈ P, ¬ p ∣ n := by
  rw [Nat.coprime_prod_right_iff]
  apply forall₂_congr
  intro p hp
  rw [Nat.coprime_comm]
  exact (hprime p hp).coprime_iff_not_dvd

noncomputable def sieveDensity (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))

theorem sieveDensity_pos (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    0 < sieveDensity P := by
  apply Finset.prod_pos
  intro p hpm
  have hp1 : (1:ℝ) < p := by exact_mod_cast (hp p hpm).one_lt
  have hi : 1/(p:ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
  linarith

theorem buchstab_density (P : Finset ℕ) :
    sieveDensity P + ∑ p ∈ P, sieveDensity (P.filter (fun l => l < p))/(p:ℝ) = 1 := by
  have h := Finset.prod_one_add_ordered P (fun p : ℕ => -(1/(p:ℝ)))
  have he : (∑ p ∈ P, -(1/(p:ℝ)) * ∏ l ∈ P with l < p, (1 + -(1/(l:ℝ)) )) =
      -(∑ p ∈ P, sieveDensity (P.filter (fun l => l < p))/(p:ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [sieveDensity,sub_eq_add_neg]
    ring
  rw [he] at h
  change sieveDensity P = _ at h
  linarith

end MissingLinnik

end

/- MissingLinnik.FiniteSieveUpper -/
section

namespace MissingLinnik

open Finset

theorem sieveH_tail_general (P R z : ℕ) (hP : Squarefree P) (hR : 1 ≤ R)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ P.primeFactors, p ≤ z) :
    fullSieveH P-sieveH P R ≤ fullSieveH P*Real.exp (16-Real.log R/Real.log z) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast (show 0<R by omega)
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have hh := sieveH_tail_rankin P R hR ((Real.log z)⁻¹) (by positivity)
  have ht := mul_le_mul_of_nonneg_left (rankin_euler_product_bound P z hP hz hpz)
    (Real.rpow_nonneg (Nat.cast_nonneg R) (-((Real.log z)⁻¹)))
  have he : (R:ℝ)^(-((Real.log z)⁻¹)) = Real.exp (-Real.log R/Real.log z) := by
    rw [Real.rpow_def_of_pos hR0]
    congr 1
    ring
  rw [he] at hh ht
  have he' : Real.exp (-Real.log (R:ℝ)/Real.log z)*(fullSieveH P*Real.exp 16) =
      fullSieveH P*Real.exp (16-Real.log R/Real.log z) := by
    rw [← mul_assoc,mul_comm (Real.exp (-Real.log (R:ℝ)/Real.log z)),mul_assoc,← Real.exp_add]
    congr 2
    ring
  exact hh.trans (he' ▸ ht)

theorem sieveH_inverse_general (P R z : ℕ) (hP : Squarefree P) (hR : 1 ≤ R)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ P.primeFactors, p ≤ z)
    (hlevel : 17 ≤ Real.log (R:ℝ)/Real.log z) :
    1/sieveH P R ≤ (1+2*Real.exp (16-Real.log R/Real.log z))/fullSieveH P := by
  have hδ : Real.exp (16-Real.log (R:ℝ)/Real.log z) ≤ 1/2 := by
    apply (Real.exp_le_exp.mpr (show 16-Real.log (R:ℝ)/Real.log z ≤ 16-(17:ℕ) by norm_num; linarith)).trans
    exact exp_sixteen_sub_le_half 17 le_rfl
  exact inverse_truncation_bound _ _ _ (sieveH_pos P R hP.ne_zero hR)
    (fullSieveH_pos P hP.ne_zero) (Real.exp_pos _).le hδ
    (sieveH_tail_general P R z hP hR hz hpz)

theorem squarefree_prime_product (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hpm l hlm hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hpm) (hp l hlm)).mpr hne)
  · exact fun p hpm => (hp p hpm).squarefree

theorem inverse_fullSieveH_eq_density (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (fullSieveH (∏ p ∈ P, p))⁻¹ = sieveDensity P := by
  rw [fullSieveH_product _ (squarefree_prime_product P hp),Nat.primeFactors_prod hp]
  simp only [sieveDensity,← Finset.prod_inv_distrib,inv_inv]

theorem finite_sieve_upper (N q b R z : ℕ) (P : Finset ℕ) (hq : 0 < q)
    (hR : 1 ≤ R) (hz : 2 ≤ z) (hp : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, q.Coprime p) (hpz : ∀ p ∈ P, p ≤ z)
    (hlevel : 17 ≤ Real.log (R:ℝ)/Real.log z) :
    ((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => ∀ p ∈ P, ¬ p ∣ n)).card:ℝ) ≤
      ((N:ℝ)/q)*sieveDensity P*(1+2*Real.exp (16-Real.log R/Real.log z))+(R:ℝ)^4 := by
  let Q := ∏ p ∈ P, p
  have hQ := squarefree_prime_product P hp
  have hc : q.Coprime Q := Nat.coprime_prod_right_iff.mpr hcop
  have hh := selberg_progression_upper N q b Q R hq hQ hc hR
  have hi := sieveH_inverse_general Q R z hQ hR hz
    (by simpa only [Q,Nat.primeFactors_prod hp] using hpz) hlevel
  have he : (1+2*Real.exp (16-Real.log (R:ℝ)/Real.log z))/fullSieveH Q =
      sieveDensity P*(1+2*Real.exp (16-Real.log R/Real.log z)) := by
    rw [div_eq_mul_inv,inverse_fullSieveH_eq_density P hp,mul_comm]
  rw [he] at hi
  have ht := mul_le_mul_of_nonneg_left hi (show 0 ≤ (N:ℝ)/q by positivity)
  have he' : (N:ℝ)/(q*sieveH Q R) = ((N:ℝ)/q)*(1/sieveH Q R) := by ring
  rw [he'] at hh
  have hc' : (fun n => n.Coprime Q) = (fun n => ∀ p ∈ P, ¬p ∣ n) := by
    funext n
    exact propext (coprime_prime_product_iff P hp n)
  simp only [hc'] at hh
  nlinarith only [hh,ht]

end MissingLinnik

end

/- MissingLinnik.SieveLowerError -/
section

namespace MissingLinnik

open Finset

theorem sieveDensity_prefix (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (p : ℕ) :
    sieveDensity (P.filter (fun l => l < p)) =
      sieveDensity P * ∏ l ∈ P with ¬l < p, (1-1/(l:ℝ))⁻¹ := by
  have he := Finset.prod_filter_mul_prod_filter_not P (fun l => l < p) (fun l : ℕ => (1:ℝ)-1/l)
  have hn : (∏ l ∈ P with ¬l < p, (1-1/(l:ℝ))) ≠ 0 := by
    exact (sieveDensity_pos _ (fun l hl => hp l (Finset.mem_filter.mp hl).1)).ne'
  change _ = (∏ l ∈ P, (1-1/(l:ℝ))) * _
  rw [← he,Finset.prod_inv_distrib,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  rfl

theorem sieveDensity_prefix_le (P : Finset ℕ) (z p : ℕ) (hp : ∀ l ∈ P, l.Prime)
    (hpz : ∀ l ∈ P, l ≤ z) (hpp : 2 ≤ p) (hple : p ≤ z) :
    sieveDensity (P.filter (fun l => l < p)) ≤
      sieveDensity P*Real.exp (16*Real.log z/Real.log p) := by
  rw [sieveDensity_prefix P hp p]
  apply mul_le_mul_of_nonneg_left _ (sieveDensity_pos P hp).le
  exact prime_interval_product_bound _ p z hpp hple
    (fun l hl => hp l (Finset.mem_filter.mp hl).1)
    (fun l hl => Nat.le_of_not_gt (Finset.mem_filter.mp hl).2)
    (fun l hl => hpz l (Finset.mem_filter.mp hl).1)

theorem sieve_lower_error_sum (P : Finset ℕ) (z : ℕ) (hz : 2 ≤ z)
    (hp : ∀ p ∈ P, p.Prime) (hpz : ∀ p ∈ P, p ≤ z)
    (h : ℝ) (hh : 17 ≤ h) :
    (∑ p ∈ P, (sieveDensity (P.filter (fun l => l < p))/(p:ℝ))*
      Real.exp (16-h*(Real.log z/Real.log p))) ≤
      8*sieveDensity P*Real.exp (32-h) := by
  have hs : (∑ p ∈ P, (sieveDensity (P.filter (fun l => l < p))/(p:ℝ))*
      Real.exp (16-h*(Real.log z/Real.log p))) ≤
      sieveDensity P*Real.exp 16 *
        (∑ p ∈ P, (1/(p:ℝ))*Real.exp (-(h-16)*(Real.log z/Real.log p))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hpm
    have hb := sieveDensity_prefix_le P z p hp hpz (hp p hpm).two_le (hpz p hpm)
    have ht := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hb (Nat.cast_nonneg p : (0:ℝ) ≤ p))
      (Real.exp_pos (16-h*(Real.log z/Real.log p))).le
    convert ht using 1
    have he : Real.exp (16*Real.log (z:ℝ)/Real.log p)*
        Real.exp (16-h*(Real.log z/Real.log p)) =
        Real.exp 16*Real.exp (-(h-16)*(Real.log z/Real.log p)) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    calc
      _ = (sieveDensity P/(p:ℝ)) * (Real.exp 16*Real.exp (-(h-16)*(Real.log z/Real.log p))) := by ring
      _ = _ := by rw [← he]; ring
  have hk := prime_rankin_kernel_sum P z hz hp hpz (h-16) (by linarith)
  have ht := mul_le_mul_of_nonneg_left hk (show 0 ≤ sieveDensity P*Real.exp 16 by positivity [sieveDensity_pos P hp])
  have he : sieveDensity P*Real.exp 16*(8*Real.exp (-(h-16))) =
      8*sieveDensity P*Real.exp (32-h) := by
    calc
      _ = 8*sieveDensity P*(Real.exp 16*Real.exp (-(h-16))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2 <;> (first | rfl | ring)
  exact hs.trans (he ▸ ht)

end MissingLinnik

end

/- MissingLinnik.FiniteSieveLower -/
section

namespace MissingLinnik

open Finset

theorem first_divisor_progression_upper (N q b R z p : ℕ) (P : Finset ℕ)
    (hq : 0 < q) (hR : 1 ≤ R) (hz : 2 ≤ z) (hp : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, q.Coprime p) (hpz : ∀ p ∈ P, p ≤ z) (hpm : p ∈ P)
    (hlevel : 17 ≤ Real.log (R:ℝ)/Real.log p) :
    ((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => p ∣ n ∧ ∀ l ∈ P, l < p → ¬l ∣ n)).card:ℝ) ≤
      ((N:ℝ)/(q*p))*sieveDensity (P.filter (fun l => l < p))*
        (1+2*Real.exp (16-Real.log R/Real.log p))+(R:ℝ)^4 := by
  let S := P.filter (fun l => l < p)
  have hqpc : ∀ l ∈ S, (q*p).Coprime l := by
    intro l hl
    obtain ⟨hlP,hlp⟩ := Finset.mem_filter.mp hl
    exact (hcop l hlP).mul_left ((Nat.coprime_primes (hp p hpm) (hp l hlP)).mpr (by omega))
  have he : (((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => p ∣ n ∧ ∀ l ∈ P, l < p → ¬l ∣ n)) =
      ((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter (fun n => p ∣ n)).filter
        (fun n => ∀ l ∈ S, ¬ l ∣ n)) := by
    ext n
    simp only [Finset.mem_filter,S]
    aesop
  rw [he,progression_multiples_filter N q b p (hcop p hpm)]
  simpa only [Nat.cast_mul] using finite_sieve_upper N (q*p)
    (Nat.chineseRemainder (hcop p hpm) b 0) R p S (Nat.mul_pos hq (hp p hpm).pos)
    hR (hp p hpm).two_le (fun l hl => hp l (Finset.mem_filter.mp hl).1) hqpc
    (fun l hl => (Finset.mem_filter.mp hl).2.le) hlevel

theorem finite_sieve_lower_of_counts (A P : Finset ℕ) (z R : ℕ) (hz : 2 ≤ z)
    (hp : ∀ p ∈ P, p.Prime) (hpz : ∀ p ∈ P, p ≤ z)
    (t h : ℝ) (ht : 0 ≤ t) (hh : 17 ≤ h) (hcount : t-1 ≤ (A.card:ℝ))
    (hfirst : ∀ p ∈ P,
      ((A.filter (fun n => p ∣ n ∧ ∀ l ∈ P, l < p → ¬l ∣ n)).card:ℝ) ≤
        t*(sieveDensity (P.filter (fun l => l < p))/(p:ℝ))*
          (1+2*Real.exp (16-h*(Real.log z/Real.log p)))+(R:ℝ)^4) :
    t*sieveDensity P*(1-16*Real.exp (32-h))-(P.card:ℝ)*(R:ℝ)^4-1 ≤
      ((A.filter (fun n => ∀ p ∈ P, ¬p ∣ n)).card:ℝ) := by
  have hid : ((A.filter (fun n => ∀ p ∈ P, ¬p ∣ n)).card:ℝ) +
      ∑ p ∈ P, ((A.filter (fun n => p ∣ n ∧ ∀ l ∈ P, l < p → ¬l ∣ n)).card:ℝ) =
      A.card := by exact_mod_cast buchstab_partition A P
  have hs := Finset.sum_le_sum hfirst
  have he : (∑ p ∈ P, (t*(sieveDensity (P.filter (fun l => l < p))/(p:ℝ))*
      (1+2*Real.exp (16-h*(Real.log z/Real.log p)))+(R:ℝ)^4)) =
      t*(∑ p ∈ P, sieveDensity (P.filter (fun l => l < p))/(p:ℝ)) +
      2*t*(∑ p ∈ P, (sieveDensity (P.filter (fun l => l < p))/(p:ℝ))*
        Real.exp (16-h*(Real.log z/Real.log p)))+(P.card:ℝ)*(R:ℝ)^4 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hpm
    ring
  rw [he] at hs
  have hd := buchstab_density P
  have herr := mul_le_mul_of_nonneg_left (sieve_lower_error_sum P z hz hp hpz h hh)
    (show 0 ≤ 2*t by positivity)
  nlinarith only [hid,hs,hd,herr,hcount]

end MissingLinnik

end

/- MissingLinnik.FundamentalSieve -/
section

namespace MissingLinnik

open Finset

theorem finite_fundamental_sieve (N q b z h : ℕ) (P : Finset ℕ)
    (hq : 0 < q) (hz : 2 ≤ z) (hh : 17 ≤ h)
    (hp : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, q.Coprime p)
    (hpz : ∀ p ∈ P, p ≤ z) :
    |((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => ∀ p ∈ P, ¬p ∣ n)).card:ℝ) - ((N:ℝ)/q)*sieveDensity P| ≤
      16*Real.exp (32-(h:ℝ))*((N:ℝ)/q)*sieveDensity P +
        ((P.card:ℝ)+1)*(z:ℝ)^(4*h) := by
  have hz0 : (0:ℝ) < z := by exact_mod_cast (show 0<z by omega)
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have hR : 1 ≤ z^h := one_le_pow₀ (by omega : 1≤z)
  have hpow : (((z^h:ℕ):ℝ)^4) = (z:ℝ)^(4*h) := by
    rw [Nat.cast_pow,← pow_mul,Nat.mul_comm]
  have hlR : Real.log ((z^h:ℕ):ℝ) = (h:ℝ)*Real.log z := by rw [Nat.cast_pow,Real.log_pow]
  have hratio : Real.log ((z^h:ℕ):ℝ)/Real.log z = h := by rw [hlR]; field_simp
  have hhR : (17:ℝ) ≤ h := by exact_mod_cast hh
  have hupper := finite_sieve_upper N q b (z^h) z P hq hR hz hp hcop hpz
    (by rw [hratio]; exact hhR)
  rw [hratio,hpow] at hupper
  have hlower := finite_sieve_lower_of_counts
    ((Finset.range N).filter (fun n => Nat.ModEq q n b)) P z (z^h) hz hp hpz
    ((N:ℝ)/q) (h:ℝ) (by positivity) hhR
    (by have hc := (abs_le.mp (progression_count_error N q b hq)).1; linarith)
    (by
      intro p hpm
      have hp0 : (0:ℝ) < p := by exact_mod_cast (hp p hpm).pos
      have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (hp p hpm).one_lt)
      have hlog : Real.log (p:ℝ) ≤ Real.log z := Real.log_le_log hp0 (by exact_mod_cast hpz p hpm)
      have hu : 1 ≤ Real.log (z:ℝ)/Real.log p := (le_div_iff₀ hlp).mpr (by simpa)
      have he : Real.log ((z^h:ℕ):ℝ)/Real.log p = (h:ℝ)*(Real.log z/Real.log p) := by rw [hlR]; ring
      have ht := first_divisor_progression_upper N q b (z^h) z p P hq hR hz hp hcop hpz hpm
        (by rw [he]; nlinarith)
      rw [he] at ht
      convert ht using 1 <;> (first | rfl | ring))
  rw [hpow] at hlower
  have hpow1 : (1:ℝ) ≤ (z:ℝ)^(4*h) := one_le_pow₀ (by exact_mod_cast (show 1≤z by omega))
  have hv : 0 < sieveDensity P := sieveDensity_pos P hp
  have ht : (0:ℝ) ≤ (N:ℝ)/q := by positivity
  have hc : (0:ℝ) ≤ P.card := Nat.cast_nonneg _
  have he : 2*Real.exp (16-(h:ℝ)) ≤ 16*Real.exp (32-(h:ℝ)) := by
    have hm := Real.exp_le_exp.mpr (show 16-(h:ℝ) ≤ 32-h by linarith)
    have hn := Real.exp_pos (32-(h:ℝ))
    linarith
  have herr := mul_le_mul_of_nonneg_right he (show 0 ≤ ((N:ℝ)/q)*sieveDensity P by positivity)
  have herrR : 0 ≤ (P.card:ℝ)*(z:ℝ)^(4*h) := by positivity
  apply abs_le.mpr
  constructor <;> nlinarith only [hlower,hupper,hpow1,herr,herrR]

end MissingLinnik

end

/- MissingLinnik.RoughSieve -/
section

namespace MissingLinnik

open Finset

theorem coprime_of_modEq (n b q : ℕ) (hb : b.Coprime q) (hn : Nat.ModEq q n b) :
    n.Coprime q := by
  change n % q = b % q at hn
  change n.gcd q = 1
  rw [Nat.gcd_comm,Nat.gcd_rec,hn,← Nat.gcd_rec,Nat.gcd_comm]
  exact hb

theorem sieveDensity_primeFactors (q : ℕ) (hq : 0 < q) :
    sieveDensity q.primeFactors = (q.totient:ℝ)/q := by
  have he : (q.totient:ℝ) = (q:ℝ)*sieveDensity q.primeFactors := by
    have hh := Nat.totient_eq_mul_prod_factors q
    simp only [sieveDensity,one_div]
    have hh' := congrArg (fun x : ℚ => (x:ℝ)) hh
    push_cast at hh'
    exact hh'
  apply (eq_div_iff (show (q:ℝ) ≠ 0 by exact_mod_cast hq.ne')).mpr
  linarith only [he]

theorem sieveDensity_away_modulus (q z : ℕ) (hq : 0 < q) (hqz : q ≤ z) :
    sieveDensity ((Nat.primesLE z).filter (fun p => ¬ p ∣ q)) =
      sieveDensity (Nat.primesLE z)*(q:ℝ)/q.totient := by
  have hfilter : (Nat.primesLE z).filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpz,hp⟩,hpq⟩; exact ⟨hp,hpq,hq.ne'⟩
    · rintro ⟨hp,hpq,hqn⟩; exact ⟨⟨(Nat.le_of_dvd hq hpq).trans hqz,hp⟩,hpq⟩
  have he := Finset.prod_filter_mul_prod_filter_not (Nat.primesLE z)
    (fun p => p ∣ q) (fun p : ℕ => (1:ℝ)-1/p)
  change sieveDensity ((Nat.primesLE z).filter (fun p => p ∣ q))*
    sieveDensity ((Nat.primesLE z).filter (fun p => ¬p ∣ q)) = sieveDensity (Nat.primesLE z) at he
  rw [hfilter,sieveDensity_primeFactors q hq] at he
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht0 : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  apply (eq_div_iff ht0).mpr
  have hh := congrArg (fun x : ℝ => x*q) he
  field_simp at hh
  nlinarith only [hh]

theorem rough_numbers_sieve (N q b z h : ℕ) (hq : 0 < q) (hz : 2 ≤ z)
    (hqz : q ≤ z) (hb : b.Coprime q) (hh : 17 ≤ h) :
    |((((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => ∀ p ∈ Nat.primesLE z, ¬p ∣ n)).card:ℝ) -
        ((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z)| ≤
      16*Real.exp (32-(h:ℝ))*((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z)+
        (z:ℝ)^(5*h) := by
  let P := (Nat.primesLE z).filter (fun p => ¬p ∣ q)
  have hp : ∀ p ∈ P, p.Prime := fun p hpm => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpm).1).2
  have hpz : ∀ p ∈ P, p ≤ z := fun p hpm => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpm).1).1
  have hc : ∀ p ∈ P, q.Coprime p := by
    intro p hpm
    exact ((hp p hpm).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hpm).2).symm
  have hs := finite_fundamental_sieve N q b z h P hq hz hh hp hc hpz
  have hset : (((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => ∀ p ∈ P, ¬p ∣ n)) =
      (((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
      (fun n => ∀ p ∈ Nat.primesLE z, ¬p ∣ n)) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn,hnq⟩,hrough⟩
      refine ⟨⟨hn,hnq⟩,?_⟩
      intro p hpm hpn
      by_cases hpq : p ∣ q
      · have hnc := coprime_of_modEq n b q hb hnq
        have hd : p ∣ 1 := by rw [← hnc]; exact Nat.dvd_gcd hpn hpq
        exact (Nat.mem_primesLE.mp hpm).2.ne_one (Nat.dvd_one.mp hd)
      · exact hrough p (Finset.mem_filter.mpr ⟨hpm,hpq⟩) hpn
    · rintro ⟨hn,hrough⟩
      exact ⟨hn,fun p hpm => hrough p (Finset.mem_filter.mp hpm).1⟩
  have hmain : ((N:ℝ)/q)*sieveDensity P =
      ((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z) := by
    rw [sieveDensity_away_modulus q z hq hqz]
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  rw [hset,hmain] at hs
  have hsub : P ⊆ Finset.Icc 1 z := by
    intro p hpm
    exact Finset.mem_Icc.mpr ⟨(hp p hpm).one_le,hpz p hpm⟩
  have hcard : P.card ≤ z := by simpa using Finset.card_le_card hsub
  have hpow : (P.card:ℝ)+1 ≤ (z:ℝ)^h := by
    have hzR : (2:ℝ) ≤ z := by exact_mod_cast hz
    have hcR : (P.card:ℝ) ≤ z := by exact_mod_cast hcard
    have hm : (z:ℝ)^2 ≤ (z:ℝ)^h := pow_le_pow_right₀ (by linarith : (1:ℝ)≤z) (by omega : 2≤h)
    nlinarith
  have herr := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (z:ℝ)^(4*h) by positivity)
  have he : (z:ℝ)^h*(z:ℝ)^(4*h) = (z:ℝ)^(5*h) := by rw [← pow_add]; congr 1; omega
  rw [he] at herr
  have hmain' : 16*Real.exp (32-(h:ℝ))*((N:ℝ)/q)*sieveDensity P =
      16*Real.exp (32-(h:ℝ))*((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z) := by
    calc
      _ = 16*Real.exp (32-(h:ℝ))*(((N:ℝ)/q)*sieveDensity P) := by ring
      _ = _ := by rw [hmain]; ring
  rw [hmain'] at hs
  linarith

end MissingLinnik

end

/- MissingLinnik.SieveDensityBound -/
section

namespace MissingLinnik

open Finset

theorem harmonic_le_inverse_sieveDensity (z : ℕ) :
    (harmonic z:ℝ) ≤ (sieveDensity (Nat.primesLE z))⁻¹ := by
  classical
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)⁻¹
    map_one' := by norm_num
    map_mul' := by intro a b; simp only [Nat.cast_mul,mul_inv] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact (inv_lt_one₀ (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  have hs := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) hf (Nat.primesLE z)
  let e : {n : ℕ // n ∈ Finset.Icc 1 z} ↪ Nat.factoredNumbers (Nat.primesLE z) := {
    toFun := fun n => ⟨n.val,Nat.mem_factoredNumbers_of_primeFactors_subset
      (by have := (Finset.mem_Icc.mp n.property).1; omega) (by
        intro p hp
        exact Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd (by have := (Finset.mem_Icc.mp n.property).1; omega)
            (Nat.dvd_of_mem_primeFactors hp)).trans (Finset.mem_Icc.mp n.property).2,
           Nat.prime_of_mem_primeFactors hp⟩)⟩
    inj' := by
      intro a b hab
      have heq : a.val = b.val := congrArg (fun n : Nat.factoredNumbers (Nat.primesLE z) => n.val) hab
      exact Subtype.ext heq }
  let S := (Finset.Icc 1 z).attach.map e
  have hb := Summable.sum_le_tsum S (fun n hn => show (0:ℝ) ≤ f n by dsimp [f]; positivity) hs.2.summable
  rw [hs.2.tsum_eq] at hb
  have he : (∑ n ∈ S, f n) = (harmonic z:ℝ) := by
    rw [show S = (Finset.Icc 1 z).attach.map e by rfl,Finset.sum_map]
    change (∑ n ∈ (Finset.Icc 1 z).attach, (n.val:ℝ)⁻¹) = (harmonic z:ℝ)
    rw [Finset.sum_attach (Finset.Icc 1 z) (fun n : ℕ => (n:ℝ)⁻¹)]
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  have hp : (Nat.primesLE z).filter Nat.Prime = Nat.primesLE z :=
    Finset.filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  rw [he,hp] at hb
  simpa only [f,MonoidHom.coe_mk,OneHom.coe_mk,sieveDensity,one_div,Finset.prod_inv_distrib] using hb

theorem sieveDensity_le_inv_log (z : ℕ) (hz : 2 ≤ z) :
    sieveDensity (Nat.primesLE z) ≤ (Real.log (z:ℝ))⁻¹ := by
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have hv : 0 < sieveDensity (Nat.primesLE z) :=
    sieveDensity_pos _ (fun p hp => (Nat.mem_primesLE.mp hp).2)
  have hh : Real.log (z:ℝ) ≤ (sieveDensity (Nat.primesLE z))⁻¹ := by
    apply (log_le_harmonic_floor (z:ℝ) (by positivity)).trans
    simpa only [Nat.floor_natCast] using harmonic_le_inverse_sieveDensity z
  have ht := mul_le_mul_of_nonneg_right hh hv.le
  rw [inv_mul_cancel₀ hv.ne'] at ht
  rw [← one_div]
  apply (le_div_iff₀ hlz).mpr
  nlinarith only [ht]

end MissingLinnik

end

/- MissingLinnik.RoughDiscrepancy -/
section

namespace MissingLinnik

open Finset

noncomputable def roughCount (N z : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => ∀ p ∈ Nat.primesLE z, ¬p ∣ n)).card

noncomputable def roughProgressionCount (N q b z : ℕ) : ℕ :=
  (((Finset.range N).filter (fun n => Nat.ModEq q n b)).filter
    (fun n => ∀ p ∈ Nat.primesLE z, ¬p ∣ n)).card

theorem rough_count_sieve (N z h : ℕ) (hz : 2 ≤ z) (hh : 17 ≤ h) :
    |(roughCount N z:ℝ)-(N:ℝ)*sieveDensity (Nat.primesLE z)| ≤
      16*Real.exp (32-(h:ℝ))*(N:ℝ)*sieveDensity (Nat.primesLE z)+(z:ℝ)^(5*h) := by
  have hs := rough_numbers_sieve N 1 0 z h (by omega) hz (by omega) (by simp) hh
  simpa only [Nat.ModEq,Nat.mod_one,Finset.filter_true,Nat.totient_one,Nat.cast_one,div_one,roughCount] using hs

theorem rough_discrepancy_sieve (N q b z h : ℕ) (hq : 0 < q) (hz : 2 ≤ z)
    (hqz : q ≤ z) (hb : b.Coprime q) (hh : 17 ≤ h) :
    |(roughProgressionCount N q b z:ℝ)-(roughCount N z:ℝ)/q.totient| ≤
      32*Real.exp (32-(h:ℝ))*((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z)+
        2*(z:ℝ)^(5*h) := by
  have ha := rough_numbers_sieve N q b z h hq hz hqz hb hh
  have ht := rough_count_sieve N z h hz hh
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hscaled := div_le_div_of_nonneg_right ht hφ.le
  have hrem : (z:ℝ)^(5*h)/q.totient ≤ (z:ℝ)^(5*h) :=
    div_le_self (by positivity) hφ1
  have he : (roughProgressionCount N q b z:ℝ)-(roughCount N z:ℝ)/q.totient =
      ((roughProgressionCount N q b z:ℝ)-((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z))-
      ((roughCount N z:ℝ)-(N:ℝ)*sieveDensity (Nat.primesLE z))/q.totient := by ring
  rw [he]
  have htri := abs_sub
    ((roughProgressionCount N q b z:ℝ)-((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z))
    (((roughCount N z:ℝ)-(N:ℝ)*sieveDensity (Nat.primesLE z))/q.totient)
  rw [abs_div,abs_of_pos hφ] at htri
  change |(roughProgressionCount N q b z:ℝ)-((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z)| ≤ _ at ha
  have he' : (16*Real.exp (32-(h:ℝ))*(N:ℝ)*sieveDensity (Nat.primesLE z)+(z:ℝ)^(5*h))/q.totient =
      16*Real.exp (32-(h:ℝ))*((N:ℝ)/q.totient)*sieveDensity (Nat.primesLE z)+(z:ℝ)^(5*h)/q.totient := by ring
  rw [he'] at hscaled
  linarith

theorem rough_discrepancy_log_bound (N q b z h : ℕ) (hq : 0 < q) (hz : 2 ≤ z)
    (hqz : q ≤ z) (hb : b.Coprime q) (hh : 17 ≤ h) :
    |(roughProgressionCount N q b z:ℝ)-(roughCount N z:ℝ)/q.totient| ≤
      32*Real.exp (32-(h:ℝ))*(N:ℝ)/(q.totient*Real.log z)+2*(z:ℝ)^(5*h) := by
  have hs := rough_discrepancy_sieve N q b z h hq hz hqz hb hh
  have hv := mul_le_mul_of_nonneg_left (sieveDensity_le_inv_log z hz)
    (show 0 ≤ 32*Real.exp (32-(h:ℝ))*((N:ℝ)/q.totient) by positivity)
  have he : 32*Real.exp (32-(h:ℝ))*((N:ℝ)/q.totient)*(Real.log (z:ℝ))⁻¹ =
      32*Real.exp (32-(h:ℝ))*(N:ℝ)/(q.totient*Real.log z) := by ring
  rw [he] at hv
  linarith

end MissingLinnik

end

/- MissingLinnik.RoughUpperPower -/
section

namespace MissingLinnik

open Finset

theorem logarithmic_scale_absorption (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (F : ℝ) (hF : 0 ≤ F) (hFq : F ≤ q) :
    F*Real.log ((q^(170*k):ℕ):ℝ) ≤ (q:ℝ)^(85*k) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hlq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hlog : Real.log (q:ℝ) ≤ q := Real.log_le_self hq0.le
  have hkpow : k ≤ 2^k := (Nat.lt_pow_self (by omega : 1<2)).le
  have h170 : 170*k ≤ 2^(k+8) := by
    rw [pow_add]
    norm_num
    nlinarith
  have hpow : 170*k ≤ q^(k+8) := h170.trans (Nat.pow_le_pow_left hq _)
  have hpowR : (170:ℝ)*k ≤ (q:ℝ)^(k+8) := by exact_mod_cast hpow
  have hsmall : (q:ℝ)^(k+10) ≤ (q:ℝ)^(85*k) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1≤q by omega)) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hpowR (sq_nonneg (q:ℝ))
  have he : (q:ℝ)^(k+8)*(q:ℝ)^2 = (q:ℝ)^(k+10) := by rw [← pow_add]
  rw [he] at hmul
  have hFlog := mul_le_mul hFq hlog hlq (Nat.cast_nonneg q)
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  have hscaled := mul_le_mul_of_nonneg_left hFlog (show 0 ≤ (170:ℝ)*k by positivity)
  nlinarith only [hscaled,hmul,hsmall]

theorem rough_progression_upper_power (N q k m b : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hm : 0 < m) (hmq : m ≤ q) (hb : b.Coprime m) (hN : q^(170*k) ≤ N) :
    (roughProgressionCount N m b (q^(170*k)):ℝ) ≤
      (170*(1+16*Real.exp 15)+1)*(N:ℝ)/(m.totient*Real.log ((q^(170*k):ℕ):ℝ)) := by
  have hq1 : 1 ≤ q := by omega
  have hqk : q ≤ q^k := by simpa using Nat.pow_le_pow_right hq1 hk
  have hz : 2 ≤ q^k := hq.trans hqk
  have hzY : q^k ≤ q^(170*k) := Nat.pow_le_pow_right hq1 (by omega)
  have hsub : roughProgressionCount N m b (q^(170*k)) ≤ roughProgressionCount N m b (q^k) := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn,hrough⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hn,?_⟩
    intro p hp
    exact hrough p (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hzY,(Nat.mem_primesLE.mp hp).2⟩)
  have hs := (abs_le.mp (rough_numbers_sieve N m b (q^k) 17 hm hz (hmq.trans hqk) hb (by omega))).2
  change (roughProgressionCount N m b (q^k):ℝ)-_ ≤ _ at hs
  norm_num at hs
  have hφ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hφq : (m.totient:ℝ) ≤ q := by exact_mod_cast (Nat.totient_le m).trans hmq
  have hlogq : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  have hlogz : 0 < Real.log ((q^k:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<q^k by omega))
  have hlogY : 0 < Real.log ((q^(170*k):ℕ):ℝ) := Real.log_pos
    (by exact_mod_cast (show 1<q^(170*k) from lt_of_lt_of_le (by omega : 1<q^k) hzY))
  have hv := mul_le_mul_of_nonneg_left (sieveDensity_le_inv_log (q^k) hz)
    (show 0 ≤ (1+16*Real.exp 15)*((N:ℝ)/m.totient) by positivity)
  have hscale : Real.log ((q^(170*k):ℕ):ℝ) = 170*Real.log ((q^k:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    ring
  have herr : (((q^k:ℕ):ℝ)^85) ≤ (N:ℝ)/(m.totient*Real.log ((q^(170*k):ℕ):ℝ)) := by
    apply (le_div_iff₀ (mul_pos hφ hlogY)).mpr
    have hbnd := logarithmic_scale_absorption q k hq hk m.totient hφ.le hφq
    have ht := mul_le_mul_of_nonneg_left hbnd (show 0 ≤ (q:ℝ)^(85*k) by positivity)
    have he : (q:ℝ)^(85*k)*(q:ℝ)^(85*k) = (q:ℝ)^(170*k) := by
      rw [← pow_add,show 85*k+85*k=170*k by omega]
    rw [he] at ht
    have hNR : (q:ℝ)^(170*k) ≤ N := by exact_mod_cast hN
    rw [Nat.cast_pow,← pow_mul,Nat.mul_comm k 85]
    nlinarith only [ht,hNR]
  have hv' : (1+16*Real.exp 15)*((N:ℝ)/m.totient)*(Real.log ((q^k:ℕ):ℝ))⁻¹ =
      (170*(1+16*Real.exp 15))*(N:ℝ)/(m.totient*Real.log ((q^(170*k):ℕ):ℝ)) := by
    rw [hscale]
    field_simp
  rw [hv'] at hv
  have hsubR : (roughProgressionCount N m b (q^(170*k)):ℝ) ≤ roughProgressionCount N m b (q^k) := by exact_mod_cast hsub
  have hv0 := sieveDensity_pos (Nat.primesLE (q^k)) (fun p hp => (Nat.mem_primesLE.mp hp).2)
  have he : (170*(1+16*Real.exp 15)+1)*(N:ℝ)/(m.totient*Real.log ((q^(170*k):ℕ):ℝ)) =
      (170*(1+16*Real.exp 15))*(N:ℝ)/(m.totient*Real.log ((q^(170*k):ℕ):ℝ))+
      (N:ℝ)/(m.totient*Real.log ((q^(170*k):ℕ):ℝ)) := by ring
  rw [he]
  push_cast at hs hv herr ⊢
  nlinarith only [hs,hv,herr,hsubR]

end MissingLinnik

end

/- MissingLinnik.ExponentialSieveParameters -/
section

namespace MissingLinnik

theorem log_nat_ge_half (z : ℕ) (hz : 2 ≤ z) : (1:ℝ)/2 ≤ Real.log z := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hm := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤z by exact_mod_cast hz)
  norm_num at hh
  linarith

theorem sieve_remainder_absorption (N z h : ℕ) (hz : 2 ≤ z) (hh : 1 ≤ h)
    (hN : z^(10*h) ≤ N) (F : ℝ) (hF : 0 < F) (hFz : F ≤ z) :
    (z:ℝ)^(5*h) ≤ ((N:ℝ)/(F*Real.log z))*Real.exp (-(h:ℝ)) := by
  have hz0 : (0:ℝ) < z := by exact_mod_cast (show 0<z by omega)
  have hlz := log_nat_ge_half z hz
  have hlz0 : 0 < Real.log (z:ℝ) := by linarith
  have he : Real.exp (h:ℝ) ≤ (z:ℝ)^(2*h) := by
    have hlog : (h:ℝ) ≤ Real.log ((z:ℝ)^(2*h)) := by
      rw [Real.log_pow]
      push_cast
      have ht := mul_le_mul_of_nonneg_left hlz (show 0 ≤ 2*(h:ℝ) by positivity)
      nlinarith only [ht]
    have ht := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (pow_pos hz0 _)] at ht
  have hFlog : F*Real.log (z:ℝ) ≤ (z:ℝ)^2 := by
    have hh := mul_le_mul hFz (Real.log_le_self hz0.le) hlz0.le hz0.le
    nlinarith only [hh]
  have hmul := mul_le_mul hFlog he (Real.exp_pos (h:ℝ)).le (sq_nonneg (z:ℝ))
  have hmul' := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (z:ℝ)^(5*h) by positivity)
  have hpow : (z:ℝ)^(5*h)*((z:ℝ)^2*(z:ℝ)^(2*h)) = (z:ℝ)^(7*h+2) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [hpow] at hmul'
  have horder : (z:ℝ)^(7*h+2) ≤ (z:ℝ)^(10*h) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1≤z by omega)) (by omega)
  have hNR : (z:ℝ)^(10*h) ≤ N := by exact_mod_cast hN
  rw [Real.exp_neg]
  have hfrac : ((N:ℝ)/(F*Real.log z))*(Real.exp (h:ℝ))⁻¹ =
      (N:ℝ)/(F*Real.log z*Real.exp (h:ℝ)) := by ring
  rw [hfrac]
  apply (le_div_iff₀ (by positivity : 0 < F*Real.log (z:ℝ)*Real.exp (h:ℝ))).mpr
  nlinarith only [hmul',horder,hNR]

theorem rough_discrepancy_exponential_level (N q b z h : ℕ) (hq : 0 < q) (hz : 2 ≤ z)
    (hqz : q ≤ z) (hb : b.Coprime q) (hh : 17 ≤ h) (hN : z^(10*h) ≤ N) :
    |(roughProgressionCount N q b z:ℝ)-(roughCount N z:ℝ)/q.totient| ≤
      (32*Real.exp 32+2)*((N:ℝ)/(q.totient*Real.log z))*Real.exp (-(h:ℝ)) := by
  have hs := rough_discrepancy_log_bound N q b z h hq hz hqz hb hh
  have hr := sieve_remainder_absorption N z h hz (by omega) hN q.totient
    (by exact_mod_cast Nat.totient_pos.mpr hq)
    (by exact_mod_cast (Nat.totient_le q).trans hqz)
  have he : Real.exp (32-(h:ℝ)) = Real.exp 32*Real.exp (-(h:ℝ)) := by rw [← Real.exp_add]; congr 1
  rw [he] at hs
  have he' : 32*(Real.exp 32*Real.exp (-(h:ℝ)))*(N:ℝ)/(q.totient*Real.log z) =
      32*Real.exp 32*((N:ℝ)/(q.totient*Real.log z))*Real.exp (-(h:ℝ)) := by ring
  rw [he'] at hs
  nlinarith only [hs,hr]

theorem rough_discrepancy_large (N q b z : ℕ) (hq : 0 < q) (hz : 2 ≤ z)
    (hqz : q ≤ z) (hb : b.Coprime q) (hN : z^170 ≤ N) :
    |(roughProgressionCount N q b z:ℝ)-(roughCount N z:ℝ)/q.totient| ≤
      ((32*Real.exp 32+2)*Real.exp 1)*((N:ℝ)/(q.totient*Real.log z))*
        Real.exp (-Real.log N/(10*Real.log z)) := by
  have hz1 : 1 < z := by omega
  have hz0 : 0 < z := by omega
  have hN0 : 0 < N := lt_of_lt_of_le (Nat.pow_pos hz0) hN
  let h := Nat.log z N/10
  have hlog : 170 ≤ Nat.log z N := Nat.le_log_of_pow_le hz1 hN
  have hh : 17 ≤ h := (Nat.le_div_iff_mul_le (by omega : 0<10)).mpr (by omega)
  have hlevel : z^(10*h) ≤ N := Nat.pow_le_of_le_log hN0.ne'
    (by have := Nat.div_mul_le_self (Nat.log z N) 10; dsimp [h]; omega)
  have hupper : N < z^(10*(h+1)) := Nat.lt_pow_of_log_lt hz1 (by
    have := Nat.mod_lt (Nat.log z N) (by omega : 0<10)
    have := Nat.mod_add_div (Nat.log z N) 10
    dsimp [h]
    omega)
  have hs := rough_discrepancy_exponential_level N q b z h hq hz hqz hb hh hlevel
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast hz1)
  have hlogupper := Real.log_le_log (show (0:ℝ)<N by exact_mod_cast hN0)
    (show (N:ℝ) ≤ (z:ℝ)^(10*(h+1)) by exact_mod_cast hupper.le)
  rw [Real.log_pow] at hlogupper
  push_cast at hlogupper
  have hratio : Real.log (N:ℝ)/(10*Real.log z) ≤ (h:ℝ)+1 := by
    apply (div_le_iff₀ (by positivity : 0<10*Real.log (z:ℝ))).mpr
    nlinarith only [hlogupper]
  have he : Real.exp (-(h:ℝ)) ≤ Real.exp 1*Real.exp (-Real.log N/(10*Real.log z)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [neg_div]
    linarith
  have ht := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (32*Real.exp 32+2)*((N:ℝ)/(q.totient*Real.log z)) by positivity)
  have he' : (32*Real.exp 32+2)*((N:ℝ)/(q.totient*Real.log z))*
      (Real.exp 1*Real.exp (-Real.log N/(10*Real.log z))) =
      ((32*Real.exp 32+2)*Real.exp 1)*((N:ℝ)/(q.totient*Real.log z))*
        Real.exp (-Real.log N/(10*Real.log z)) := by ring
  rw [he'] at ht
  exact hs.trans ht

end MissingLinnik

end

/- MissingLinnik.UniformRoughDiscrepancy -/
section

namespace MissingLinnik

noncomputable def roughUpperConstant : ℝ := 170*(1+16*Real.exp 15)+1
noncomputable def roughDiscrepancyConstant : ℝ :=
  (32*Real.exp 32+2)*Real.exp 1+2*roughUpperConstant*Real.exp 17

theorem roughProgressionCount_one (N z : ℕ) : roughProgressionCount N 1 0 z = roughCount N z := by
  simp only [roughProgressionCount,roughCount,Nat.ModEq,Nat.mod_one,Finset.filter_true]

theorem uniform_rough_discrepancy (N q k b : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hb : b.Coprime q) (hN : q^(170*k) ≤ N) :
    |(roughProgressionCount N q b (q^(170*k)):ℝ)-(roughCount N (q^(170*k)):ℝ)/q.totient| ≤
      roughDiscrepancyConstant*((N:ℝ)/(q.totient*Real.log ((q^(170*k):ℕ):ℝ)))*
        Real.exp (-Real.log N/(10*Real.log ((q^(170*k):ℕ):ℝ))) := by
  let Y := q^(170*k)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2 ≤ Y := hq.trans hqY
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hlogY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hC : 0 < roughUpperConstant := by unfold roughUpperConstant; positivity
  change |(roughProgressionCount N q b Y:ℝ)-(roughCount N Y:ℝ)/q.totient| ≤
    roughDiscrepancyConstant*((N:ℝ)/(q.totient*Real.log Y))*Real.exp (-Real.log N/(10*Real.log Y))
  by_cases hlarge : Y^170 ≤ N
  · have hs := rough_discrepancy_large N q b Y (by omega) hY hqY hb hlarge
    apply hs.trans
    have hcoef : (32*Real.exp 32+2)*Real.exp 1 ≤ roughDiscrepancyConstant := by
      unfold roughDiscrepancyConstant
      have ht : 0 ≤ 2*roughUpperConstant*Real.exp 17 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.exp_pos _).le
  · have hA := rough_progression_upper_power N q k q b hq hk (by omega) le_rfl hb hN
    have hAll := rough_progression_upper_power N q k 1 0 hq hk (by omega) (by omega) (by simp) hN
    rw [roughProgressionCount_one] at hAll
    simp only [Nat.totient_one,Nat.cast_one,one_mul] at hAll
    change (roughProgressionCount N q b Y:ℝ) ≤ roughUpperConstant*(N:ℝ)/(q.totient*Real.log Y) at hA
    change (roughCount N Y:ℝ) ≤ roughUpperConstant*(N:ℝ)/Real.log Y at hAll
    have hAll' := div_le_div_of_nonneg_right hAll hφ.le
    have he : (roughUpperConstant*(N:ℝ)/Real.log Y)/q.totient =
      roughUpperConstant*((N:ℝ)/(q.totient*Real.log Y)) := by ring
    rw [he] at hAll'
    have hAe : roughUpperConstant*(N:ℝ)/(q.totient*Real.log Y) =
      roughUpperConstant*((N:ℝ)/(q.totient*Real.log Y)) := by ring
    rw [hAe] at hA
    have habs : |(roughProgressionCount N q b Y:ℝ)-(roughCount N Y:ℝ)/q.totient| ≤
        2*roughUpperConstant*((N:ℝ)/(q.totient*Real.log Y)) := by
      have ha0 : (0:ℝ) ≤ roughProgressionCount N q b Y := Nat.cast_nonneg _
      have hb0 : (0:ℝ) ≤ (roughCount N Y:ℝ)/q.totient := by positivity
      apply abs_le.mpr
      constructor <;> nlinarith only [hA,hAll',ha0,hb0]
    have hlog := Real.log_le_log hN0
      (show (N:ℝ) ≤ (Y:ℝ)^170 by exact_mod_cast (Nat.le_of_lt (not_le.mp hlarge)))
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hr : Real.log (N:ℝ)/(10*Real.log Y) ≤ 17 := by
      apply (div_le_iff₀ (by positivity : 0<10*Real.log (Y:ℝ))).mpr
      linarith
    have hexp : 1 ≤ Real.exp 17*Real.exp (-Real.log N/(10*Real.log Y)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      simp only [neg_div]
      linarith
    have ht := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ 2*roughUpperConstant*((N:ℝ)/(q.totient*Real.log Y)) by positivity)
    have hcoef : 2*roughUpperConstant*Real.exp 17 ≤ roughDiscrepancyConstant := by
      unfold roughDiscrepancyConstant
      have ht : 0 ≤ (32*Real.exp 32+2)*Real.exp 1 := by positivity
      linarith
    have ht' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (N:ℝ)/(q.totient*Real.log Y) by positivity))
      (Real.exp_pos (-Real.log N/(10*Real.log Y))).le
    nlinarith only [habs,ht,ht']

end MissingLinnik

end

/- MissingLinnik.MertensMangoldt -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

theorem sum_divisor_sums (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ n.divisors, f d) =
      ∑ d ∈ Finset.Ioc 0 N, f d*(N/d:ℕ) := by
  have hdiv (n : ℕ) (hn : n ∈ Finset.Ioc 0 N) :
      n.divisors = (Finset.Ioc 0 N).filter (fun d => d ∣ n) := by
    obtain ⟨hn0,hnN⟩ := Finset.mem_Ioc.mp hn
    ext d
    constructor
    · intro hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd)).trans hnN⟩,
        Nat.dvd_of_mem_divisors hd⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hn0.ne'⟩
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N, if d ∣ n then f d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hdiv n hn,Finset.sum_filter]
    _ = ∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N, if d ∣ n then f d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter,Finset.sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
      ring

theorem log_factorial_eq_mangoldt_floor (N : ℕ) :
    Real.log (N.factorial:ℝ) =
      ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d*(N/d:ℕ) := by
  rw [← sum_log_factorial]
  simp_rw [← vonMangoldt_sum]
  exact sum_divisor_sums N vonMangoldt

theorem nat_div_cast_error (N d : ℕ) (hd : 0 < d) :
    0 ≤ (N:ℝ)/d-(N/d:ℕ) ∧ (N:ℝ)/d-(N/d:ℕ) ≤ 1 := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hm : ((N%d:ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  have hm0 : (0:ℝ) ≤ ((N%d:ℕ):ℝ) := Nat.cast_nonneg _
  have he : (N:ℝ) = (N/d:ℕ)*d+(N%d:ℕ) := by
    exact_mod_cast (show N = N/d*d+N%d by simpa [Nat.mul_comm] using (Nat.div_add_mod N d).symm)
  have hdiv := div_mul_cancel₀ (N:ℝ) hdR.ne'
  constructor <;> nlinarith only [he,hm,hm0,hdiv,hdR]

theorem mangoldt_sum_le_six (N : ℕ) :
    (∑ d ∈ Finset.Ioc 0 N, vonMangoldt d) ≤ 6*(N:ℝ) := by
  have hh := Chebyshev.psi_le_const_mul_self (x := (N:ℝ)) (by positivity)
  simp only [Chebyshev.psi,Nat.floor_natCast] at hh
  have hl : Real.log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem mangoldt_weighted_mertens (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Ioc 0 N, vonMangoldt d/(d:ℝ))-Real.log N| ≤ 6 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have he : (N:ℝ)*(∑ d ∈ Finset.Ioc 0 N, vonMangoldt d/(d:ℝ))-
      Real.log (N.factorial:ℝ) =
      ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d*((N:ℝ)/d-(N/d:ℕ)) := by
    rw [log_factorial_eq_mangoldt_floor,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hs0 : 0 ≤ ∑ d ∈ Finset.Ioc 0 N, vonMangoldt d*((N:ℝ)/d-(N/d:ℕ)) := by
    apply Finset.sum_nonneg
    intro d hd
    exact mul_nonneg vonMangoldt_nonneg (nat_div_cast_error N d (Finset.mem_Ioc.mp hd).1).1
  have hs1 : (∑ d ∈ Finset.Ioc 0 N, vonMangoldt d*((N:ℝ)/d-(N/d:ℕ))) ≤ 6*(N:ℝ) := by
    apply (Finset.sum_le_sum (fun d hd => ?_)).trans (mangoldt_sum_le_six N)
    have ht := mul_le_mul_of_nonneg_left (nat_div_cast_error N d (Finset.mem_Ioc.mp hd).1).2
      (vonMangoldt_nonneg (n := d))
    simpa using ht
  have hlo := log_factorial_lower N
  have hhi := log_factorial_le N
  apply abs_le.mpr
  constructor <;> nlinarith only [he,hs0,hs1,hlo,hhi,hN0]

end MissingLinnik

end

/- MissingLinnik.GeometricPartialSums -/
section

namespace MissingLinnik

open Finset

theorem weighted_sum_four_power (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 0)
    (hsum : ∀ k : ℕ, (∑ n ∈ Finset.Ioc 0 (4^k), a n) ≤ C*(2:ℝ)^k) (k : ℕ) :
    (∑ n ∈ Finset.Ioc 0 (4^k), a n/(n:ℝ)) ≤ 4*C*(1-(2:ℝ)⁻¹^k) := by
  induction k with
  | zero => norm_num [show Finset.Ioc 0 1 = {1} by rfl,ha1]
  | succ k ih =>
    have hpow : 4^k ≤ 4^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsplit := Finset.sum_Ioc_consecutive (f := fun n : ℕ => a n/(n:ℝ))
      (show 0 ≤ 4^k by omega) hpow
    have htail : (∑ n ∈ Finset.Ioc (4^k) (4^(k+1)), a n/(n:ℝ)) ≤
        (C*(2:ℝ)^(k+1))/(4:ℝ)^k := by
      calc
        _ ≤ ∑ n ∈ Finset.Ioc (4^k) (4^(k+1)), a n/(4:ℝ)^k := by
          apply Finset.sum_le_sum
          intro n hn
          apply div_le_div_of_nonneg_left (ha n) (by positivity)
          exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
        _ = (∑ n ∈ Finset.Ioc (4^k) (4^(k+1)), a n)/(4:ℝ)^k := by rw [Finset.sum_div]
        _ ≤ (∑ n ∈ Finset.Ioc 0 (4^(k+1)), a n)/(4:ℝ)^k := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2⟩
          · intro n hn hn'; exact ha n
        _ ≤ _ := div_le_div_of_nonneg_right (hsum (k+1)) (by positivity)
    have he : 4*C*(1-(2:ℝ)⁻¹^k)+(C*(2:ℝ)^(k+1))/(4:ℝ)^k =
        4*C*(1-(2:ℝ)⁻¹^(k+1)) := by
      have h4 : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [pow_two,← mul_pow]; norm_num
      rw [h4]
      simp only [pow_succ,inv_pow]
      field_simp
      ring
    rw [← hsplit]
    exact (add_le_add ih htail).trans he.le

theorem weighted_sum_of_sqrt_growth (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 0)
    (hsum : ∀ N : ℕ, (∑ n ∈ Finset.Ioc 0 N, a n) ≤ C*Real.sqrt N) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, a n/(n:ℝ)) ≤ 4*C := by
  have hs (k : ℕ) : (∑ n ∈ Finset.Ioc 0 (4^k), a n) ≤ C*(2:ℝ)^k := by
    have hh := hsum (4^k)
    have he : Real.sqrt ((4^k:ℕ):ℝ) = (2:ℝ)^k := by
      push_cast
      have h4 : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [pow_two,← mul_pow]; norm_num
      rw [h4,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]
    rwa [he] at hh
  have hN : N ≤ 4^N := by
    exact (Nat.lt_pow_self (by omega : 1<4)).le
  have hh := weighted_sum_four_power a C hC ha ha1 hs N
  have hsub : (∑ n ∈ Finset.Ioc 0 N, a n/(n:ℝ)) ≤
      ∑ n ∈ Finset.Ioc 0 (4^N), a n/(n:ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2.trans hN⟩
    · intro n hn hn'; exact div_nonneg (ha n) (Nat.cast_nonneg n)
  have he : 0 ≤ 4*C*((2:ℝ)⁻¹^N) := by positivity
  linarith

end MissingLinnik

end

/- MissingLinnik.PrimeMertens -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

noncomputable def properPrimePowerWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else vonMangoldt n

theorem properPrimePowerWeight_nonneg (n : ℕ) : 0 ≤ properPrimePowerWeight n := by
  unfold properPrimePowerWeight
  split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]

theorem sum_properPrimePowerWeight (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, properPrimePowerWeight n) =
      Chebyshev.psi N-Chebyshev.theta N := by
  simp only [Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · simp [properPrimePowerWeight,hp,vonMangoldt_apply_prime hp]
  · simp [properPrimePowerWeight,hp]

theorem psi_sub_theta_le_eighteen_sqrt (x : ℝ) :
    Chebyshev.psi x-Chebyshev.theta x ≤ 18*Real.sqrt x := by
  rcases le_total x 1 with hx | hx
  · rw [Chebyshev.theta_eq_zero_of_le_one hx,Chebyshev.psi_eq_zero_of_le_one hx,sub_self]
    positivity
  have hroot (n : ℕ) (hn : 2 ≤ n) :
      Chebyshev.psi (x^((1:ℝ)/n)) ≤ (Real.log 4+4)*Real.sqrt x := by
    grw [Chebyshev.psi_le_const_mul_self (by positivity),Real.sqrt_eq_rpow]
    gcongr
    norm_cast
  have hh := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := hroot 2 (by omega)
  have h3 := hroot 3 (by omega)
  have h5 := hroot 5 (by omega)
  have hl : Real.log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg x)
  nlinarith only [hh,h2,h3,h5,ht]

theorem proper_prime_power_mass_le (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, properPrimePowerWeight n/(n:ℝ)) ≤ 72 := by
  apply (weighted_sum_of_sqrt_growth properPrimePowerWeight 18 (by norm_num)
    properPrimePowerWeight_nonneg (by simp [properPrimePowerWeight]) ?_ N).trans (by norm_num)
  intro M
  rw [sum_properPrimePowerWeight]
  exact psi_sub_theta_le_eighteen_sqrt M

theorem prime_weighted_mertens (N : ℕ) (hN : 1 ≤ N) :
    |(∑ p ∈ Nat.primesLE N, Real.log p/(p:ℝ))-Real.log N| ≤ 78 := by
  have hset : (Finset.Ioc 0 N).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp0,hpN⟩,hp⟩; exact ⟨hpN,hp⟩
    · rintro ⟨hpN,hp⟩; exact ⟨⟨hp.pos,hpN⟩,hp⟩
  have he : (∑ n ∈ Finset.Ioc 0 N, vonMangoldt n/(n:ℝ)) =
      (∑ p ∈ Nat.primesLE N, Real.log p/(p:ℝ))+
      ∑ n ∈ Finset.Ioc 0 N, properPrimePowerWeight n/(n:ℝ) := by
    rw [← hset,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [properPrimePowerWeight,hp,vonMangoldt_apply_prime hp]
    · simp [properPrimePowerWeight,hp]
  have hh := abs_le.mp (mangoldt_weighted_mertens N hN)
  have hpp := proper_prime_power_mass_le N
  have hpp0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 N, properPrimePowerWeight n/(n:ℝ) :=
    Finset.sum_nonneg (fun n hn => div_nonneg (properPrimePowerWeight_nonneg n) (Nat.cast_nonneg n))
  apply abs_le.mpr
  constructor <;> linarith

end MissingLinnik

end

/- MissingLinnik.PrimeMassReal -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

theorem log_floor_gap (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ Real.log x-Real.log (Nat.floor x) ∧ Real.log x-Real.log (Nat.floor x) ≤ 1 := by
  have hN : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
  have hNpos : (0:ℝ) < Nat.floor x := by exact_mod_cast (show 0<Nat.floor x by omega)
  have hf : (Nat.floor x:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog := Real.log_le_log hNpos hf
  have hN1 : (1:ℝ) ≤ Nat.floor x := by exact_mod_cast hN
  have hxlt := Nat.lt_floor_add_one x
  have hxu : x ≤ 2*(Nat.floor x:ℝ) := by linarith
  have hlogu := Real.log_le_log (show 0<x by linarith) hxu
  rw [Real.log_mul (by norm_num) hNpos.ne'] at hlogu
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  constructor <;> linarith

end MissingLinnik

end

/- MissingLinnik.PrimeLogMoment -/
section

namespace MissingLinnik

open Finset MeasureTheory

theorem inv_integrableOn_Icc_one (x : ℝ) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc 1 x) := by
  apply ContinuousOn.integrableOn_Icc
  apply continuousOn_id.inv₀
  intro t ht
  change t ≠ 0
  linarith [ht.1]

theorem log_inv_continuousOn_Icc_one (x : ℝ) :
    ContinuousOn (fun t : ℝ => t⁻¹*Real.log t) (Set.Icc 1 x) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  exact (continuousAt_inv₀ ht0).continuousWithinAt.mul
    (Real.continuousAt_log ht0).continuousWithinAt

theorem integral_log_inv_one (x : ℝ) (hx : 1 ≤ x) :
    (∫ t in Set.Ioc 1 x, t⁻¹*Real.log t) = (Real.log x)^2/2 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (Real.log t)^2/2) (f' := fun t : ℝ => t⁻¹*Real.log t)
    (a := 1) (b := x) (by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hd := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
      convert hd using 1 <;> (first | rfl | ring))
    ((log_inv_continuousOn_Icc_one x).intervalIntegrable_of_Icc hx)
  rw [intervalIntegral.integral_of_le hx] at hh
  simpa using hh

end MissingLinnik

end

/- MissingLinnik.LogDecayIntegrals -/
section

namespace MissingLinnik

open MeasureTheory

noncomputable def logDecay (β t : ℝ) : ℝ := Real.exp (-β*Real.log t)

theorem logDecay_pos (β t : ℝ) : 0 < logDecay β t := Real.exp_pos _

theorem logDecay_continuousOn (β x : ℝ) : ContinuousOn (logDecay β) (Set.Icc 1 x) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  unfold logDecay
  fun_prop

theorem logDecay_zero_primitive_deriv (β t : ℝ) (hβ : β ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => -logDecay β s/β) (logDecay β t/t) t := by
  have hh := (((Real.hasDerivAt_log ht).const_mul (-β)).exp).neg.div_const β
  convert hh using 1 <;> first | rfl | (unfold logDecay; field_simp <;> (first | rfl | ring))

theorem logDecay_two_primitive_deriv (β t : ℝ) (hβ : β ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => -logDecay β s*((Real.log s)^2/β+2*Real.log s/β^2+2/β^3))
      ((Real.log t)^2*logDecay β t/t) t := by
  have hl := Real.hasDerivAt_log ht
  have he := ((hl.const_mul (-β)).exp).neg
  have hp := ((hl.pow 2).div_const β).add ((hl.const_mul 2).div_const (β^2))
  have hh := he.mul (hp.add_const (2/β^3))
  convert hh using 1 <;> first
  | rfl
  | unfold logDecay
    simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply]
    norm_num
    field_simp <;> (first | rfl | ring)

theorem logDecay_integral_zero (β x : ℝ) (hβ : 0 < β) (hx : 1 ≤ x) :
    (∫ t in Set.Ioc 1 x, logDecay β t/t) ≤ 1/β := by
  have hc : ContinuousOn (fun t : ℝ => logDecay β t/t) (Set.Icc 1 x) := by
    apply (logDecay_continuousOn β x).div continuousOn_id
    intro t ht
    change t ≠ 0
    linarith [ht.1]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 1) (b := x) (fun t ht => logDecay_zero_primitive_deriv β t hβ.ne' (by
      rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]))
    (hc.intervalIntegrable_of_Icc hx)
  rw [intervalIntegral.integral_of_le hx] at hh
  simp only [logDecay,Real.log_one,mul_zero,Real.exp_zero,neg_div,sub_neg_eq_add] at hh
  have hp : 0 ≤ logDecay β x/β := div_nonneg (logDecay_pos β x).le hβ.le
  change 0 ≤ Real.exp (-β*Real.log x)/β at hp
  unfold logDecay
  linarith

theorem logDecay_integral_two (β x : ℝ) (hβ : 0 < β) (hx : 1 ≤ x) :
    (∫ t in Set.Ioc 1 x, (Real.log t)^2*logDecay β t/t) ≤ 2/β^3 := by
  have hc : ContinuousOn (fun t : ℝ => (Real.log t)^2*logDecay β t/t) (Set.Icc 1 x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    unfold logDecay
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 1) (b := x) (fun t ht => logDecay_two_primitive_deriv β t hβ.ne' (by
      rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]))
    (hc.intervalIntegrable_of_Icc hx)
  rw [intervalIntegral.integral_of_le hx] at hh
  have h1 : logDecay β 1 = 1 := by simp [logDecay]
  rw [h1,Real.log_one] at hh
  norm_num at hh
  have hnon : 0 ≤ logDecay β x*((Real.log x)^2/β+2*Real.log x/β^2+2/β^3) := by
    have hl := Real.log_nonneg hx
    positivity [logDecay_pos β x]
  nlinarith only [hh,hnon]

theorem logDecay_boundary_two (β x : ℝ) (hβ : 0 < β) (hx : 1 ≤ x) :
    (Real.log x)^2*logDecay β x ≤ 4/β^2 := by
  let u := β*Real.log x
  have hu : 0 ≤ u := mul_nonneg hβ.le (Real.log_nonneg hx)
  have he : u/2 ≤ Real.exp (u/2) := by linarith [Real.add_one_le_exp (u/2)]
  have hs := (sq_le_sq₀ (show 0≤u/2 by positivity) (Real.exp_pos (u/2)).le).mpr he
  have hexp : Real.exp (u/2)^2 = Real.exp u := by rw [pow_two,← Real.exp_add]; congr 1; ring
  rw [hexp] at hs
  have ht := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-u)).le
  have hcancel : Real.exp u*Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [hcancel] at ht
  apply (le_div_iff₀ (sq_pos_of_pos hβ)).mpr
  dsimp [logDecay,u] at ht ⊢
  have hneg : -(β*Real.log x) = -β*Real.log x := by ring
  rw [hneg] at ht
  nlinarith only [ht]

end MissingLinnik

end

/- MissingLinnik.WeightedDiscrepancy -/
section

namespace MissingLinnik

open Finset MeasureTheory

noncomputable def logSquareOver (t : ℝ) : ℝ := (Real.log t)^2/t
noncomputable def logSquareOverDeriv (t : ℝ) : ℝ := (2*Real.log t-(Real.log t)^2)/t^2

theorem logSquareOver_hasDerivAt (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt logSquareOver (logSquareOverDeriv t) t := by
  have hh := ((Real.hasDerivAt_log ht).pow 2).div (hasDerivAt_id t) ht
  convert hh using 1 <;> first
  | rfl
  | unfold logSquareOverDeriv
    norm_num
    field_simp <;> (first | rfl | ring)

theorem logSquareOverDeriv_continuousOn (x : ℝ) :
    ContinuousOn logSquareOverDeriv (Set.Icc 1 x) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  unfold logSquareOverDeriv
  fun_prop (disch := simp [ht0])

theorem logSquareOverDeriv_abs_bound (t : ℝ) (ht : 1 ≤ t) :
    |logSquareOverDeriv t| ≤ (2*(Real.log t)^2+1)/t^2 := by
  have hl := Real.log_nonneg ht
  have hn : |2*Real.log t-(Real.log t)^2| ≤ 2*(Real.log t)^2+1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (Real.log t-1),sq_nonneg (Real.log t)]
  unfold logSquareOverDeriv
  rw [abs_div,abs_of_nonneg (sq_nonneg t)]
  exact div_le_div_of_nonneg_right hn (sq_nonneg t)

theorem logSquareOver_abel (c : ℕ → ℝ) (hc : c 0 = 0) (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 (Nat.floor x), logSquareOver n*c n) =
      logSquareOver x*(∑ n ∈ Finset.Icc 0 (Nat.floor x), c n)-
      ∫ t in Set.Ioc 1 x, logSquareOverDeriv t*(∑ n ∈ Finset.Icc 0 (Nat.floor t), c n) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 1 x) : deriv logSquareOver t = logSquareOverDeriv t :=
    (logSquareOver_hasDerivAt t (by linarith [ht.1])).deriv
  have hi : IntegrableOn (deriv logSquareOver) (Set.Icc 1 x) := by
    apply (logSquareOverDeriv_continuousOn x).integrableOn_Icc.congr_fun
      (fun t ht => (hd t ht).symm) measurableSet_Icc
  have hh := sum_mul_eq_sub_integral_mul₀ c hc x
    (fun t ht => (logSquareOver_hasDerivAt t (by linarith [ht.1])).differentiableAt) hi
  have he : (∫ t in Set.Ioc 1 x, deriv logSquareOver t*(∑ n ∈ Finset.Icc 0 (Nat.floor t), c n)) =
      ∫ t in Set.Ioc 1 x, logSquareOverDeriv t*(∑ n ∈ Finset.Icc 0 (Nat.floor t), c n) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t (Set.Ioc_subset_Icc_self ht)]
  rwa [he] at hh

theorem weighted_discrepancy_bound (c : ℕ → ℝ) (hc : c 0 = 0)
    (K β : ℝ) (hK : 0 ≤ K) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hcount : ∀ t : ℝ, 1 ≤ t → |∑ n ∈ Finset.Icc 0 (Nat.floor t), c n| ≤ K*t*logDecay β t)
    (x : ℝ) (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 0 (Nat.floor x), logSquareOver n*c n| ≤ 9*K/β^3 := by
  let C := fun t : ℝ => ∑ n ∈ Finset.Icc 0 (Nat.floor t), c n
  let G := fun t : ℝ => K*(2*((Real.log t)^2*logDecay β t/t)+logDecay β t/t)
  have hmajor (t : ℝ) (ht : 1 ≤ t) : |logSquareOverDeriv t*C t| ≤ G t := by
    have ht0 : 0 < t := by linarith
    have hb := mul_le_mul (logSquareOverDeriv_abs_bound t ht) (hcount t ht)
      (abs_nonneg (C t)) (by positivity : 0 ≤ (2*(Real.log t)^2+1)/t^2)
    rw [abs_mul]
    apply hb.trans_eq
    dsimp [G]
    field_simp
  have hi2 : IntegrableOn (fun t : ℝ => (Real.log t)^2*logDecay β t/t) (Set.Ioc 1 x) := by
    have hcont : ContinuousOn (fun t : ℝ => (Real.log t)^2*logDecay β t/t) (Set.Icc 1 x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      unfold logDecay
      fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi0 : IntegrableOn (fun t : ℝ => logDecay β t/t) (Set.Ioc 1 x) := by
    have hcont : ContinuousOn (fun t : ℝ => logDecay β t/t) (Set.Icc 1 x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      unfold logDecay
      fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hG : IntegrableOn G (Set.Ioc 1 x) := ((hi2.const_mul 2).add hi0).const_mul K
  have hfun : IntegrableOn (fun t : ℝ => logSquareOverDeriv t*C t) (Set.Ioc 1 x) := by
    exact (integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0:ℝ)≤1)
      (logSquareOverDeriv_continuousOn x).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have habs : |∫ t in Set.Ioc 1 x, logSquareOverDeriv t*C t| ≤ ∫ t in Set.Ioc 1 x, G t := by
    apply MeasureTheory.abs_integral_le_integral_abs.trans
    exact MeasureTheory.setIntegral_mono_on hfun.abs hG measurableSet_Ioc (fun t ht => hmajor t ht.1.le)
  have hGint : (∫ t in Set.Ioc 1 x, G t) ≤ K*(4/β^3+1/β) := by
    dsimp [G]
    rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_add (hi2.const_mul 2) hi0,
      MeasureTheory.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hK
    have h2 := logDecay_integral_two β x hβ hx
    have h0 := logDecay_integral_zero β x hβ hx
    ring_nf at h2 h0 ⊢
    linarith
  have hboundary : |logSquareOver x*C x| ≤ 4*K/β^2 := by
    have hf : 0 ≤ logSquareOver x := by unfold logSquareOver; positivity
    rw [abs_mul,abs_of_nonneg hf]
    have ht := mul_le_mul_of_nonneg_left (hcount x hx) hf
    have he : logSquareOver x*(K*x*logDecay β x) = K*((Real.log x)^2*logDecay β x) := by
      unfold logSquareOver
      field_simp
    rw [he] at ht
    have hb := mul_le_mul_of_nonneg_left (logDecay_boundary_two β x hβ hx) hK
    dsimp only [C]
    exact ht.trans (by convert hb using 1 <;> (first | rfl | ring))
  have htotal : 4*K/β^2+K*(4/β^3+1/β) ≤ 9*K/β^3 := by
    apply (mul_le_mul_iff_right₀ (show 0<β^3 by positivity)).mp
    field_simp
    have hb2 : β^2 ≤ 1 := by nlinarith
    have ht := mul_nonneg hK (show 0 ≤ 5-4*β-β^2 by nlinarith)
    nlinarith only [ht]
  rw [logSquareOver_abel c hc]
  exact (abs_sub _ _).trans ((add_le_add hboundary (habs.trans hGint)).trans htotal)

end MissingLinnik

end

/- MissingLinnik.RoughCoefficients -/
section

namespace MissingLinnik

open Finset
open scoped Classical

abbrev IsRough (z n : ℕ) : Prop := ∀ p ∈ Nat.primesLE z, ¬p ∣ n

theorem isRough_one (z : ℕ) : IsRough z 1 := by
  intro p hp hdiv
  exact (Nat.mem_primesLE.mp hp).2.ne_one (Nat.dvd_one.mp hdiv)

theorem not_isRough_zero (z : ℕ) (hz : 2 ≤ z) : ¬IsRough z 0 := by
  intro h
  exact h 2 (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩) (dvd_zero _)

theorem isRough_small_iff (z n : ℕ) (hz : 2 ≤ z) (hn : n ≤ z) : IsRough z n ↔ n = 1 := by
  constructor
  · intro h
    by_contra hn1
    by_cases hn0 : n = 0
    · exact not_isRough_zero z hz (hn0 ▸ h)
    have hp := Nat.minFac_prime hn1
    exact h n.minFac (Nat.mem_primesLE.mpr
      ⟨(Nat.minFac_le (Nat.pos_of_ne_zero hn0)).trans hn,hp⟩) (Nat.minFac_dvd n)
  · rintro rfl
    exact isRough_one z

noncomputable def roughResidueCoefficient (q b z n : ℕ) : ℝ :=
  (if IsRough z n ∧ Nat.ModEq q n b then 1 else 0)-
    (if IsRough z n then 1 else 0)/(q.totient:ℝ)

noncomputable def roughResidueCoefficientAboveOne (q b z n : ℕ) : ℝ :=
  roughResidueCoefficient q b z n-(if n=1 then roughResidueCoefficient q b z 1 else 0)

theorem roughResidueCoefficient_one_abs (q b z : ℕ) (hq : 0 < q) :
    |roughResidueCoefficient q b z 1| ≤ 1 := by
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hi : 1/(q.totient:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hφ
  have hi0 : 0 ≤ 1/(q.totient:ℝ) := by positivity
  unfold roughResidueCoefficient
  change |(if IsRough z 1 ∧ Nat.ModEq q 1 b then 1 else 0)-(if IsRough z 1 then 1 else 0)/(q.totient:ℝ)| ≤ 1
  rw [if_pos (isRough_one z)]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem roughResidueCoefficientAboveOne_small (q b z n : ℕ) (hz : 2 ≤ z) (hn : n ≤ z) :
    roughResidueCoefficientAboveOne q b z n = 0 := by
  unfold roughResidueCoefficientAboveOne
  by_cases hn1 : n = 1
  · simp [hn1]
  · have hr : ¬IsRough z n := fun h => hn1 ((isRough_small_iff z n hz hn).mp h)
    simp [roughResidueCoefficient,hr,hn1]

theorem sum_roughResidueCoefficient (N q b z : ℕ) :
    (∑ n ∈ Finset.range N, roughResidueCoefficient q b z n) =
      (roughProgressionCount N q b z:ℝ)-(roughCount N z:ℝ)/q.totient := by
  classical
  unfold roughResidueCoefficient
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  have h1 : (∑ n ∈ Finset.range N, if IsRough z n ∧ Nat.ModEq q n b then (1:ℝ) else 0) =
      (roughProgressionCount N q b z:ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
    unfold roughProgressionCount
    congr 1
    ext n
    simp only [IsRough,Finset.mem_filter]
    tauto
  have h2 : (∑ n ∈ Finset.range N, if IsRough z n then (1:ℝ) else 0) = (roughCount N z:ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,roughCount]
  rw [h1,h2]

theorem sum_roughResidueCoefficientAboveOne (q b z : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 0 (Nat.floor x), roughResidueCoefficientAboveOne q b z n) =
      (roughProgressionCount (Nat.floor x+1) q b z:ℝ)-
      (roughCount (Nat.floor x+1) z:ℝ)/q.totient-roughResidueCoefficient q b z 1 := by
  classical
  rw [← Nat.range_succ_eq_Icc_zero]
  unfold roughResidueCoefficientAboveOne
  rw [Finset.sum_sub_distrib,sum_roughResidueCoefficient]
  have hmem : 1 ∈ Finset.range (Nat.floor x+1) := Finset.mem_range.mpr (by
    have hh : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
    omega)
  simp [hmem]

theorem weighted_rough_coefficient_eq (q b z : ℕ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 0 N, logSquareOver n*roughResidueCoefficientAboveOne q b z n) =
      ∑ n ∈ Finset.Icc 0 N, logSquareOver n*roughResidueCoefficient q b z n := by
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hn1 : n = 1
  · simp [hn1,logSquareOver]
  · simp [roughResidueCoefficientAboveOne,hn1]

end MissingLinnik

end

/- MissingLinnik.ConvolutionSummation -/
section

namespace MissingLinnik

open Finset

def hyperbolaPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N).product (Icc 1 N)).filter (fun a => a.1*a.2 ≤ N)

theorem mem_hyperbolaPairs (N d m : ℕ) :
    (d, m) ∈ hyperbolaPairs N ↔ 0 < d ∧ 0 < m ∧ d * m ≤ N := by
  constructor
  · intro h
    obtain ⟨hmem,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨hd,hm⟩ := Finset.mem_product.mp hmem
    obtain ⟨hd,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hm,_⟩ := Finset.mem_Icc.mp hm
    exact ⟨hd,hm,hp⟩
  · rintro ⟨hd,hm,hp⟩
    have hdN : d≤N := (Nat.le_mul_of_pos_right d hm).trans hp
    have hmN : m≤N := (Nat.le_mul_of_pos_left m hd).trans hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd,hdN⟩,Finset.mem_Icc.mpr ⟨hm,hmN⟩⟩,hp⟩

theorem sum_divisor_pairs (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ a ∈ n.divisorsAntidiagonal, F a.1 a.2) =
      ∑ a ∈ hyperbolaPairs N, F a.1 a.2 := by
  rw [← Finset.sum_sigma (Icc 1 N) (fun n => n.divisorsAntidiagonal)
    (fun a : Σ _ : ℕ, ℕ × ℕ => F a.2.1 a.2.2)]
  apply Finset.sum_bij (fun a _ => a.2)
  · intro a ha
    obtain ⟨hn,ha⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hp,hn0⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    have hd : 0<a.2.1 := Nat.pos_of_ne_zero (by intro he; simp [he] at hp; exact hn0 hp.symm)
    have hm : 0<a.2.2 := Nat.pos_of_ne_zero (by intro he; simp [he] at hp; exact hn0 hp.symm)
    exact (mem_hyperbolaPairs N a.2.1 a.2.2).mpr ⟨hd,hm,hp ▸ (mem_Icc.mp hn).2⟩
  · intro a ha b hb hab
    obtain ⟨_,ha⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_,hb⟩ := Finset.mem_sigma.mp hb
    have hn : a.1=b.1 := by
      rw [← (Nat.mem_divisorsAntidiagonal.mp ha).1,← (Nat.mem_divisorsAntidiagonal.mp hb).1,hab]
    exact Sigma.ext hn (heq_of_eq hab)
  · intro a ha
    obtain ⟨hd,hm,hp⟩ := (mem_hyperbolaPairs N a.1 a.2).mp ha
    refine ⟨⟨a.1*a.2,a⟩,?_,rfl⟩
    exact Finset.mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm,hp⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,(Nat.mul_pos hd hm).ne'⟩⟩
  · intro a ha
    rfl

theorem sum_hyperbolaPairs (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ a ∈ hyperbolaPairs N, F a.1 a.2) = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), F d m := by
  symm
  rw [← Finset.sum_sigma (Icc 1 N) (fun d => Icc 1 (N/d))
    (fun a : Σ _ : ℕ, ℕ => F a.1 a.2)]
  apply Finset.sum_bij (fun a _ => (a.1,a.2))
  · intro a ha
    obtain ⟨hd,hm⟩ := Finset.mem_sigma.mp ha
    exact (mem_hyperbolaPairs N a.1 a.2).mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hm).1,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mp (mem_Icc.mp hm).2⟩
  · intro a ha b hb hab
    have hd := congrArg Prod.fst hab
    have hm := congrArg Prod.snd hab
    exact Sigma.ext hd (heq_of_eq hm)
  · intro a ha
    obtain ⟨hd,hm,hp⟩ := (mem_hyperbolaPairs N a.1 a.2).mp ha
    refine ⟨⟨a.1,a.2⟩,?_,rfl⟩
    exact Finset.mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right _ hm).trans hp⟩,
      mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hp)⟩⟩
  · intro a ha
    rfl

theorem isRough_mul (Y d m : ℕ) : IsRough Y (d*m) ↔ IsRough Y d ∧ IsRough Y m := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd m),
      fun p hp hm => h p hp (dvd_mul_of_dvd_right hm d)⟩
  · rintro ⟨hd,hm⟩ p hp hdiv
    rcases ((Nat.mem_primesLE.mp hp).2.dvd_mul.mp hdiv) with hdv | hmv
    · exact hd p hp hdv
    · exact hm p hp hmv

end MissingLinnik

end

/- MissingLinnik.RoughResidueInverse -/
section

namespace MissingLinnik

theorem isRough_coprime (q Y d : ℕ) (hq : 0<q) (hqY : q≤Y) (hd : IsRough Y d) : d.Coprime q := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpq
  exact hd p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hq hpq).trans hqY,hp⟩) hpd

noncomputable def inverseResidue (q c d : ℕ) : ℕ := ((c:ZMod q)*(d:ZMod q)⁻¹).val

theorem inverseResidue_congruence (q c d m : ℕ) (hq : 0<q) (hd : d.Coprime q) :
    Nat.ModEq q (d*m) c ↔ Nat.ModEq q m (inverseResidue q c d) := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_mul,inverseResidue,ZMod.natCast_zmod_val]
  have hi := ZMod.coe_mul_inv_eq_one d hd
  constructor
  · intro h
    calc
      (m:ZMod q) = ((d:ZMod q)*(d:ZMod q)⁻¹)*m := by rw [hi,one_mul]
      _ = ((d:ZMod q)*m)*(d:ZMod q)⁻¹ := by ring
      _ = (c:ZMod q)*(d:ZMod q)⁻¹ := by rw [h]
  · intro h
    rw [h]
    calc
      (d:ZMod q)*((c:ZMod q)*(d:ZMod q)⁻¹) = (c:ZMod q)*((d:ZMod q)*(d:ZMod q)⁻¹) := by ring
      _ = c := by rw [hi,mul_one]

theorem inverseResidue_coprime (q c d : ℕ) (hq : 0<q) (hc : c.Coprime q) (hd : d.Coprime q) :
    (inverseResidue q c d).Coprime q := by
  letI : NeZero q := ⟨hq.ne'⟩
  apply (ZMod.isUnit_iff_coprime _ _).mp
  simp only [inverseResidue,ZMod.natCast_zmod_val]
  exact ((ZMod.unitOfCoprime c hc).isUnit).mul (by
    have hi := ZMod.coe_mul_inv_eq_one d hd
    exact isUnit_iff_exists_inv.mpr ⟨(d:ZMod q),by simpa [mul_comm] using hi⟩)

end MissingLinnik

end

/- MissingLinnik.RoughWeightedParameters -/
section

namespace MissingLinnik

theorem logDecay_antitone (β t u : ℝ) (hβ : 0 ≤ β) (ht : 0 < t) (htu : t ≤ u) :
    logDecay β u ≤ logDecay β t := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (Real.log_le_log ht htu) (neg_nonpos.mpr hβ)

theorem rough_unit_absorption (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (t : ℝ) (ht : ((q^(170*k):ℕ):ℝ) ≤ t) :
    (q.totient:ℝ)*Real.log ((q^(170*k):ℕ):ℝ) ≤
      t*logDecay (1/(10*Real.log ((q^(170*k):ℕ):ℝ))) t := by
  let Y := q^(170*k)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2 ≤ Y := hq.trans hqY
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (show 0<Y by omega)
  have ht0 : 0 < t := hY0.trans_le ht
  have hlY := log_nat_ge_half Y hY
  have hlY0 : 0 < Real.log (Y:ℝ) := by linarith
  have hlt := Real.log_le_log hY0 ht
  have hlt0 : 0 ≤ Real.log t := by linarith
  have hβ : 1/(10*Real.log (Y:ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0<10*Real.log (Y:ℝ))).mpr
    linarith
  have ha := logarithmic_scale_absorption q k hq hk (q.totient:ℝ)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.totient_le q)
  have hp : (q:ℝ)^(85*k) = Real.exp (Real.log (Y:ℝ)/2) := by
    have he : Real.log (Y:ℝ)/2 = Real.log ((q:ℝ)^(85*k)) := by
      dsimp [Y]
      rw [Nat.cast_pow,Real.log_pow,Real.log_pow]
      push_cast
      ring
    rw [he,Real.exp_log (pow_pos hq0 _)]
  have he : t*logDecay (1/(10*Real.log (Y:ℝ))) t =
      Real.exp ((1-1/(10*Real.log (Y:ℝ)))*Real.log t) := by
    unfold logDecay
    rw [← Real.exp_log ht0,← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  change (q.totient:ℝ)*Real.log (Y:ℝ) ≤ _ at ha ⊢
  rw [he]
  apply ha.trans
  rw [hp]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right hβ hlt0
  nlinarith only [hm,hlt]

theorem rough_weighted_count_bound (q k b : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hb : b.Coprime q) (t : ℝ) (ht : 1 ≤ t) :
    |∑ n ∈ Finset.Icc 0 (Nat.floor t), roughResidueCoefficientAboveOne q b (q^(170*k)) n| ≤
      ((2*roughDiscrepancyConstant+1)/(q.totient*Real.log ((q^(170*k):ℕ):ℝ)))*t*
        logDecay (1/(10*Real.log ((q^(170*k):ℕ):ℝ))) t := by
  let Y := q^(170*k)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2 ≤ Y := hq.trans hqY
  have hlY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hC : 0 ≤ roughDiscrepancyConstant := by
    unfold roughDiscrepancyConstant roughUpperConstant
    positivity
  change |∑ n ∈ Finset.Icc 0 (Nat.floor t), roughResidueCoefficientAboveOne q b Y n| ≤
    ((2*roughDiscrepancyConstant+1)/(q.totient*Real.log Y))*t*logDecay (1/(10*Real.log Y)) t
  by_cases htY : t < Y
  · have hs : (∑ n ∈ Finset.Icc 0 (Nat.floor t), roughResidueCoefficientAboveOne q b Y n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      apply roughResidueCoefficientAboveOne_small q b Y n hY
      have hnt : (n:ℝ) ≤ t := (show (n:ℝ) ≤ Nat.floor t by exact_mod_cast (Finset.mem_Icc.mp hn).2).trans
        (Nat.floor_le (by linarith))
      exact_mod_cast (hnt.trans htY.le)
    rw [hs,abs_zero]
    have hd := (logDecay_pos (1/(10*Real.log (Y:ℝ))) t).le
    positivity
  · have hYt : (Y:ℝ) ≤ t := le_of_not_gt htY
    let N := Nat.floor t+1
    have htN : t ≤ (N:ℝ) := by simpa [N] using (Nat.lt_floor_add_one t).le
    have hNY : Y ≤ N := by exact_mod_cast hYt.trans htN
    have hNt : (N:ℝ) ≤ 2*t := by
      dsimp [N]
      push_cast
      have hf := Nat.floor_le (by linarith : 0≤t)
      linarith
    have hd := uniform_rough_discrepancy N q k b hq hk hb hNY
    have hexp : Real.exp (-Real.log N/(10*Real.log (Y:ℝ))) = logDecay (1/(10*Real.log Y)) N := by
      unfold logDecay
      congr 1
      ring
    change |(roughProgressionCount N q b Y:ℝ)-(roughCount N Y:ℝ)/q.totient| ≤
      roughDiscrepancyConstant*((N:ℝ)/(q.totient*Real.log Y))*Real.exp (-Real.log N/(10*Real.log Y)) at hd
    rw [hexp] at hd
    have hm := logDecay_antitone (1/(10*Real.log (Y:ℝ))) t N (by positivity) (by linarith) htN
    have hprod := mul_le_mul hNt hm (logDecay_pos _ _).le (by linarith : 0≤2*t)
    have hscaled := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ roughDiscrepancyConstant/(q.totient*Real.log (Y:ℝ)) by positivity)
    have hunit := rough_unit_absorption q k hq hk t hYt
    have hunit' : 1 ≤ t*logDecay (1/(10*Real.log (Y:ℝ))) t/(q.totient*Real.log Y) := by
      apply (le_div_iff₀ (by positivity : 0< (q.totient:ℝ)*Real.log Y)).mpr
      simpa only [one_mul] using hunit
    rw [sum_roughResidueCoefficientAboveOne q b Y t ht]
    have habs := (abs_sub ((roughProgressionCount N q b Y:ℝ)-(roughCount N Y:ℝ)/q.totient)
      (roughResidueCoefficient q b Y 1)).trans (add_le_add hd (roughResidueCoefficient_one_abs q b Y (by omega)))
    dsimp only [N] at habs hscaled
    ring_nf at habs hscaled hunit' ⊢
    linarith

theorem weighted_rough_discrepancy (q k b : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hb : b.Coprime q) (x : ℝ) (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 0 (Nat.floor x),
      logSquareOver n*roughResidueCoefficient q b (q^(170*k)) n| ≤
      9000*(2*roughDiscrepancyConstant+1)*(Real.log ((q^(170*k):ℕ):ℝ))^2/q.totient := by
  let Y := q^(170*k)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2 ≤ Y := hq.trans hqY
  have hlY := log_nat_ge_half Y hY
  have hlY0 : 0 < Real.log (Y:ℝ) := by linarith
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hC : 0 ≤ roughDiscrepancyConstant := by
    unfold roughDiscrepancyConstant roughUpperConstant
    positivity
  have hc : roughResidueCoefficientAboveOne q b Y 0 = 0 :=
    roughResidueCoefficientAboveOne_small q b Y 0 hY (Nat.zero_le _)
  have hβ : 0 < 1/(10*Real.log (Y:ℝ)) := by positivity
  have hβ1 : 1/(10*Real.log (Y:ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity : 0<10*Real.log (Y:ℝ))).mpr
    linarith
  have hh := weighted_discrepancy_bound (roughResidueCoefficientAboveOne q b Y) hc
    ((2*roughDiscrepancyConstant+1)/(q.totient*Real.log (Y:ℝ)))
    (1/(10*Real.log (Y:ℝ))) (by positivity) hβ hβ1
    (fun t ht => rough_weighted_count_bound q k b hq hk hb t ht) x hx
  rw [weighted_rough_coefficient_eq] at hh
  apply hh.trans_eq
  change 9*((2*roughDiscrepancyConstant+1)/(q.totient*Real.log (Y:ℝ)))/
    (1/(10*Real.log (Y:ℝ)))^3 = _
  dsimp only [Y]
  field_simp
  <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.RoughWeightedSums -/
section

namespace MissingLinnik

open scoped Classical

noncomputable def roughWeightedClassSum (q b Y : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 0 (Nat.floor x)).filter (fun n => IsRough Y n ∧ Nat.ModEq q n b), logSquareOver n

noncomputable def roughWeightedSum (Y : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 0 (Nat.floor x)).filter (IsRough Y), logSquareOver n

theorem roughWeightedSum_comparison (q k b : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hb : b.Coprime q) (x : ℝ) (hx : 1 ≤ x) :
    |roughWeightedClassSum q b (q^(170*k)) x-roughWeightedSum (q^(170*k)) x/q.totient| ≤
      9000*(2*roughDiscrepancyConstant+1)*(Real.log ((q^(170*k):ℕ):ℝ))^2/q.totient := by
  have he : roughWeightedClassSum q b (q^(170*k)) x-roughWeightedSum (q^(170*k)) x/q.totient =
      ∑ n ∈ Finset.Icc 0 (Nat.floor x), logSquareOver n*roughResidueCoefficient q b (q^(170*k)) n := by
    unfold roughWeightedClassSum roughWeightedSum
    rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    unfold roughResidueCoefficient
    split_ifs <;> (first | rfl | ring)
  rw [he]
  exact weighted_rough_discrepancy q k b hq hk hb x hx

end MissingLinnik

end

/- MissingLinnik.SelbergAverage -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

noncomputable def selbergKernel (n : ℕ) : ℝ :=
  (logWeight vonMangoldt+vonMangoldt*vonMangoldt) n

theorem selbergKernel_div (n : ℕ) : selbergKernel n/(n:ℝ) =
    ∑ a ∈ n.divisorsAntidiagonal, (moebius a.1:ℝ)/(a.1:ℝ)*logSquareOver a.2 := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n) selberg_identity
  change _ = selbergKernel n at he
  rw [← he,ArithmeticFunction.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have hp := (Nat.mem_divisorsAntidiagonal.mp ha).1
  simp only [ArithmeticFunction.intCoe_apply,logWeight_apply,ArithmeticFunction.log_apply,logSquareOver]
  rw [← hp,Nat.cast_mul]
  ring

noncomputable def roughSelbergClassSum (N q c Y : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => IsRough Y n ∧ Nat.ModEq q n c), selbergKernel n/(n:ℝ)

theorem sum_Icc_zero_eq_one {f : ℕ → ℝ} (hf : f 0=0) (N : ℕ) :
    (∑ n ∈ Icc 0 N, f n) = ∑ n ∈ Icc 1 N, f n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hn).2⟩
  · intro n hn hnot
    have hn0 : n=0 := by simp only [mem_Icc] at hn hnot; omega
    simpa [hn0] using hf

theorem roughWeightedClassSum_nat_div (N d q b Y : ℕ) :
    roughWeightedClassSum q b Y ((N:ℝ)/d) =
      ∑ m ∈ Icc 1 (N/d), if IsRough Y m ∧ Nat.ModEq q m b then logSquareOver m else 0 := by
  unfold roughWeightedClassSum
  rw [Nat.floor_div_natCast,Nat.floor_natCast,Finset.sum_filter]
  apply sum_Icc_zero_eq_one
  simp [logSquareOver]

theorem roughSelbergClassSum_convolution (N q c Y : ℕ) (hq : 0<q) (hqY : q≤Y) :
    roughSelbergClassSum N q c Y =
      ∑ d ∈ (Icc 1 N).filter (IsRough Y),
        (moebius d:ℝ)/(d:ℝ)*roughWeightedClassSum q (inverseResidue q c d) Y ((N:ℝ)/d) := by
  let F : ℕ → ℕ → ℝ := fun d m =>
    if IsRough Y (d*m) ∧ Nat.ModEq q (d*m) c then (moebius d:ℝ)/(d:ℝ)*logSquareOver m else 0
  have hfirst : roughSelbergClassSum N q c Y =
      ∑ n ∈ Icc 1 N, ∑ a ∈ n.divisorsAntidiagonal, F a.1 a.2 := by
    unfold roughSelbergClassSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [selbergKernel_div]
    by_cases h : IsRough Y n ∧ Nat.ModEq q n c
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro a ha
      dsimp [F]
      rw [(Nat.mem_divisorsAntidiagonal.mp ha).1,if_pos h]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      dsimp [F]
      rw [(Nat.mem_divisorsAntidiagonal.mp ha).1,if_neg h]
  rw [hfirst,sum_divisor_pairs,sum_hyperbolaPairs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hr : IsRough Y d
  · rw [if_pos hr,roughWeightedClassSum_nat_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hdc := isRough_coprime q Y d hq hqY hr
    dsimp [F]
    simp only [isRough_mul,hr,true_and,inverseResidue_congruence q c d m hq hdc]
    split_ifs <;> simp <;> tauto
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro m hm
    dsimp [F]
    have hnr : ¬IsRough Y (d*m) := fun h => hr ((isRough_mul Y d m).mp h).1
    simp only [hnr,false_and,ite_false]

end MissingLinnik

end

/- MissingLinnik.HarmonicCounting -/
section

namespace MissingLinnik

open Finset MeasureTheory

theorem inv_square_integrableOn_Icc_one (x : ℝ) :
    IntegrableOn (fun t : ℝ => t⁻¹^2) (Set.Icc 1 x) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  exact ((continuousAt_inv₀ ht0).pow 2).continuousWithinAt

theorem harmonic_abel (c : ℕ → ℝ) (hc : c 0 = 0) (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 (Nat.floor x), (n:ℝ)⁻¹*c n) =
      x⁻¹*(∑ n ∈ Finset.Icc 0 (Nat.floor x), c n)+
      ∫ t in Set.Ioc 1 x, t⁻¹^2*(∑ n ∈ Finset.Icc 0 (Nat.floor t), c n) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 1 x) :
      deriv (fun t : ℝ => t⁻¹) t = -(t⁻¹^2) := by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    convert (hasDerivAt_inv ht0).deriv using 1 <;> simp [inv_pow]
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc 1 x) := by
    exact (inv_square_integrableOn_Icc_one x).neg.congr_fun (fun t ht => (hd t ht).symm) measurableSet_Icc
  have hh := sum_mul_eq_sub_integral_mul₀ c hc x
    (f := fun t : ℝ => t⁻¹)
    (fun t ht => (hasDerivAt_inv (by linarith [ht.1])).differentiableAt) hi
  have he : (∫ t in Set.Ioc 1 x, deriv (fun t : ℝ => t⁻¹) t*(∑ n ∈ Finset.Icc 0 (Nat.floor t), c n)) =
      -(∫ t in Set.Ioc 1 x, t⁻¹^2*(∑ n ∈ Finset.Icc 0 (Nat.floor t), c n)) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t (Set.Ioc_subset_Icc_self ht)]
    ring
  rw [he,sub_neg_eq_add] at hh
  exact hh

theorem harmonic_counting_bound (c : ℕ → ℝ) (hc : c 0 = 0)
    (K : ℝ) (hcount : ∀ t : ℝ, 1 ≤ t → (∑ n ∈ Finset.Icc 0 (Nat.floor t), c n) ≤ K*t)
    (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 0 (Nat.floor x), (n:ℝ)⁻¹*c n) ≤ K*(1+Real.log x) := by
  have hi := (integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0:ℝ)≤1)
    (inv_square_integrableOn_Icc_one x)).mono_set Set.Ioc_subset_Icc_self
  have hK : IntegrableOn (fun t : ℝ => K*t⁻¹) (Set.Ioc 1 x) :=
    ((inv_integrableOn_Icc_one x).mono_set Set.Ioc_subset_Icc_self).const_mul K
  have hint := MeasureTheory.setIntegral_mono_on hi hK measurableSet_Ioc (fun t ht => by
    have hm := mul_le_mul_of_nonneg_left (hcount t ht.1.le) (sq_nonneg t⁻¹)
    have ht0 : t ≠ 0 := by linarith [ht.1]
    convert hm using 1 <;> field_simp <;> (first | rfl | ring))
  have he : (∫ t in Set.Ioc 1 x, (t:ℝ)⁻¹) = Real.log x := by
    have hh := integral_inv_of_pos (by norm_num : (0:ℝ)<1) (show 0<x by linarith)
    rw [intervalIntegral.integral_of_le hx] at hh
    simpa using hh
  rw [MeasureTheory.integral_const_mul,he] at hint
  have hb := mul_le_mul_of_nonneg_left (hcount x hx) (inv_nonneg.mpr (by linarith : 0≤x))
  have hxe : x⁻¹*(K*x) = K := by field_simp
  rw [hxe] at hb
  rw [harmonic_abel c hc]
  nlinarith only [hint,hb]

end MissingLinnik

end

/- MissingLinnik.RoughHarmonic -/
section

namespace MissingLinnik

open scoped Classical

noncomputable def roughAboveOne (Y n : ℕ) : ℝ := if IsRough Y n ∧ n ≠ 1 then 1 else 0

theorem roughAboveOne_small (Y n : ℕ) (hY : 2 ≤ Y) (hn : n ≤ Y) : roughAboveOne Y n = 0 := by
  unfold roughAboveOne
  have hn' := isRough_small_iff Y n hY hn
  simp only [hn',and_not_self,ite_false]

theorem roughAboveOne_count (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) (t : ℝ) (ht : 1 ≤ t) :
    (∑ n ∈ Finset.Icc 0 (Nat.floor t), roughAboveOne (q^(170*k)) n) ≤
      (2*roughUpperConstant/Real.log ((q^(170*k):ℕ):ℝ))*t := by
  let Y := q^(170*k)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2 ≤ Y := hq.trans hqY
  have hlY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hC : 0 ≤ roughUpperConstant := by unfold roughUpperConstant; positivity
  by_cases htY : t < Y
  · have hs : (∑ n ∈ Finset.Icc 0 (Nat.floor t), roughAboveOne Y n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      apply roughAboveOne_small Y n hY
      have hnt : (n:ℝ) ≤ t := (show (n:ℝ) ≤ Nat.floor t by exact_mod_cast (Finset.mem_Icc.mp hn).2).trans
        (Nat.floor_le (by linarith))
      exact_mod_cast (hnt.trans htY.le)
    change (∑ n ∈ Finset.Icc 0 (Nat.floor t), roughAboveOne Y n) ≤ _
    rw [hs]
    change 0 ≤ (2*roughUpperConstant/Real.log (Y:ℝ))*t
    positivity
  · let N := Nat.floor t+1
    have htN : t ≤ (N:ℝ) := by simpa [N] using (Nat.lt_floor_add_one t).le
    have hNY : Y ≤ N := by exact_mod_cast (le_of_not_gt htY).trans htN
    have hNt : (N:ℝ) ≤ 2*t := by
      dsimp [N]
      push_cast
      have hf := Nat.floor_le (by linarith : 0≤t)
      linarith
    have hs := rough_progression_upper_power N q k 1 0 hq hk (by omega) (by omega) (by simp) hNY
    rw [roughProgressionCount_one] at hs
    simp only [Nat.totient_one,Nat.cast_one,one_mul] at hs
    change (roughCount N Y:ℝ) ≤ roughUpperConstant*(N:ℝ)/Real.log Y at hs
    have hsum : (∑ n ∈ Finset.Icc 0 (Nat.floor t), roughAboveOne Y n) ≤ (roughCount N Y:ℝ) := by
      rw [← Nat.range_succ_eq_Icc_zero]
      change (∑ n ∈ Finset.range N, roughAboveOne Y n) ≤ _
      have he : (roughCount N Y:ℝ) = ∑ n ∈ Finset.range N, if IsRough Y n then (1:ℝ) else 0 := by
        rw [← Finset.sum_filter]
        simp only [roughCount,Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [he]
      apply Finset.sum_le_sum
      intro n hn
      unfold roughAboveOne
      split_ifs <;> norm_num at * <;> tauto
    have hm := mul_le_mul_of_nonneg_left hNt (show 0≤roughUpperConstant/Real.log (Y:ℝ) by positivity)
    change (∑ n ∈ Finset.Icc 0 (Nat.floor t), roughAboveOne Y n) ≤ (2*roughUpperConstant/Real.log (Y:ℝ))*t
    calc
      _ ≤ roughUpperConstant*(N:ℝ)/Real.log Y := hsum.trans hs
      _ ≤ _ := by convert hm using 1 <;> (first | rfl | ring)

theorem rough_harmonic_bound (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) (x : ℝ)
    (hx : ((q^(170*k):ℕ):ℝ) ≤ x) :
    (∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (IsRough (q^(170*k))), (n:ℝ)⁻¹) ≤
      (1+6*roughUpperConstant)*Real.log x/Real.log ((q^(170*k):ℕ):ℝ) := by
  let Y := q^(170*k)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2 ≤ Y := hq.trans hqY
  have hY1 : (1:ℝ) ≤ Y := by exact_mod_cast (show 1≤Y by omega)
  have hx1 : 1 ≤ x := hY1.trans hx
  have hlY := log_nat_ge_half Y hY
  have hlY0 : 0 < Real.log (Y:ℝ) := by linarith
  have hlx := Real.log_le_log (by linarith : (0:ℝ)<Y) hx
  have hC : 0 ≤ roughUpperConstant := by unfold roughUpperConstant; positivity
  have hh := harmonic_counting_bound (roughAboveOne Y)
    (roughAboveOne_small Y 0 hY (Nat.zero_le _)) (2*roughUpperConstant/Real.log (Y:ℝ))
    (fun t ht => roughAboveOne_count q k hq hk t ht) x hx1
  have he : (∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (IsRough Y), (n:ℝ)⁻¹) =
      1+∑ n ∈ Finset.Icc 0 (Nat.floor x), (n:ℝ)⁻¹*roughAboveOne Y n := by
    rw [Finset.sum_filter]
    have hfloor : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx1)
    rw [← Finset.add_sum_erase (Finset.Icc 1 (Nat.floor x))
      (fun n : ℕ => if IsRough Y n then (n:ℝ)⁻¹ else 0)
      (Finset.mem_Icc.mpr ⟨le_rfl,hfloor⟩),← Finset.sdiff_singleton_eq_erase]
    simp only [Nat.cast_one,inv_one]
    rw [if_pos (isRough_one Y)]
    congr 1
    apply Finset.sum_subset_zero_on_sdiff
    · intro n hn
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).2⟩
    · intro n hn'
      obtain ⟨hn,hnot⟩ := Finset.mem_sdiff.mp hn'
      have hn' : n=0 ∨ n=1 := by
        simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_singleton] at hnot hn
        omega
      rcases hn' with rfl | rfl <;> simp [roughAboveOne]
    · intro n hn
      have hn1 : n≠1 := by simpa using (Finset.mem_sdiff.mp hn).2
      simp [roughAboveOne,hn1]
  change (∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (IsRough Y), (n:ℝ)⁻¹) ≤ _
  rw [he]
  apply (add_le_add_right hh 1).trans
  change 1+(2*roughUpperConstant/Real.log (Y:ℝ))*(1+Real.log x) ≤
    (1+6*roughUpperConstant)*Real.log x/Real.log (Y:ℝ)
  apply (le_div_iff₀ hlY0).mpr
  field_simp
  have hm := mul_nonneg hC (show 0≤2*Real.log x-1 by linarith)
  nlinarith only [hm,hlx]

end MissingLinnik

end

/- MissingLinnik.MobiusComparison -/
section

namespace MissingLinnik

open scoped Classical

noncomputable def symmetryComparisonConstant : ℝ :=
  9000*(2*roughDiscrepancyConstant+1)*(1+6*roughUpperConstant)

theorem mobius_rough_comparison (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (b : ℕ → ℕ) (hb : ∀ d, IsRough (q^(170*k)) d → (b d).Coprime q)
    (x : ℝ) (hx : ((q^(170*k):ℕ):ℝ) ≤ x) :
    |∑ d ∈ (Finset.Icc 1 (Nat.floor x)).filter (IsRough (q^(170*k))),
      (ArithmeticFunction.moebius d:ℝ)/(d:ℝ)*
      (roughWeightedClassSum q (b d) (q^(170*k)) (x/d)-roughWeightedSum (q^(170*k)) (x/d)/q.totient)| ≤
      symmetryComparisonConstant*Real.log ((q^(170*k):ℕ):ℝ)*Real.log x/q.totient := by
  let Y := q^(170*k)
  let E := 9000*(2*roughDiscrepancyConstant+1)*(Real.log (Y:ℝ))^2/q.totient
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hlY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hC : 0 ≤ roughDiscrepancyConstant := by
    unfold roughDiscrepancyConstant roughUpperConstant
    positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  calc
    _ ≤ ∑ d ∈ (Finset.Icc 1 (Nat.floor x)).filter (IsRough Y),
      |(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)*
      (roughWeightedClassSum q (b d) Y (x/d)-roughWeightedSum Y (x/d)/q.totient)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.Icc 1 (Nat.floor x)).filter (IsRough Y), E*(d:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd,hrough⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1,hdx⟩ := Finset.mem_Icc.mp hd
      have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
      have hx0 : 0≤x := (Nat.cast_nonneg Y).trans hx
      have hdxR : (d:ℝ) ≤ x := (show (d:ℝ)≤Nat.floor x by exact_mod_cast hdx).trans (Nat.floor_le hx0)
      have hxdiv : 1≤x/(d:ℝ) := (le_div_iff₀ hd0).mpr (by simpa using hdxR)
      have herror := roughWeightedSum_comparison q k (b d) hq hk (hb d hrough) (x/d) hxdiv
      have hμ : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hw : |(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)| ≤ (d:ℝ)⁻¹ := by
        rw [abs_div,abs_of_pos hd0]
        simpa only [one_div] using div_le_div_of_nonneg_right hμ hd0.le
      rw [abs_mul]
      have hm := mul_le_mul hw herror (abs_nonneg _) (inv_nonneg.mpr hd0.le)
      change _ ≤ (d:ℝ)⁻¹*E at hm
      exact hm.trans_eq (mul_comm _ _)
    _ = E*∑ d ∈ (Finset.Icc 1 (Nat.floor x)).filter (IsRough Y), (d:ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ E*((1+6*roughUpperConstant)*Real.log x/Real.log (Y:ℝ)) :=
      mul_le_mul_of_nonneg_left (rough_harmonic_bound q k hq hk x hx) hE
    _ = _ := by
      dsimp [E,symmetryComparisonConstant]
      change 9000*(2*roughDiscrepancyConstant+1)*(Real.log (Y:ℝ))^2/q.totient*
        ((1+6*roughUpperConstant)*Real.log x/Real.log (Y:ℝ)) = _
      field_simp
      <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.ExplicitSieveConstants -/
section

namespace MissingLinnik

theorem exp_nat_le_three_pow (n : ℕ) : Real.exp n ≤ (3:ℝ)^n := by
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n
  simpa only [← Real.exp_nat_mul,mul_one] using hh

theorem roughUpperConstant_le : roughUpperConstant ≤ (10:ℝ)^12 := by
  have hh := exp_nat_le_three_pow 15
  norm_num at hh
  unfold roughUpperConstant
  norm_num
  linarith

theorem roughDiscrepancyConstant_le : roughDiscrepancyConstant ≤ (10:ℝ)^22 := by
  have h15 := roughUpperConstant_le
  have h1 := exp_nat_le_three_pow 1
  have h17 := exp_nat_le_three_pow 17
  have h32 := exp_nat_le_three_pow 32
  norm_num at h1 h17 h32 h15
  have hleft := mul_le_mul (show 32*Real.exp 32+2 ≤ 32*1853020188851841+2 by linarith) h1
    (Real.exp_pos 1).le (by norm_num : (0:ℝ)≤32*1853020188851841+2)
  have hright := mul_le_mul (show 2*roughUpperConstant ≤ (2:ℝ)*1000000000000 by linarith) h17
    (Real.exp_pos 17).le (by norm_num : (0:ℝ)≤2*1000000000000)
  unfold roughDiscrepancyConstant
  norm_num at hleft hright ⊢
  linarith

theorem symmetryComparisonConstant_le : symmetryComparisonConstant ≤ (10:ℝ)^40 := by
  have hC := roughDiscrepancyConstant_le
  have hU := roughUpperConstant_le
  have hU0 : 0 ≤ roughUpperConstant := by unfold roughUpperConstant; positivity
  have hm := mul_le_mul (show 9000*(2*roughDiscrepancyConstant+1) ≤ 9000*(2*(10:ℝ)^22+1) by linarith)
    (show 1+6*roughUpperConstant ≤ 1+6*(10:ℝ)^12 by linarith)
    (show 0≤1+6*roughUpperConstant by positivity) (by positivity : 0≤9000*(2*(10:ℝ)^22+1))
  unfold symmetryComparisonConstant
  exact hm.trans (by norm_num)

end MissingLinnik

end

/- MissingLinnik.SelbergComparison -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

theorem roughWeightedClassSum_mod_one (b Y : ℕ) (x : ℝ) :
    roughWeightedClassSum 1 b Y x = roughWeightedSum Y x := by
  unfold roughWeightedClassSum roughWeightedSum
  congr 1
  ext n
  simp only [Finset.mem_filter,Nat.ModEq,Nat.mod_one,and_true]

theorem selberg_rough_comparison (N q k c : ℕ) (hq : 2≤q) (hk : 1≤k)
    (hc : c.Coprime q) (hN : q^(170*k) ≤ N) :
    |roughSelbergClassSum N q c (q^(170*k))-
      roughSelbergClassSum N 1 0 (q^(170*k))/q.totient| ≤
      (10:ℝ)^40*Real.log ((q^(170*k):ℕ):ℝ)*Real.log N/q.totient := by
  let Y := q^(170*k)
  have hqY : q ≤ Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 1≤Y := (show 1≤q by omega).trans hqY
  have he : roughSelbergClassSum N q c Y-roughSelbergClassSum N 1 0 Y/q.totient =
      ∑ d ∈ (Icc 1 N).filter (IsRough Y), (moebius d:ℝ)/(d:ℝ)*
        (roughWeightedClassSum q (inverseResidue q c d) Y ((N:ℝ)/d)-roughWeightedSum Y ((N:ℝ)/d)/q.totient) := by
    rw [roughSelbergClassSum_convolution N q c Y (by omega) hqY,
      roughSelbergClassSum_convolution N 1 0 Y (by omega) hY]
    simp_rw [roughWeightedClassSum_mod_one]
    rw [Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  change |roughSelbergClassSum N q c Y-roughSelbergClassSum N 1 0 Y/q.totient| ≤ _
  rw [he]
  have hb (d : ℕ) (hd : IsRough Y d) : (inverseResidue q c d).Coprime q :=
    inverseResidue_coprime q c d (by omega) hc (isRough_coprime q Y d (by omega) hqY hd)
  have hh := mobius_rough_comparison q k hq hk (inverseResidue q c) hb (N:ℝ) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at hh
  apply hh.trans
  have hlY : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have hlN : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hY.trans hN)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right symmetryComparisonConstant_le hlY) hlN
  exact div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)

end MissingLinnik

end

/- MissingLinnik.RoughMangoldtMass -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

noncomputable def roughMangoldtCoefficient (Y n : ℕ) : ℝ :=
  if IsRough Y n then vonMangoldt n/(n:ℝ) else 0

noncomputable def roughMangoldtMass (Y : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 (Nat.floor x), roughMangoldtCoefficient Y n

theorem roughMangoldtCoefficient_nonneg (Y n : ℕ) : 0≤roughMangoldtCoefficient Y n := by
  unfold roughMangoldtCoefficient
  split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]

theorem roughMangoldtCoefficient_zero (Y : ℕ) : roughMangoldtCoefficient Y 0=0 := by
  simp [roughMangoldtCoefficient]

theorem nonrough_mangoldt_bound (Y N : ℕ) (hY : 2≤Y) :
    (∑ n ∈ Icc 1 N, if IsRough Y n then 0 else vonMangoldt n/(n:ℝ)) ≤ Real.log Y+150 := by
  have hpoint (n : ℕ) : (if IsRough Y n then (0:ℝ) else vonMangoldt n/(n:ℝ)) ≤
      (if n∈Nat.primesLE Y then Real.log n/(n:ℝ) else 0)+properPrimePowerWeight n/(n:ℝ) := by
    by_cases hp : n.Prime
    · by_cases hn : n≤Y
      · have hmem := Nat.mem_primesLE.mpr ⟨hn,hp⟩
        simp only [hmem,ite_true,properPrimePowerWeight,hp,div_zero,zero_div,add_zero]
        split_ifs
        · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)
        · rw [vonMangoldt_apply_prime hp]
      · have hr : IsRough Y n := by
          intro p hpm hdiv
          have hpn : p=n := (hp.eq_one_or_self_of_dvd p hdiv).resolve_left (Nat.mem_primesLE.mp hpm).2.ne_one
          exact hn (hpn ▸ (Nat.mem_primesLE.mp hpm).1)
        rw [if_pos hr]
        have hpp := properPrimePowerWeight_nonneg n
        split_ifs <;> positivity
    · simp only [properPrimePowerWeight,hp,ite_false]
      have hmem : n∉Nat.primesLE Y := fun h => hp (Nat.mem_primesLE.mp h).2
      rw [if_neg hmem,zero_add]
      split_ifs <;> first | exact le_rfl | positivity [vonMangoldt_nonneg (n := n)]
  have hsum := Finset.sum_le_sum (fun n (_ : n∈Icc 1 N) => hpoint n)
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at hsum
  have hprime : (∑ n ∈ (Icc 1 N).filter (fun n => n∈Nat.primesLE Y), Real.log n/(n:ℝ)) ≤
      ∑ n ∈ Nat.primesLE Y, Real.log n/(n:ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
    · intro n hn _
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hn).2.one_le)) (Nat.cast_nonneg _)
  have hpp := proper_prime_power_mass_le N
  have hset : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  rw [hset] at hsum
  rw [hset] at hprime
  have hm := (abs_le.mp (prime_weighted_mertens Y (by omega))).2
  rw [hset]
  linarith

theorem rough_mangoldt_mertens (Y : ℕ) (hY : 2≤Y) (x : ℝ) (hx : 1≤x) :
    |roughMangoldtMass Y x-Real.log x| ≤ Real.log Y+157 := by
  have hN : 1≤Nat.floor x := Nat.le_floor (by simpa using hx)
  have hm := abs_le.mp (mangoldt_weighted_mertens (Nat.floor x) hN)
  have hg := log_floor_gap x hx
  have he : roughMangoldtMass Y x+
      (∑ n ∈ Icc 1 (Nat.floor x), if IsRough Y n then 0 else vonMangoldt n/(n:ℝ)) =
      ∑ n ∈ Ioc 0 (Nat.floor x), vonMangoldt n/(n:ℝ) := by
    unfold roughMangoldtMass
    rw [sum_Icc_zero_eq_one (roughMangoldtCoefficient_zero Y),← Finset.sum_add_distrib]
    have hset : Icc 1 (Nat.floor x) = Ioc 0 (Nat.floor x) := by ext n; simp only [mem_Icc,mem_Ioc]; omega
    rw [hset]
    apply Finset.sum_congr rfl
    intro n hn
    unfold roughMangoldtCoefficient
    split_ifs <;> (first | rfl | ring)
  have hn := nonrough_mangoldt_bound Y (Nat.floor x) hY
  have hn0 : 0≤(∑ n ∈ Icc 1 (Nat.floor x), if IsRough Y n then (0:ℝ) else vonMangoldt n/(n:ℝ)) := by
    apply Finset.sum_nonneg
    intro n hn
    split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  have hlY : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤Y by omega))
  apply abs_le.mpr
  constructor <;> linarith

end MissingLinnik

end

/- MissingLinnik.AbstractMertens -/
section

namespace MissingLinnik

open Finset MeasureTheory

noncomputable def coefficientMass (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Icc 0 (Nat.floor x), c n
noncomputable def coefficientLogMoment (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 (Nat.floor x), Real.log n*c n
noncomputable def coefficientPairMass (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 (Nat.floor x), c n*coefficientMass c (x/n)

theorem coefficientLogMoment_identity (c : ℕ → ℝ) (hc : c 0=0) (x : ℝ) :
    coefficientLogMoment c x = Real.log x*coefficientMass c x-
      ∫ t in Set.Ioc 1 x, t⁻¹*coefficientMass c t := by
  have hh := sum_mul_eq_sub_integral_mul₀ c hc x (f := Real.log)
    (fun t ht => Real.differentiableAt_log (by linarith [ht.1]))
    (by simpa only [Real.deriv_log'] using inv_integrableOn_Icc_one x)
  simpa only [coefficientLogMoment,coefficientMass,Real.deriv_log] using hh

theorem coefficientMass_integral_error (c : ℕ → ℝ) (K : ℝ)
    (hmertens : ∀ t : ℝ, 1≤t → |coefficientMass c t-Real.log t|≤K)
    (x : ℝ) (hx : 1≤x) :
    |(∫ t in Set.Ioc 1 x, t⁻¹*coefficientMass c t)-(Real.log x)^2/2| ≤ K*Real.log x := by
  have hi := (inv_integrableOn_Icc_one x).mono_set Set.Ioc_subset_Icc_self
  have hl : IntegrableOn (fun t : ℝ => t⁻¹*Real.log t) (Set.Ioc 1 x) :=
    (log_inv_continuousOn_Icc_one x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hm : IntegrableOn (fun t : ℝ => t⁻¹*coefficientMass c t) (Set.Ioc 1 x) :=
    (integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0:ℝ)≤1)
      (inv_integrableOn_Icc_one x)).mono_set Set.Ioc_subset_Icc_self
  have hconst := hi.const_mul K
  have hlo := MeasureTheory.setIntegral_mono_on (hl.sub hconst) hm measurableSet_Ioc
    (fun t ht => by
      have herr := (abs_le.mp (hmertens t ht.1.le)).1
      have hh := mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr (by linarith [ht.1] : 0≤t))
      dsimp
      nlinarith only [hh])
  have hhi := MeasureTheory.setIntegral_mono_on hm (hl.add hconst) measurableSet_Ioc
    (fun t ht => by
      have herr := (abs_le.mp (hmertens t ht.1.le)).2
      have hh := mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr (by linarith [ht.1] : 0≤t))
      dsimp
      nlinarith only [hh])
  have he : (∫ t in Set.Ioc 1 x, (t:ℝ)⁻¹) = Real.log x := by
    have hh := integral_inv_of_pos (by norm_num : (0:ℝ)<1) (show 0<x by linarith)
    rw [intervalIntegral.integral_of_le hx] at hh
    simpa using hh
  simp only [Pi.sub_apply,Pi.add_apply] at hlo hhi
  rw [MeasureTheory.integral_sub hl hconst,MeasureTheory.integral_const_mul,he,integral_log_inv_one x hx] at hlo
  rw [MeasureTheory.integral_add hl hconst,MeasureTheory.integral_const_mul,he,integral_log_inv_one x hx] at hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem coefficientLogMoment_estimate (c : ℕ → ℝ) (hc : c 0=0) (K : ℝ)
    (hmertens : ∀ t : ℝ, 1≤t → |coefficientMass c t-Real.log t|≤K)
    (x : ℝ) (hx : 1≤x) :
    |coefficientLogMoment c x-(Real.log x)^2/2|≤2*K*Real.log x := by
  have hm := mul_le_mul_of_nonneg_left (hmertens x hx) (Real.log_nonneg hx)
  have hi := coefficientMass_integral_error c K hmertens x hx
  rw [coefficientLogMoment_identity c hc]
  have he : Real.log x*coefficientMass c x-(∫ t in Set.Ioc 1 x, t⁻¹*coefficientMass c t)-(Real.log x)^2/2 =
      Real.log x*(coefficientMass c x-Real.log x)-
        ((∫ t in Set.Ioc 1 x, t⁻¹*coefficientMass c t)-(Real.log x)^2/2) := by ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (Real.log_nonneg hx)]
  linarith

theorem coefficientPairMass_linearization (c : ℕ → ℝ) (hc : c 0=0)
    (hcn : ∀ n, 0≤c n) (K : ℝ)
    (hmertens : ∀ t : ℝ, 1≤t → |coefficientMass c t-Real.log t|≤K)
    (x : ℝ) (hx : 1≤x) :
    |coefficientPairMass c x-(Real.log x*coefficientMass c x-coefficientLogMoment c x)| ≤ K*coefficientMass c x := by
  have he : Real.log x*coefficientMass c x-coefficientLogMoment c x =
      ∑ n ∈ Icc 1 (Nat.floor x), c n*Real.log (x/n) := by
    unfold coefficientMass coefficientLogMoment
    rw [sum_Icc_zero_eq_one hc,sum_Icc_zero_eq_one (f := fun n : ℕ => Real.log n*c n) (by simp),
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by have := (mem_Icc.mp hn).1; omega)
    rw [Real.log_div (by linarith : x≠0) hn0]
    ring
  rw [he,coefficientPairMass,← Finset.sum_sub_distrib]
  have hsum := Finset.abs_sum_le_sum_abs
    (fun n => c n*coefficientMass c (x/n)-c n*Real.log (x/n)) (Icc 1 (Nat.floor x))
  apply hsum.trans
  unfold coefficientMass
  rw [sum_Icc_zero_eq_one hc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (mem_Icc.mp hn).1
  have hnx : (n:ℝ)≤x := (show (n:ℝ)≤Nat.floor x by exact_mod_cast (mem_Icc.mp hn).2).trans
    (Nat.floor_le (by linarith))
  have hm := mul_le_mul_of_nonneg_left (hmertens (x/n) ((le_div_iff₀ hn0).mpr (by simpa))) (hcn n)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hcn n)]
  exact hm.trans_eq (mul_comm _ _)

theorem coefficient_two_symmetry (c : ℕ → ℝ) (hc : c 0=0)
    (hcn : ∀ n, 0≤c n) (K : ℝ) (hK : 0≤K)
    (hmertens : ∀ t : ℝ, 1≤t → |coefficientMass c t-Real.log t|≤K)
    (x : ℝ) (hx : 1≤x) :
    |coefficientLogMoment c x+coefficientPairMass c x-(Real.log x)^2| ≤ 2*K*Real.log x+K^2 := by
  have hp := coefficientPairMass_linearization c hc hcn K hmertens x hx
  have hm := mul_le_mul_of_nonneg_left (hmertens x hx) (Real.log_nonneg hx)
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hmertens x hx)).2 hK
  have he : coefficientLogMoment c x+coefficientPairMass c x-(Real.log x)^2 =
      (coefficientPairMass c x-(Real.log x*coefficientMass c x-coefficientLogMoment c x))+
      Real.log x*(coefficientMass c x-Real.log x) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Real.log_nonneg hx)]
  nlinarith only [hp,hm,hu]

end MissingLinnik

end

/- MissingLinnik.GlobalRoughSymmetry -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

theorem roughMangoldtCoefficient_mul (Y d m : ℕ) :
    roughMangoldtCoefficient Y d*roughMangoldtCoefficient Y m =
      if IsRough Y (d*m) then vonMangoldt d*vonMangoldt m/((d*m:ℕ):ℝ) else 0 := by
  unfold roughMangoldtCoefficient
  simp only [isRough_mul,Nat.cast_mul]
  split_ifs <;> try ring
  all_goals tauto

theorem selbergKernel_rough_expansion (Y n : ℕ) :
    (if IsRough Y n then selbergKernel n/(n:ℝ) else 0) =
      Real.log n*roughMangoldtCoefficient Y n+
        ∑ a ∈ n.divisorsAntidiagonal, roughMangoldtCoefficient Y a.1*roughMangoldtCoefficient Y a.2 := by
  have hs : (∑ a ∈ n.divisorsAntidiagonal, roughMangoldtCoefficient Y a.1*roughMangoldtCoefficient Y a.2) =
      if IsRough Y n then (∑ a ∈ n.divisorsAntidiagonal, vonMangoldt a.1*vonMangoldt a.2)/(n:ℝ) else 0 := by
    by_cases hr : IsRough Y n
    · rw [if_pos hr,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a ha
      rw [roughMangoldtCoefficient_mul,(Nat.mem_divisorsAntidiagonal.mp ha).1,if_pos hr]
    · rw [if_neg hr]
      apply Finset.sum_eq_zero
      intro a ha
      rw [roughMangoldtCoefficient_mul,(Nat.mem_divisorsAntidiagonal.mp ha).1,if_neg hr]
  rw [hs]
  unfold selbergKernel roughMangoldtCoefficient
  simp only [ArithmeticFunction.add_apply,logWeight_apply,ArithmeticFunction.mul_apply]
  split_ifs <;> (first | rfl | ring)

theorem global_rough_selberg_identity (N Y : ℕ) :
    roughSelbergClassSum N 1 0 Y =
      coefficientLogMoment (roughMangoldtCoefficient Y) N+coefficientPairMass (roughMangoldtCoefficient Y) N := by
  have he : roughSelbergClassSum N 1 0 Y =
      (∑ n ∈ Icc 1 N, Real.log n*roughMangoldtCoefficient Y n)+
        ∑ n ∈ Icc 1 N, ∑ a ∈ n.divisorsAntidiagonal, roughMangoldtCoefficient Y a.1*roughMangoldtCoefficient Y a.2 := by
    unfold roughSelbergClassSum
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Nat.ModEq,Nat.mod_one,and_true]
    exact selbergKernel_rough_expansion Y n
  rw [he,sum_divisor_pairs N (fun d m => roughMangoldtCoefficient Y d*roughMangoldtCoefficient Y m),
    sum_hyperbolaPairs N (fun d m => roughMangoldtCoefficient Y d*roughMangoldtCoefficient Y m)]
  unfold coefficientLogMoment coefficientPairMass coefficientMass
  rw [Nat.floor_natCast,sum_Icc_zero_eq_one (f := fun n : ℕ => Real.log n*roughMangoldtCoefficient Y n) (by simp)]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.floor_div_natCast,Nat.floor_natCast,sum_Icc_zero_eq_one (roughMangoldtCoefficient_zero Y),Finset.mul_sum]

theorem global_rough_selberg_estimate (N Y : ℕ) (hY : 2≤Y) (hN : Y≤N) :
    |roughSelbergClassSum N 1 0 Y-(Real.log N)^2| ≤ 100000*Real.log Y*Real.log N := by
  have hh := coefficient_two_symmetry (roughMangoldtCoefficient Y) (roughMangoldtCoefficient_zero Y)
    (roughMangoldtCoefficient_nonneg Y) (Real.log Y+157)
    (by have := log_nat_ge_half Y hY; linarith)
    (fun t ht => rough_mangoldt_mertens Y hY t ht) N
    (by exact_mod_cast (show 1≤N by omega))
  rw [← global_rough_selberg_identity] at hh
  apply hh.trans
  have hlY := log_nat_ge_half Y hY
  have hlN := Real.log_le_log (by exact_mod_cast (show 0<Y by omega) : (0:ℝ)<Y)
    (show (Y:ℝ)≤N by exact_mod_cast hN)
  have hK : Real.log (Y:ℝ)+157 ≤ 315*Real.log Y := by linarith
  have hK0 : 0≤Real.log (Y:ℝ)+157 := by linarith
  have hs := mul_le_mul hK hK hK0 (by linarith : 0≤315*Real.log (Y:ℝ))
  have hprod := mul_le_mul_of_nonneg_left hlN (by linarith : 0≤Real.log (Y:ℝ))
  have hlin := mul_le_mul_of_nonneg_right hK (by linarith : 0≤Real.log (N:ℝ))
  nlinarith only [hs,hprod,hlin]

theorem rough_selberg_two (N q k c : ℕ) (hq : 2≤q) (hk : 1≤k)
    (hc : c.Coprime q) (hN : q^(170*k)≤N) :
    |roughSelbergClassSum N q c (q^(170*k))-(Real.log N)^2/q.totient| ≤
      (10:ℝ)^41*Real.log ((q^(170*k):ℕ):ℝ)*Real.log N/q.totient := by
  let Y := q^(170*k)
  have hqY : q≤Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2≤Y := hq.trans hqY
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hcompare := selberg_rough_comparison N q k c hq hk hc hN
  have hglobal := div_le_div_of_nonneg_right (global_rough_selberg_estimate N Y hY hN) hφ.le
  have he : roughSelbergClassSum N q c Y-(Real.log N)^2/q.totient =
      (roughSelbergClassSum N q c Y-roughSelbergClassSum N 1 0 Y/q.totient)+
      (roughSelbergClassSum N 1 0 Y-(Real.log N)^2)/q.totient := by ring
  change |roughSelbergClassSum N q c Y-(Real.log N)^2/q.totient| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos hφ]
  apply (add_le_add hcompare hglobal).trans
  have hp : 0≤Real.log (Y:ℝ)*Real.log N/q.totient := by
    apply div_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤Y by omega)))
      (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega)))) hφ.le
  have hh := mul_le_mul_of_nonneg_right (show (10:ℝ)^40+100000≤(10:ℝ)^41 by norm_num) hp
  convert hh using 1 <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.RealRoughSymmetry -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

noncomputable def roughQ (q c Y : ℕ) (x : ℝ) : ℝ := roughSelbergClassSum (Nat.floor x) q c Y

theorem selbergKernel_one : selbergKernel 1=0 := by
  simp [selbergKernel,logWeight_apply,ArithmeticFunction.mul_apply]

theorem roughQ_small (q c Y : ℕ) (hY : 2≤Y) (x : ℝ) (hx : x≤Y) : roughQ q c Y x=0 := by
  unfold roughQ roughSelbergClassSum
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hn,hr,_⟩ := Finset.mem_filter.mp hn
  have hnY : n≤Y := by
    have hnf := (Finset.mem_Icc.mp hn).2
    by_cases hx0 : 0≤x
    · exact_mod_cast (show (n:ℝ)≤Y from
        (show (n:ℝ)≤Nat.floor x by exact_mod_cast hnf).trans ((Nat.floor_le hx0).trans hx))
    · have hf : Nat.floor x=0 := Nat.floor_of_nonpos (le_of_not_ge hx0)
      omega
  have hn1 := (isRough_small_iff Y n hY hnY).mp hr
  simp [hn1,selbergKernel_one]

theorem rough_two_real (q k c : ℕ) (hq : 2≤q) (hk : 1≤k) (hc : c.Coprime q)
    (x : ℝ) (hx : 1≤x) :
    |roughQ q c (q^(170*k)) x-(Real.log x)^2/q.totient| ≤
      (10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*Real.log x/q.totient := by
  let Y := q^(170*k)
  have hqY : q≤Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2≤Y := hq.trans hqY
  have hlY := log_nat_ge_half Y hY
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hlx := Real.log_nonneg hx
  change |roughQ q c Y x-(Real.log x)^2/q.totient| ≤ (10:ℝ)^42*Real.log Y*Real.log x/q.totient
  by_cases hxY : x≤Y
  · rw [roughQ_small q c Y hY x hxY,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ hφ.le
    have hl := Real.log_le_log (by linarith : 0<x) hxY
    have hm := mul_le_mul_of_nonneg_right hl hlx
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ)≤10^42 by norm_num)
      (show 0≤Real.log (Y:ℝ)*Real.log x by positivity)
    nlinarith only [hm,hh]
  · have hNY : Y≤Nat.floor x := Nat.le_floor (le_of_not_ge hxY)
    have hh := rough_selberg_two (Nat.floor x) q k c hq hk hc hNY
    have hg := log_floor_gap x hx
    have hlN : 0≤Real.log (Nat.floor x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤Nat.floor x by omega))
    have hgap : |(Real.log (Nat.floor x:ℝ))^2-(Real.log x)^2|≤2*Real.log x := by
      rw [abs_of_nonpos (by nlinarith [hg.1])]
      have hm := mul_le_mul_of_nonneg_right hg.2 (show 0≤Real.log x+Real.log (Nat.floor x:ℝ) by positivity)
      nlinarith only [hm,hg.1]
    have he : roughQ q c Y x-(Real.log x)^2/q.totient =
        (roughSelbergClassSum (Nat.floor x) q c Y-(Real.log (Nat.floor x:ℝ))^2/q.totient)+
        ((Real.log (Nat.floor x:ℝ))^2-(Real.log x)^2)/q.totient := by unfold roughQ; ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos hφ]
    apply (add_le_add hh (div_le_div_of_nonneg_right hgap hφ.le)).trans
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hφ.le
    have hm := mul_le_mul_of_nonneg_left (show Real.log (Nat.floor x:ℝ)≤Real.log x by linarith [hg.1])
      (show 0≤(10:ℝ)^41*Real.log Y by positivity)
    have hbig : (10:ℝ)^41*Real.log Y+2 ≤ (10:ℝ)^42*Real.log Y := by nlinarith only [hlY]
    have hscaled := mul_le_mul_of_nonneg_right hbig hlx
    nlinarith only [hm,hscaled]

end MissingLinnik

end

/- MissingLinnik.RoughArithmetic -/
section

namespace MissingLinnik

open ArithmeticFunction Finset
open scoped Classical

noncomputable def roughRestriction (Y : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if IsRough Y n then f n else 0,by simp⟩

theorem roughRestriction_apply (Y : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    roughRestriction Y f n = if IsRough Y n then f n else 0 := rfl

theorem roughRestriction_add (Y : ℕ) (f g : ArithmeticFunction ℝ) :
    roughRestriction Y (f+g)=roughRestriction Y f+roughRestriction Y g := by
  ext n
  simp only [roughRestriction_apply,ArithmeticFunction.add_apply]
  split_ifs <;> (first | rfl | ring)

theorem roughRestriction_mul (Y : ℕ) (f g : ArithmeticFunction ℝ) :
    roughRestriction Y (f*g)=roughRestriction Y f*roughRestriction Y g := by
  ext n
  rw [roughRestriction_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  by_cases hr : IsRough Y n
  · rw [if_pos hr]
    apply Finset.sum_congr rfl
    intro a ha
    have hp := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hrough := (isRough_mul Y a.1 a.2).mp (hp ▸ hr)
    rw [roughRestriction_apply,roughRestriction_apply,if_pos hrough.1,if_pos hrough.2]
  · rw [if_neg hr]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have hp := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hrough : ¬(IsRough Y a.1 ∧ IsRough Y a.2) := fun h => hr (hp ▸ (isRough_mul Y a.1 a.2).mpr h)
    rw [roughRestriction_apply,roughRestriction_apply]
    split_ifs <;> first | (solve | ring) | tauto

theorem roughRestriction_logWeight (Y : ℕ) (f : ArithmeticFunction ℝ) :
    roughRestriction Y (logWeight f)=logWeight (roughRestriction Y f) := by
  ext n
  simp only [roughRestriction_apply,logWeight_apply]
  split_ifs <;> (first | rfl | ring)

theorem logWeight_add (f g : ArithmeticFunction ℝ) : logWeight (f+g)=logWeight f+logWeight g := by
  ext n
  simp only [logWeight_apply,ArithmeticFunction.add_apply]
  ring

noncomputable def twoKernel (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := logWeight f+f*f

theorem triple_kernel_identity (f : ArithmeticFunction ℝ) :
    logWeight (twoKernel f)+2 • (f*f*f) = logWeight (logWeight f)+2 • (f*twoKernel f) := by
  unfold twoKernel
  rw [logWeight_add,logWeight_mul]
  simp only [two_smul]
  ring

noncomputable def arithmeticClassSum (f : ArithmeticFunction ℝ) (q c : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 (Nat.floor x)).filter (fun n => Nat.ModEq q n c), f n/(n:ℝ)

theorem arithmeticClassSum_add (f g : ArithmeticFunction ℝ) (q c : ℕ) (x : ℝ) :
    arithmeticClassSum (f+g) q c x=arithmeticClassSum f q c x+arithmeticClassSum g q c x := by
  simp only [arithmeticClassSum,ArithmeticFunction.add_apply,add_div,Finset.sum_add_distrib]

theorem arithmeticClassSum_two_smul (f : ArithmeticFunction ℝ) (q c : ℕ) (x : ℝ) :
    arithmeticClassSum (2 • f) q c x=2*arithmeticClassSum f q c x := by
  rw [two_smul,arithmeticClassSum_add,two_mul]

theorem roughQ_eq_arithmeticClassSum (q c Y : ℕ) (x : ℝ) :
    roughQ q c Y x=arithmeticClassSum (twoKernel (roughRestriction Y vonMangoldt)) q c x := by
  have he : twoKernel (roughRestriction Y vonMangoldt)=
      roughRestriction Y (logWeight vonMangoldt+vonMangoldt*vonMangoldt) := by
    rw [roughRestriction_add,roughRestriction_mul,roughRestriction_logWeight]
    rfl
  rw [he]
  unfold roughQ roughSelbergClassSum arithmeticClassSum
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [roughRestriction_apply]
  change (if IsRough Y n ∧ Nat.ModEq q n c then selbergKernel n/(n:ℝ) else 0) =
    if Nat.ModEq q n c then (if IsRough Y n then selbergKernel n else 0)/(n:ℝ) else 0
  split_ifs <;> first | (solve | ring) | tauto

end MissingLinnik

end

/- MissingLinnik.ClassConvolution -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

theorem arithmeticClassSum_convolution (f g : ArithmeticFunction ℝ) (q c : ℕ) (hq : 0<q)
    (hf : ∀ d, f d≠0 → d.Coprime q) (x : ℝ) :
    arithmeticClassSum (f*g) q c x =
      ∑ d ∈ Icc 1 (Nat.floor x), f d/(d:ℝ)*arithmeticClassSum g q (inverseResidue q c d) (x/d) := by
  let F : ℕ → ℕ → ℝ := fun d m => if Nat.ModEq q (d*m) c then f d*g m/((d*m:ℕ):ℝ) else 0
  have he : arithmeticClassSum (f*g) q c x =
      ∑ n ∈ Icc 1 (Nat.floor x), ∑ a ∈ n.divisorsAntidiagonal, F a.1 a.2 := by
    unfold arithmeticClassSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [ArithmeticFunction.mul_apply,Finset.sum_div]
    by_cases hnq : Nat.ModEq q n c
    · rw [if_pos hnq]
      apply Finset.sum_congr rfl
      intro a ha
      dsimp [F]
      rw [(Nat.mem_divisorsAntidiagonal.mp ha).1,if_pos hnq]
    · rw [if_neg hnq]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      dsimp [F]
      rw [(Nat.mem_divisorsAntidiagonal.mp ha).1,if_neg hnq]
  rw [he,sum_divisor_pairs,sum_hyperbolaPairs]
  apply Finset.sum_congr rfl
  intro d hd
  unfold arithmeticClassSum
  rw [Nat.floor_div_natCast,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hfd : f d=0
  · dsimp [F]
    simp [hfd]
  · dsimp [F]
    simp only [inverseResidue_congruence q c d m hq (hf d hfd),Nat.cast_mul]
    split_ifs <;> (first | rfl | ring)

noncomputable def arithmeticClassCoefficient (f : ArithmeticFunction ℝ) (q c n : ℕ) : ℝ :=
  if Nat.ModEq q n c then f n/(n:ℝ) else 0

theorem arithmeticClassCoefficient_zero (f : ArithmeticFunction ℝ) (q c : ℕ) :
    arithmeticClassCoefficient f q c 0=0 := by simp [arithmeticClassCoefficient]

theorem coefficientMass_class (f : ArithmeticFunction ℝ) (q c : ℕ) (x : ℝ) :
    coefficientMass (arithmeticClassCoefficient f q c) x=arithmeticClassSum f q c x := by
  unfold coefficientMass arithmeticClassSum
  rw [sum_Icc_zero_eq_one (arithmeticClassCoefficient_zero f q c),Finset.sum_filter]
  rfl

theorem coefficientLogMoment_class (f : ArithmeticFunction ℝ) (q c : ℕ) (x : ℝ) :
    coefficientLogMoment (arithmeticClassCoefficient f q c) x=arithmeticClassSum (logWeight f) q c x := by
  unfold coefficientLogMoment arithmeticClassSum
  rw [sum_Icc_zero_eq_one (f := fun n : ℕ => Real.log n*arithmeticClassCoefficient f q c n) (by simp),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  unfold arithmeticClassCoefficient
  rw [logWeight_apply]
  split_ifs <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.QuadraticMassWeighting -/
section

namespace MissingLinnik

open Finset MeasureTheory

theorem log_square_inv_continuousOn (x : ℝ) :
    ContinuousOn (fun t : ℝ => t⁻¹*(Real.log t)^2) (Set.Icc 1 x) := by
  intro t ht
  have ht0 : t≠0 := by linarith [ht.1]
  exact (continuousAt_inv₀ ht0).continuousWithinAt.mul
    ((Real.continuousAt_log ht0).pow 2).continuousWithinAt

theorem integral_log_square_inv_one (x : ℝ) (hx : 1≤x) :
    (∫ t in Set.Ioc 1 x, t⁻¹*(Real.log t)^2) = (Real.log x)^3/3 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (Real.log t)^3/3) (f' := fun t : ℝ => t⁻¹*(Real.log t)^2)
    (a := 1) (b := x) (by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t≠0 := by linarith [ht.1]
      convert ((Real.hasDerivAt_log ht0).pow 3).div_const 3 using 1 <;> (first | rfl | ring))
    ((log_square_inv_continuousOn x).intervalIntegrable_of_Icc hx)
  rw [intervalIntegral.integral_of_le hx] at hh
  simpa using hh

theorem quadratic_mass_integral_error (c : ℕ → ℝ) (A D : ℝ)
    (hbound : ∀ t : ℝ, 1≤t → |coefficientMass c t-A*(Real.log t)^2|≤D*Real.log t)
    (x : ℝ) (hx : 1≤x) :
    |(∫ t in Set.Ioc 1 x, t⁻¹*coefficientMass c t)-A*(Real.log x)^3/3| ≤ D*(Real.log x)^2/2 := by
  have hi : IntegrableOn (fun t : ℝ => D*(t⁻¹*Real.log t)) (Set.Ioc 1 x) :=
    ((log_inv_continuousOn_Icc_one x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul D
  have hl : IntegrableOn (fun t : ℝ => A*(t⁻¹*(Real.log t)^2)) (Set.Ioc 1 x) :=
    ((log_square_inv_continuousOn x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul A
  have hm : IntegrableOn (fun t : ℝ => t⁻¹*coefficientMass c t) (Set.Ioc 1 x) :=
    (integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0:ℝ)≤1)
      (inv_integrableOn_Icc_one x)).mono_set Set.Ioc_subset_Icc_self
  have hlo := MeasureTheory.setIntegral_mono_on (hl.sub hi) hm measurableSet_Ioc
    (fun t ht => by
      have herr := (abs_le.mp (hbound t ht.1.le)).1
      have hh := mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr (by linarith [ht.1] : 0≤t))
      dsimp
      nlinarith only [hh])
  have hhi := MeasureTheory.setIntegral_mono_on hm (hl.add hi) measurableSet_Ioc
    (fun t ht => by
      have herr := (abs_le.mp (hbound t ht.1.le)).2
      have hh := mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr (by linarith [ht.1] : 0≤t))
      dsimp
      nlinarith only [hh])
  simp only [Pi.sub_apply,Pi.add_apply] at hlo hhi
  rw [MeasureTheory.integral_sub hl hi,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,integral_log_inv_one x hx,integral_log_square_inv_one x hx] at hlo
  rw [MeasureTheory.integral_add hl hi,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,integral_log_inv_one x hx,integral_log_square_inv_one x hx] at hhi
  apply abs_le.mpr
  constructor <;> linarith

theorem quadratic_mass_log_weight (c : ℕ → ℝ) (hc : c 0=0) (A D : ℝ) (hD : 0≤D)
    (hbound : ∀ t : ℝ, 1≤t → |coefficientMass c t-A*(Real.log t)^2|≤D*Real.log t)
    (x : ℝ) (hx : 1≤x) :
    |coefficientLogMoment c x-(2*A/3)*(Real.log x)^3| ≤ 2*D*(Real.log x)^2 := by
  have hm := mul_le_mul_of_nonneg_left (hbound x hx) (Real.log_nonneg hx)
  have hi := quadratic_mass_integral_error c A D hbound x hx
  rw [coefficientLogMoment_identity c hc]
  have he : Real.log x*coefficientMass c x-(∫ t in Set.Ioc 1 x, t⁻¹*coefficientMass c t)-(2*A/3)*(Real.log x)^3 =
      Real.log x*(coefficientMass c x-A*(Real.log x)^2)-
      ((∫ t in Set.Ioc 1 x, t⁻¹*coefficientMass c t)-A*(Real.log x)^3/3) := by ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (Real.log_nonneg hx)]
  have hpos := mul_nonneg hD (sq_nonneg (Real.log x))
  nlinarith only [hm,hi,hpos]

end MissingLinnik

end

/- MissingLinnik.SquaredLogRemainder -/
section

namespace MissingLinnik

open Finset

theorem coefficient_second_log_moment (c : ℕ → ℝ) (hc : c 0=0) (K : ℝ) (hK : 0≤K)
    (hmertens : ∀ t : ℝ, 1≤t → |coefficientMass c t-Real.log t|≤K)
    (x : ℝ) (hx : 1≤x) :
    |(∑ n ∈ Icc 0 (Nat.floor x), (Real.log n)^2*c n)-(Real.log x)^3/3| ≤ 4*K*(Real.log x)^2 := by
  have hh := quadratic_mass_log_weight (fun n : ℕ => Real.log n*c n) (by simp)
    (1/2) (2*K) (by positivity)
    (fun t ht => by
      have hm := coefficientLogMoment_estimate c hc K hmertens t ht
      convert hm using 1 <;> simp only [coefficientMass,coefficientLogMoment] <;> (first | rfl | ring))
    x hx
  have he : coefficientLogMoment (fun n : ℕ => Real.log n*c n) x =
      ∑ n ∈ Icc 0 (Nat.floor x), (Real.log n)^2*c n := by
    unfold coefficientLogMoment
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [he] at hh
  convert hh using 1 <;> congr 1 <;> (first | rfl | ring)

theorem squared_log_remainder_estimate (c : ℕ → ℝ) (hc : c 0=0) (K : ℝ) (hK : 0≤K)
    (hmertens : ∀ t : ℝ, 1≤t → |coefficientMass c t-Real.log t|≤K)
    (x : ℝ) (hx : 1≤x) :
    |(∑ n ∈ Icc 1 (Nat.floor x), c n*(Real.log (x/n))^2)-(Real.log x)^3/3| ≤ 9*K*(Real.log x)^2 := by
  have he : (∑ n ∈ Icc 1 (Nat.floor x), c n*(Real.log (x/n))^2) =
      (Real.log x)^2*coefficientMass c x-2*Real.log x*coefficientLogMoment c x+
      ∑ n ∈ Icc 0 (Nat.floor x), (Real.log n)^2*c n := by
    unfold coefficientMass coefficientLogMoment
    rw [sum_Icc_zero_eq_one hc,
      sum_Icc_zero_eq_one (f := fun n : ℕ => Real.log n*c n) (by simp),
      sum_Icc_zero_eq_one (f := fun n : ℕ => (Real.log n)^2*c n) (by simp),
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by have := (mem_Icc.mp hn).1; omega)
    rw [Real.log_div (by linarith : x≠0) hn0]
    ring
  have h0 := abs_le.mp (hmertens x hx)
  have h1 := abs_le.mp (coefficientLogMoment_estimate c hc K hmertens x hx)
  have h2 := abs_le.mp (coefficient_second_log_moment c hc K hK hmertens x hx)
  have h0l := mul_le_mul_of_nonneg_left h0.1 (sq_nonneg (Real.log x))
  have h0u := mul_le_mul_of_nonneg_left h0.2 (sq_nonneg (Real.log x))
  have h1l := mul_le_mul_of_nonneg_left h1.1 (show 0≤2*Real.log x by positivity [Real.log_nonneg hx])
  have h1u := mul_le_mul_of_nonneg_left h1.2 (show 0≤2*Real.log x by positivity [Real.log_nonneg hx])
  rw [he]
  apply abs_le.mpr
  constructor <;> nlinarith only [h0l,h0u,h1l,h1u,h2.1,h2.2]

end MissingLinnik

end

/- MissingLinnik.WeightedRoughSymmetry -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

theorem roughRestriction_mangoldt_div (Y n : ℕ) :
    roughRestriction Y vonMangoldt n/(n:ℝ)=roughMangoldtCoefficient Y n := by
  rw [roughRestriction_apply]
  unfold roughMangoldtCoefficient
  split_ifs <;> (first | rfl | ring)

theorem roughRestriction_support_coprime (q Y : ℕ) (hq : 0<q) (hqY : q≤Y)
    (d : ℕ) (hd : roughRestriction Y vonMangoldt d≠0) : d.Coprime q := by
  apply isRough_coprime q Y d hq hqY
  by_contra hr
  exact hd (by rw [roughRestriction_apply,if_neg hr])

theorem roughQ_log_weight (q k c : ℕ) (hq : 2≤q) (hk : 1≤k) (hc : c.Coprime q)
    (x : ℝ) (hx : 1≤x) :
    |arithmeticClassSum (logWeight (twoKernel (roughRestriction (q^(170*k)) vonMangoldt))) q c x-
      2*(Real.log x)^3/(3*q.totient)| ≤
      2*(10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*(Real.log x)^2/q.totient := by
  let Y := q^(170*k)
  have hY : 2≤Y := by
    apply hq.trans
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hlY : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤Y by omega))
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hb (t : ℝ) (ht : 1≤t) :
      |coefficientMass (arithmeticClassCoefficient (twoKernel (roughRestriction Y vonMangoldt)) q c) t-
        (1/(q.totient:ℝ))*(Real.log t)^2| ≤ ((10:ℝ)^42*Real.log Y/q.totient)*Real.log t := by
    rw [coefficientMass_class,← roughQ_eq_arithmeticClassSum]
    convert rough_two_real q k c hq hk hc t ht using 1
    · dsimp only [Y]
      congr 1
      ring
    · dsimp only [Y]
      ring
  have hh := quadratic_mass_log_weight
    (arithmeticClassCoefficient (twoKernel (roughRestriction Y vonMangoldt)) q c)
    (arithmeticClassCoefficient_zero _ _ _) (1/(q.totient:ℝ)) ((10:ℝ)^42*Real.log Y/q.totient)
    (by positivity) hb x hx
  rw [coefficientLogMoment_class] at hh
  convert hh using 1
  · dsimp only [Y]
    congr 1
    ring
  · dsimp only [Y]
    ring

theorem roughQ_convolution_error (q k c : ℕ) (hq : 2≤q) (hk : 1≤k) (hc : c.Coprime q)
    (x : ℝ) (hx : 1≤x) :
    |arithmeticClassSum (roughRestriction (q^(170*k)) vonMangoldt*
      twoKernel (roughRestriction (q^(170*k)) vonMangoldt)) q c x-
      (∑ d ∈ Icc 1 (Nat.floor x), roughMangoldtCoefficient (q^(170*k)) d*(Real.log (x/d))^2)/q.totient| ≤
      (10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*Real.log x*roughMangoldtMass (q^(170*k)) x/q.totient := by
  let Y := q^(170*k)
  have hqY : q≤Y := by
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hlY : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤Y by omega))
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  rw [arithmeticClassSum_convolution _ _ q c (by omega)
    (roughRestriction_support_coprime q Y (by omega) hqY),Finset.sum_div,← Finset.sum_sub_distrib]
  simp_rw [roughRestriction_mangoldt_div,← roughQ_eq_arithmeticClassSum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum : (∑ d ∈ Icc 1 (Nat.floor x),
      |roughMangoldtCoefficient Y d*roughQ q (inverseResidue q c d) Y (x/d)-
        roughMangoldtCoefficient Y d*(Real.log (x/d))^2/q.totient|) ≤
      ∑ d ∈ Icc 1 (Nat.floor x), ((10:ℝ)^42*Real.log Y*Real.log x/q.totient)*roughMangoldtCoefficient Y d := by
    apply Finset.sum_le_sum
    intro d hd
    by_cases ha : roughMangoldtCoefficient Y d=0
    · simp only [ha,zero_mul,zero_div,sub_self,abs_zero,mul_zero,le_refl]
    · have hr : IsRough Y d := by
        by_contra hr
        exact ha (by unfold roughMangoldtCoefficient; rw [if_neg hr])
      have hdc := isRough_coprime q Y d (by omega) hqY hr
      have hb := inverseResidue_coprime q c d (by omega) hc hdc
      have hd1 : (1:ℝ)≤d := by exact_mod_cast (mem_Icc.mp hd).1
      have hdx : (d:ℝ)≤x := (show (d:ℝ)≤Nat.floor x by exact_mod_cast (mem_Icc.mp hd).2).trans
        (Nat.floor_le (by linarith))
      have hxdiv : 1≤x/(d:ℝ) := (le_div_iff₀ (by linarith : (0:ℝ)<d)).mpr (by simpa)
      have herr := rough_two_real q k (inverseResidue q c d) hq hk hb (x/d) hxdiv
      have hlog : Real.log (x/(d:ℝ))≤Real.log x := Real.log_le_log (by linarith : 0<x/(d:ℝ))
        ((div_le_self (by linarith : 0≤x) hd1))
      have hscale := mul_le_mul_of_nonneg_left hlog (show 0≤(10:ℝ)^42*Real.log Y/q.totient by positivity)
      have herror : |roughQ q (inverseResidue q c d) Y (x/d)-(Real.log (x/d))^2/q.totient| ≤
          (10:ℝ)^42*Real.log Y*Real.log x/q.totient := herr.trans (by convert hscale using 1 <;> (first | rfl | ring))
      have hm := mul_le_mul_of_nonneg_left herror (roughMangoldtCoefficient_nonneg Y d)
      have he : roughMangoldtCoefficient Y d*roughQ q (inverseResidue q c d) Y (x/d)-
          roughMangoldtCoefficient Y d*(Real.log (x/d))^2/q.totient =
          roughMangoldtCoefficient Y d*(roughQ q (inverseResidue q c d) Y (x/d)-(Real.log (x/d))^2/q.totient) := by ring
      rw [he,abs_mul,abs_of_nonneg (roughMangoldtCoefficient_nonneg Y d)]
      exact hm.trans_eq (mul_comm _ _)
  apply hsum.trans_eq
  rw [← Finset.mul_sum]
  unfold roughMangoldtMass
  rw [sum_Icc_zero_eq_one (roughMangoldtCoefficient_zero Y)]
  ring

end MissingLinnik

end

/- MissingLinnik.ThreeRoughSymmetry -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

theorem roughQ_convolution_estimate (q k c : ℕ) (hq : 2≤q) (hk : 1≤k) (hc : c.Coprime q)
    (x : ℝ) (hx : ((q^(170*k):ℕ):ℝ)≤x) :
    |arithmeticClassSum (roughRestriction (q^(170*k)) vonMangoldt*
      twoKernel (roughRestriction (q^(170*k)) vonMangoldt)) q c x-(Real.log x)^3/(3*q.totient)| ≤
      (10:ℝ)^45*Real.log ((q^(170*k):ℕ):ℝ)*(Real.log x)^2/q.totient := by
  let Y := q^(170*k)
  have hY : 2≤Y := by
    apply hq.trans
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hx1 : 1≤x := (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y by omega)).trans hx
  have hlY := log_nat_ge_half Y hY
  have hlx := Real.log_le_log (by exact_mod_cast (show 0<Y by omega) : (0:ℝ)<Y) hx
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have herr := roughQ_convolution_error q k c hq hk hc x hx1
  have hmain := squared_log_remainder_estimate (roughMangoldtCoefficient Y)
    (roughMangoldtCoefficient_zero Y) (Real.log Y+157) (by linarith)
    (fun t ht => rough_mangoldt_mertens Y hY t ht) x hx1
  have hmass := (abs_le.mp (rough_mangoldt_mertens Y hY x hx1)).2
  have hK : Real.log (Y:ℝ)+157 ≤ 315*Real.log Y := by linarith
  have hmass' : roughMangoldtMass Y x ≤ 316*Real.log x := by linarith
  have herr' := mul_le_mul_of_nonneg_left hmass'
    (show 0≤(10:ℝ)^42*Real.log Y*Real.log x/q.totient by positivity [Real.log_nonneg hx1])
  have hmain' := mul_le_mul_of_nonneg_right hK (show 0≤9*(Real.log x)^2/q.totient by positivity)
  let S := ∑ d ∈ Icc 1 (Nat.floor x), roughMangoldtCoefficient Y d*(Real.log (x/d))^2
  have he : arithmeticClassSum (roughRestriction Y vonMangoldt*twoKernel (roughRestriction Y vonMangoldt)) q c x-
      (Real.log x)^3/(3*q.totient) =
      (arithmeticClassSum (roughRestriction Y vonMangoldt*twoKernel (roughRestriction Y vonMangoldt)) q c x-S/q.totient)+
      (S-(Real.log x)^3/3)/q.totient := by ring
  change |arithmeticClassSum (roughRestriction Y vonMangoldt*twoKernel (roughRestriction Y vonMangoldt)) q c x-
    (Real.log x)^3/(3*q.totient)| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos hφ]
  apply (add_le_add herr (div_le_div_of_nonneg_right hmain hφ.le)).trans
  have hp : 0≤Real.log (Y:ℝ)*(Real.log x)^2/q.totient := by positivity
  have hconst := mul_le_mul_of_nonneg_right (show (316:ℝ)*10^42+2835≤10^45 by norm_num) hp
  change (10:ℝ)^42*Real.log Y*Real.log x*roughMangoldtMass Y x/q.totient+
    9*(Real.log Y+157)*(Real.log x)^2/q.totient ≤ (10:ℝ)^45*Real.log Y*(Real.log x)^2/q.totient
  ring_nf at herr' hmain' hconst ⊢
  linarith only [herr',hmain',hconst]

theorem rough_three_real (q k c : ℕ) (hq : 2≤q) (hk : 1≤k) (hc : c.Coprime q)
    (x : ℝ) (hx : ((q^(170*k):ℕ):ℝ)≤x) :
    |2*arithmeticClassSum (roughRestriction (q^(170*k)) vonMangoldt*
      roughRestriction (q^(170*k)) vonMangoldt*roughRestriction (q^(170*k)) vonMangoldt) q c x-
      arithmeticClassSum (logWeight (logWeight (roughRestriction (q^(170*k)) vonMangoldt))) q c x| ≤
      (10:ℝ)^46*Real.log ((q^(170*k):ℕ):ℝ)*(Real.log x)^2/q.totient := by
  let Y := q^(170*k)
  let f := roughRestriction Y vonMangoldt
  have hY : 2≤Y := by
    apply hq.trans
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hx1 : 1≤x := (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y by omega)).trans hx
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hlog := roughQ_log_weight q k c hq hk hc x hx1
  have hconv := roughQ_convolution_estimate q k c hq hk hc x hx
  have hid := congrArg (fun g : ArithmeticFunction ℝ => arithmeticClassSum g q c x) (triple_kernel_identity f)
  simp only [arithmeticClassSum_add,arithmeticClassSum_two_smul] at hid
  have he : 2*arithmeticClassSum (f*f*f) q c x-arithmeticClassSum (logWeight (logWeight f)) q c x =
      2*(arithmeticClassSum (f*twoKernel f) q c x-(Real.log x)^3/(3*q.totient))-
      (arithmeticClassSum (logWeight (twoKernel f)) q c x-2*(Real.log x)^3/(3*q.totient)) := by
    ring_nf at hid ⊢
    linarith only [hid]
  change |2*arithmeticClassSum (f*f*f) q c x-arithmeticClassSum (logWeight (logWeight f)) q c x| ≤ _
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hconv (by norm_num : (0:ℝ)≤2)) hlog).trans
  have hlY := Real.log_nonneg (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y by omega))
  have hp : 0≤Real.log (Y:ℝ)*(Real.log x)^2/q.totient := by positivity
  have hh := mul_le_mul_of_nonneg_right (show (2:ℝ)*10^45+2*10^42≤10^46 by norm_num) hp
  convert hh using 1 <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.LogarithmicUpperBound -/
section

namespace MissingLinnik

open Finset MeasureTheory

noncomputable def inverseLogDeriv (t : ℝ) : ℝ := -t⁻¹*(Real.log t)⁻¹^2

theorem inverseLog_hasDerivAt (t : ℝ) (ht : 1<t) :
    HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (inverseLogDeriv t) t := by
  have ht0 : t≠0 := by linarith
  have hl0 : Real.log t≠0 := (Real.log_pos ht).ne'
  convert (Real.hasDerivAt_log ht0).inv hl0 using 1 <;>
    first | rfl | simp [inverseLogDeriv, div_eq_mul_inv, inv_pow]

theorem sum_cutoff_zero (c : ℕ → ℝ) (Y N : ℕ) (hYN : Y≤N) (hc : ∀ n≤Y, c n=0) :
    (∑ n ∈ Icc 0 N, c n)=∑ n ∈ Ioc Y N, c n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp hn).2⟩
  · intro n hn hnot
    apply hc
    simp only [mem_Icc,mem_Ioc] at hn hnot
    omega

theorem inverseLog_abel (c : ℕ → ℝ) (Y : ℕ) (hY : 2≤Y)
    (hc : ∀ n≤Y, c n=0) (x : ℝ) (hx : (Y:ℝ)≤x) :
    coefficientMass c x=(Real.log x)⁻¹*coefficientLogMoment c x+
      ∫ t in Set.Ioc (Y:ℝ) x, t⁻¹*(Real.log t)⁻¹^2*coefficientLogMoment c t := by
  have hcont : ContinuousOn inverseLogDeriv (Set.Icc (Y:ℝ) x) := by
    intro t ht
    have ht1 : 1<t := lt_of_lt_of_le (by exact_mod_cast (show 1<Y by omega)) ht.1
    have ht0 : t≠0 := by linarith
    have hl0 : Real.log t≠0 := (Real.log_pos ht1).ne'
    unfold inverseLogDeriv
    fun_prop
  have hd (t : ℝ) (ht : t∈Set.Icc (Y:ℝ) x) : deriv (fun t : ℝ => (Real.log t)⁻¹) t=inverseLogDeriv t :=
    (inverseLog_hasDerivAt t (lt_of_lt_of_le (by exact_mod_cast (show 1<Y by omega)) ht.1)).deriv
  have hi : IntegrableOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (Set.Icc (Y:ℝ) x) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).symm) measurableSet_Icc
  have hh := sum_mul_eq_sub_sub_integral_mul (fun n : ℕ => Real.log n*c n) (Nat.cast_nonneg Y) hx
    (f := fun t : ℝ => (Real.log t)⁻¹)
    (fun t ht => (inverseLog_hasDerivAt t (lt_of_lt_of_le (by exact_mod_cast (show 1<Y by omega)) ht.1)).differentiableAt) hi
  rw [Nat.floor_natCast] at hh
  have hzero : (∑ n ∈ Icc 0 Y, Real.log n*c n)=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [hc n (mem_Icc.mp hn).2,mul_zero]
  rw [hzero,mul_zero,sub_zero] at hh
  have hleft : (∑ n ∈ Ioc Y (Nat.floor x), (Real.log (n:ℝ))⁻¹*(Real.log n*c n))=coefficientMass c x := by
    unfold coefficientMass
    rw [sum_cutoff_zero c Y (Nat.floor x) (Nat.le_floor hx) hc]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1<(n:ℝ) := by exact_mod_cast (show 1<n by have := (mem_Ioc.mp hn).1; omega)
    have hl0 := (Real.log_pos hn1).ne'
    field_simp
  rw [hleft] at hh
  have he : (∫ t in Set.Ioc (Y:ℝ) x, deriv (fun t : ℝ => (Real.log t)⁻¹) t*
      (∑ n ∈ Icc 0 (Nat.floor t), Real.log n*c n)) =
      -(∫ t in Set.Ioc (Y:ℝ) x, t⁻¹*(Real.log t)⁻¹^2*coefficientLogMoment c t) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t (Set.Ioc_subset_Icc_self ht)]
    unfold inverseLogDeriv coefficientLogMoment
    ring
  rw [he,sub_neg_eq_add] at hh
  exact hh

theorem logarithmic_upper_bound (c : ℕ → ℝ) (Y : ℕ) (hY : 2≤Y)
    (hc : ∀ n≤Y, c n=0) (A D : ℝ) (hA : 0≤A)
    (hbound : ∀ t : ℝ, (Y:ℝ)≤t → coefficientLogMoment c t≤A*(Real.log t)^2+D*Real.log t)
    (x : ℝ) (hx : (Y:ℝ)≤x) :
    coefficientMass c x≤2*A*Real.log x+D*(1+Real.log (Real.log x)-Real.log (Real.log Y)) := by
  have hY1 : (1:ℝ)<Y := by exact_mod_cast (show 1<Y by omega)
  have hx1 : 1<x := hY1.trans_le hx
  have hlY : 0<Real.log (Y:ℝ) := Real.log_pos hY1
  have hlx : 0<Real.log x := Real.log_pos hx1
  have hg : ContinuousOn (fun t : ℝ => t⁻¹*(Real.log t)⁻¹^2) (Set.Icc (Y:ℝ) x) := by
    intro t ht
    have ht1 := hY1.trans_le ht.1
    have ht0 : t≠0 := by linarith
    have hlt0 := (Real.log_pos ht1).ne'
    fun_prop
  have hl : ContinuousOn (fun t : ℝ => t⁻¹*(Real.log t)⁻¹) (Set.Icc (Y:ℝ) x) := by
    intro t ht
    have ht1 := hY1.trans_le ht.1
    have ht0 : t≠0 := by linarith
    have hlt0 := (Real.log_pos ht1).ne'
    fun_prop
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc (Y:ℝ) x) := by
    intro t ht
    exact (continuousAt_inv₀ (by linarith [ht.1] : t≠0)).continuousWithinAt
  have hgint : IntegrableOn (fun t : ℝ => t⁻¹*(Real.log t)⁻¹^2*coefficientLogMoment c t) (Set.Ioc (Y:ℝ) x) :=
    (integrableOn_mul_sum_Icc (fun n : ℕ => Real.log n*c n) (m := 0)
      (Nat.cast_nonneg Y) hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hAi : IntegrableOn (fun t : ℝ => A*t⁻¹) (Set.Ioc (Y:ℝ) x) :=
    (hi.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul A
  have hDl : IntegrableOn (fun t : ℝ => D*(t⁻¹*(Real.log t)⁻¹)) (Set.Ioc (Y:ℝ) x) :=
    (hl.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul D
  have hmajor := MeasureTheory.setIntegral_mono_on hgint (hAi.add hDl) measurableSet_Ioc (fun t ht => by
    have ht1 := hY1.trans ht.1
    have hlt0 := (Real.log_pos ht1).ne'
    have hm := mul_le_mul_of_nonneg_left (hbound t ht.1.le)
      (show 0≤t⁻¹*(Real.log t)⁻¹^2 by positivity)
    dsimp only [Pi.add_apply]
    convert hm using 1 <;> field_simp <;> (first | rfl | ring))
  have hint : (∫ t in Set.Ioc (Y:ℝ) x, (t:ℝ)⁻¹)=Real.log x-Real.log Y := by
    have hh := integral_inv_of_pos (by linarith : (0:ℝ)<Y) (by linarith : 0<x)
    rwa [intervalIntegral.integral_of_le hx,Real.log_div (by linarith : x≠0) (by linarith : (Y:ℝ)≠0)] at hh
  have hlint : (∫ t in Set.Ioc (Y:ℝ) x, t⁻¹*(Real.log t)⁻¹)=Real.log (Real.log x)-Real.log (Real.log Y) := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Real.log (Real.log t)) (f' := fun t : ℝ => t⁻¹*(Real.log t)⁻¹)
      (a := (Y:ℝ)) (b := x) (by
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        have ht1 := hY1.trans_le ht.1
        convert (Real.hasDerivAt_log (by linarith : t≠0)).log (Real.log_pos ht1).ne' using 1 <;> (first | rfl | ring))
      (hl.intervalIntegrable_of_Icc hx)
    rwa [intervalIntegral.integral_of_le hx] at hh
  simp only [Pi.add_apply] at hmajor
  rw [MeasureTheory.integral_add hAi hDl,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,hint,hlint] at hmajor
  have hb := mul_le_mul_of_nonneg_left (hbound x hx) (inv_nonneg.mpr hlx.le)
  have hbe : (Real.log x)⁻¹*(A*(Real.log x)^2+D*Real.log x)=A*Real.log x+D := by field_simp <;> (first | rfl | ring)
  rw [hbe] at hb
  rw [inverseLog_abel c Y hY hc x hx]
  have hpos := mul_nonneg hA hlY.le
  nlinarith only [hmajor,hb,hpos]

end MissingLinnik

end

/- MissingLinnik.RoughBrunTitchmarsh -/
section

namespace MissingLinnik

open Finset ArithmeticFunction

theorem arithmeticClassSum_nonneg (f : ArithmeticFunction ℝ) (hf : ∀ n, 0≤f n)
    (q c : ℕ) (x : ℝ) : 0≤arithmeticClassSum f q c x := by
  unfold arithmeticClassSum
  exact Finset.sum_nonneg (fun n _ => div_nonneg (hf n) (Nat.cast_nonneg _))

theorem arithmetic_mul_nonneg (f g : ArithmeticFunction ℝ) (hf : ∀ n, 0≤f n) (hg : ∀ n, 0≤g n)
    (n : ℕ) : 0≤(f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hf a.1) (hg a.2))

theorem roughRestriction_mangoldt_nonneg (Y n : ℕ) : 0≤roughRestriction Y vonMangoldt n := by
  rw [roughRestriction_apply]
  split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]

theorem roughRestriction_mangoldt_small (Y n : ℕ) (hY : 2≤Y) (hn : n≤Y) :
    roughRestriction Y vonMangoldt n=0 := by
  rw [roughRestriction_apply]
  by_cases hr : IsRough Y n
  · rw [if_pos hr,(isRough_small_iff Y n hY hn).mp hr]
    simp
  · rw [if_neg hr]

theorem rough_single_log_le_Q (q c Y : ℕ) (x : ℝ) :
    arithmeticClassSum (logWeight (roughRestriction Y vonMangoldt)) q c x≤roughQ q c Y x := by
  rw [roughQ_eq_arithmeticClassSum,twoKernel,arithmeticClassSum_add]
  have hh := arithmeticClassSum_nonneg _ (arithmetic_mul_nonneg _ _
    (roughRestriction_mangoldt_nonneg Y) (roughRestriction_mangoldt_nonneg Y)) q c x
  linarith

theorem rough_brun_titchmarsh (q k c : ℕ) (hq : 2≤q) (hk : 1≤k) (hc : c.Coprime q)
    (x : ℝ) (hx : ((q^(170*k):ℕ):ℝ)≤x) :
    arithmeticClassSum (roughRestriction (q^(170*k)) vonMangoldt) q c x ≤
      (2*Real.log x+(10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*
        (1+Real.log (Real.log x)-Real.log (Real.log ((q^(170*k):ℕ):ℝ))))/q.totient := by
  let Y := q^(170*k)
  let f := roughRestriction Y vonMangoldt
  have hY : 2≤Y := by
    apply hq.trans
    exact (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hsmall (n : ℕ) (hn : n≤Y) : arithmeticClassCoefficient f q c n=0 := by
    unfold arithmeticClassCoefficient
    have he := roughRestriction_mangoldt_small Y n hY hn
    change (if Nat.ModEq q n c then roughRestriction Y vonMangoldt n/(n:ℝ) else 0)=0
    rw [he]
    simp
  have hbound (t : ℝ) (ht : (Y:ℝ)≤t) :
      coefficientLogMoment (arithmeticClassCoefficient f q c) t≤
      (1/(q.totient:ℝ))*(Real.log t)^2+((10:ℝ)^42*Real.log Y/q.totient)*Real.log t := by
    rw [coefficientLogMoment_class]
    have ht1 : 1≤t := (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y by omega)).trans ht
    have hh := (abs_le.mp (rough_two_real q k c hq hk hc t ht1)).2
    have hs := rough_single_log_le_Q q c Y t
    change arithmeticClassSum (logWeight f) q c t≤_ at hs
    change roughQ q c Y t-(Real.log t)^2/q.totient≤(10:ℝ)^42*Real.log Y*Real.log t/q.totient at hh
    ring_nf at hh ⊢
    linarith only [hh,hs]
  have hh := logarithmic_upper_bound (arithmeticClassCoefficient f q c) Y hY hsmall
    (1/(q.totient:ℝ)) ((10:ℝ)^42*Real.log Y/q.totient) (by positivity) hbound x hx
  rw [coefficientMass_class] at hh
  apply hh.trans_eq
  ring

end MissingLinnik

end

/- MissingLinnik.FiniteFourier -/
section

namespace MissingLinnik

open Classical
open scoped ComplexConjugate

noncomputable def finiteCoefficient {G C : Type*} [Fintype G]
    (χ : C → G → ℂ) (w : G → ℝ) (c : C) : ℂ :=
  ∑ g, (w g : ℂ) * χ c g

theorem finite_parseval {G C : Type*} [Fintype G] [Fintype C]
    (χ : C → G → ℂ) (w : G → ℝ) (n : ℝ)
    (horth : ∀ g h, ∑ c, star (χ c g) * χ c h = if g = h then (n : ℂ) else 0) :
    (∑ c, ‖finiteCoefficient χ w c‖ ^ 2) = n * ∑ g, (w g)^2 := by
  have hc : (∑ c, star (finiteCoefficient χ w c) * finiteCoefficient χ w c) =
      (n : ℂ) * ∑ g, (w g : ℂ)^2 := by
    calc
      _ = ∑ g, ∑ h, (w g : ℂ) * w h * (∑ c, star (χ c h) * χ c g) := by
        simp only [finiteCoefficient, RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by
        simp_rw [horth]
        simp [Finset.mul_sum, pow_two, mul_assoc, mul_comm, mul_left_comm]
  simp only [RCLike.star_def, Complex.conj_mul'] at hc
  exact_mod_cast hc

theorem finite_energy_bound {G C : Type*} [Fintype G] [Fintype C]
    (χ : C → G → ℂ) (w : G → ℝ) (n K : ℝ)
    (hn : 0 ≤ n) (hw : ∀ g, 0 ≤ w g)
    (hmax : ∀ g, n * w g ≤ K)
    (horth : ∀ g h, ∑ c, star (χ c g) * χ c h = if g = h then (n : ℂ) else 0) :
    (∑ c, ‖finiteCoefficient χ w c‖ ^ 2) ≤ K * ∑ g, w g := by
  rw [finite_parseval χ w n horth, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  have hh := mul_le_mul_of_nonneg_right (hmax g) (hw g)
  nlinarith

theorem finite_cubic_identity {G C : Type*} [Fintype G] [Fintype C]
    (χ : C → G → ℂ) (w : G → ℝ) (v : C → ℂ) :
    (∑ c, v c * (finiteCoefficient χ w c)^3) =
      ∑ g, ∑ h, ∑ k, ((w g : ℂ) * w h * w k) *
        (∑ c, v c * (χ c g * χ c h * χ c k)) := by
  simp only [finiteCoefficient, pow_succ, pow_zero, one_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem finiteCoefficient_star {G C : Type*} [Fintype G]
    (χ : C → G → ℂ) (w : G → ℝ) (τ : C → C)
    (hτ : ∀ c g, χ (τ c) g = star (χ c g)) (c : C) :
    finiteCoefficient χ w (τ c) = star (finiteCoefficient χ w c) := by
  simp only [finiteCoefficient, hτ, RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal]

end MissingLinnik

end

/- MissingLinnik.DirichletFourier -/
section

namespace MissingLinnik

open Classical

local instance complexEnoughRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])

theorem dirichlet_unit_star {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) : star (χ (u : ZMod q)) = χ ((u : ZMod q)⁻¹) := by
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

theorem dirichlet_unit_orthogonality (q : ℕ) [NeZero q] (u v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * χ (v : ZMod q)) =
      if u = v then (q.totient : ℂ) else 0 := by
  simp_rw [dirichlet_unit_star]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]

noncomputable def residueCoefficient {q : ℕ} [NeZero q]
    (w : (ZMod q)ˣ → ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  finiteCoefficient (fun χ u => χ (u : ZMod q)) w χ

theorem residue_energy_bound {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℝ) (K : ℝ)
    (hw : ∀ u, 0 ≤ w u) (hmax : ∀ u, q.totient * w u ≤ K) :
    (∑ χ : DirichletCharacter ℂ q, ‖residueCoefficient w χ‖^2) ≤ K * ∑ u, w u := by
  exact finite_energy_bound _ w q.totient K (by positivity) hw hmax (by
    intro u v
    simpa only [Complex.ofReal_natCast] using dirichlet_unit_orthogonality q u v)

theorem residueCoefficient_principal {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℝ) :
    residueCoefficient w 1 = ((∑ u, w u : ℝ) : ℂ) := by
  simp [residueCoefficient, finiteCoefficient, MulChar.one_apply]

theorem residue_cubic_identity {q : ℕ} [NeZero q]
    (w : (ZMod q)ˣ → ℝ) (a : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * (residueCoefficient w χ)^3) =
      (q.totient : ℂ) * ∑ u, ∑ v, ∑ z,
        if u*v*z = a then (w u : ℂ)*w v*w z else 0 := by
  rw [show residueCoefficient w = finiteCoefficient (fun χ u => χ (u : ZMod q)) w by rfl,
    finite_cubic_identity]
  simp_rw [dirichlet_unit_star, ← map_mul,
    DirichletCharacter.sum_characters_eq ℂ, ZMod.inv_mul_eq_one_of_isUnit a.isUnit]
  simp only [← Units.val_mul, Units.val_inj]
  simp [Finset.mul_sum, eq_comm, mul_comm, mul_assoc]

end MissingLinnik

end

/- MissingLinnik.UnitArithmetic -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

noncomputable def unitResidue (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

theorem unitResidue_coe (q n : ℕ) (hn : n.Coprime q) : (unitResidue q n:ZMod q)=n := by
  simp only [unitResidue,dif_pos hn,ZMod.coe_unitOfCoprime]

theorem modEq_unitResidue (q n : ℕ) [NeZero q] (hn : n.Coprime q) (u : (ZMod q)ˣ) :
    Nat.ModEq q n (u:ZMod q).val ↔ unitResidue q n=u := by
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,← unitResidue_coe q n hn]
  exact Units.val_inj

noncomputable def unitArithmeticMass {q : ℕ} (f : ArithmeticFunction ℝ) (x : ℝ) (u : (ZMod q)ˣ) : ℝ :=
  arithmeticClassSum f q (u:ZMod q).val x

theorem unitArithmeticMass_nonneg {q : ℕ} (f : ArithmeticFunction ℝ) (hf : ∀ n,0≤f n)
    (x : ℝ) (u : (ZMod q)ˣ) : 0≤unitArithmeticMass f x u := arithmeticClassSum_nonneg f hf _ _ _

theorem unitArithmeticMass_weighted_sum {q : ℕ} [NeZero q] (f : ArithmeticFunction ℝ)
    (hf : ∀ n, f n≠0 → n.Coprime q) (x : ℝ) (H : (ZMod q)ˣ → ℝ) :
    (∑ u,unitArithmeticMass f x u*H u)=
      ∑ n ∈ Icc 1 (Nat.floor x), f n/(n:ℝ)*H (unitResidue q n) := by
  unfold unitArithmeticMass arithmeticClassSum
  simp only [Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hfn : f n=0
  · simp [hfn]
  · simp only [modEq_unitResidue q n (hf n hfn),ite_mul,zero_mul]
    simp

theorem unitArithmeticMass_total {q : ℕ} [NeZero q] (f : ArithmeticFunction ℝ)
    (hf : ∀ n, f n≠0 → n.Coprime q) (x : ℝ) :
    (∑ u : (ZMod q)ˣ,unitArithmeticMass f x u)=∑ n ∈ Icc 1 (Nat.floor x), f n/(n:ℝ) := by
  simpa only [mul_one] using unitArithmeticMass_weighted_sum f hf x (fun _ : (ZMod q)ˣ => 1)

theorem unitArithmeticMass_mono {q : ℕ} (f : ArithmeticFunction ℝ) (hf : ∀ n,0≤f n)
    (x y : ℝ) (hxy : x≤y) (u : (ZMod q)ˣ) : unitArithmeticMass f x u≤unitArithmeticMass f y u := by
  unfold unitArithmeticMass arithmeticClassSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn,hm⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn).1,
      (mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩,hm⟩
  · intro n hn _; exact div_nonneg (hf n) (Nat.cast_nonneg _)

theorem inverseResidue_unit (q d : ℕ) [NeZero q] (hd : d.Coprime q) (u : (ZMod q)ˣ) :
    inverseResidue q (u:ZMod q).val d=(((unitResidue q d)⁻¹*u : (ZMod q)ˣ):ZMod q).val := by
  unfold inverseResidue
  rw [ZMod.natCast_zmod_val,Units.val_mul,← ZMod.inv_coe_unit,unitResidue_coe q d hd,mul_comm]

theorem unitArithmeticMass_convolution {q : ℕ} [NeZero q] (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, f n≠0 → n.Coprime q) (x : ℝ) (u : (ZMod q)ˣ) :
    unitArithmeticMass (f*g) x u=∑ d ∈ Icc 1 (Nat.floor x),
      f d/(d:ℝ)*unitArithmeticMass g (x/d) ((unitResidue q d)⁻¹*u) := by
  unfold unitArithmeticMass
  rw [arithmeticClassSum_convolution _ _ q _ (NeZero.pos q) hf]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hfd : f d=0
  · simp only [hfd,zero_div,zero_mul]
  · rw [inverseResidue_unit q d (hf d hfd)]

end MissingLinnik

end

/- MissingLinnik.UnitConvolution -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

noncomputable def groupConvolution {G : Type*} [Group G] [Fintype G] (W V : G → ℝ) (a : G) : ℝ :=
  ∑ u,W u*V (u⁻¹*a)

theorem groupConvolution_nonneg {G : Type*} [Group G] [Fintype G] (W V : G → ℝ)
    (hW : ∀ u,0≤W u) (hV : ∀ u,0≤V u) (a : G) : 0≤groupConvolution W V a := by
  exact Finset.sum_nonneg (fun u _ => mul_nonneg (hW u) (hV _))

theorem residue_cubic_norm {q : ℕ} [NeZero q] (W : (ZMod q)ˣ → ℝ)
    (hW : ∀ u,0≤W u) (a : (ZMod q)ˣ) :
    ‖∑ χ : DirichletCharacter ℂ q, star (χ (a:ZMod q))*(residueCoefficient W χ)^3‖ =
      q.totient*groupConvolution W (groupConvolution W W) a := by
  rw [residue_cubic_identity]
  have he : (∑ u,∑ v,∑ z : (ZMod q)ˣ, if u*v*z=a then (W u:ℂ)*W v*W z else 0) =
      ((groupConvolution W (groupConvolution W W) a):ℂ) := by
    have hcond (u v z : (ZMod q)ˣ) : u*v*z=a ↔ z=(u*v)⁻¹*a := by
      exact eq_inv_mul_iff_mul_eq.symm
    simp only [hcond,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [groupConvolution,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_inv_rev,mul_assoc]
  rw [he]
  have hh : 0≤(q.totient:ℝ)*groupConvolution W (groupConvolution W W) a :=
    mul_nonneg (Nat.cast_nonneg _) (groupConvolution_nonneg W _ hW (groupConvolution_nonneg W W hW hW) a)
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]

theorem unitArithmeticMass_box_convolution {q : ℕ} [NeZero q]
    (f g : ArithmeticFunction ℝ) (hf : ∀ n,f n≠0 → n.Coprime q)
    (hfn : ∀ n,0≤f n) (hgn : ∀ n,0≤g n) (x y : ℝ) (hx : 1≤x) (hy : 1≤y)
    (a : (ZMod q)ˣ) :
    groupConvolution (unitArithmeticMass f x) (unitArithmeticMass g y) a≤unitArithmeticMass (f*g) (x*y) a := by
  unfold groupConvolution
  rw [unitArithmeticMass_weighted_sum f hf x (fun u => unitArithmeticMass g y (u⁻¹*a)),
    unitArithmeticMass_convolution f g hf]
  have hx0 : 0≤x := by linarith
  have hy0 : 0≤y := by linarith
  have hxy : x≤x*y := by nlinarith
  apply (Finset.sum_le_sum (fun d hd => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (by intro d hd; exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans (Nat.floor_mono hxy)⟩)
      (fun d hd _ => mul_nonneg (div_nonneg (hfn d) (Nat.cast_nonneg _)) (unitArithmeticMass_nonneg g hgn _ _)))
  have hd0 : (0:ℝ)<d := by exact_mod_cast (mem_Icc.mp hd).1
  have hdx : (d:ℝ)≤x := (show (d:ℝ)≤Nat.floor x by exact_mod_cast (mem_Icc.mp hd).2).trans (Nat.floor_le hx0)
  have hscale : y≤x*y/(d:ℝ) := (le_div_iff₀ hd0).mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left (unitArithmeticMass_mono g hgn y (x*y/d) hscale _)
    (div_nonneg (hfn d) hd0.le)

theorem unitArithmeticMass_cube_bound {q : ℕ} [NeZero q]
    (f : ArithmeticFunction ℝ) (hf : ∀ n,f n≠0 → n.Coprime q)
    (hfn : ∀ n,0≤f n) (x : ℝ) (hx : 1≤x) (a : (ZMod q)ˣ) :
    groupConvolution (unitArithmeticMass f x)
      (groupConvolution (unitArithmeticMass f x) (unitArithmeticMass f x)) a≤unitArithmeticMass (f*f*f) (x^3) a := by
  have hfirst : groupConvolution (unitArithmeticMass f x)
      (groupConvolution (unitArithmeticMass f x) (unitArithmeticMass f x)) a≤
      groupConvolution (unitArithmeticMass f x) (unitArithmeticMass (f*f) (x*x)) a := by
    apply Finset.sum_le_sum
    intro u hu
    exact mul_le_mul_of_nonneg_left (unitArithmeticMass_box_convolution f f hf hfn hfn x x hx hx _)
      (unitArithmeticMass_nonneg f hfn x u)
  have hsecond := unitArithmeticMass_box_convolution f (f*f) hf hfn
    (arithmetic_mul_nonneg f f hfn hfn) x (x*x) hx (by nlinarith) a
  apply hfirst.trans
  convert hsecond using 1 <;> congr 1 <;> (first | rfl | ring)

end MissingLinnik

end

/- MissingLinnik.UnitPairWeights -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

theorem unitArithmeticMass_eq_sum {q : ℕ} [NeZero q] (f : ArithmeticFunction ℝ)
    (hf : ∀ n,f n≠0 → n.Coprime q) (x : ℝ) (u : (ZMod q)ˣ) :
    unitArithmeticMass f x u=∑ n ∈ Icc 1 (Nat.floor x), if unitResidue q n=u then f n/(n:ℝ) else 0 := by
  unfold unitArithmeticMass arithmeticClassSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hfn : f n=0
  · simp [hfn]
  · simp only [modEq_unitResidue q n (hf n hfn)]

noncomputable def unitPairMass {q : ℕ} (f : ArithmeticFunction ℝ) (x : ℝ)
    (u v : (ZMod q)ˣ) : ℝ :=
  ∑ d ∈ Icc 1 (Nat.floor x), if unitResidue q d=u then f d/(d:ℝ)*unitArithmeticMass f (x/d) v else 0

theorem unitPairMass_nonneg {q : ℕ} (f : ArithmeticFunction ℝ) (hf : ∀ n,0≤f n)
    (x : ℝ) (u v : (ZMod q)ˣ) : 0≤unitPairMass f x u v := by
  apply Finset.sum_nonneg
  intro d hd
  split_ifs
  · exact mul_nonneg (div_nonneg (hf d) (Nat.cast_nonneg _)) (unitArithmeticMass_nonneg f hf _ _)
  · exact le_rfl

theorem unitPairMass_le {q : ℕ} [NeZero q] (f : ArithmeticFunction ℝ)
    (hf : ∀ n,f n≠0 → n.Coprime q) (hfn : ∀ n,0≤f n)
    (x : ℝ) (hx : 0≤x) (u v : (ZMod q)ˣ) :
    unitPairMass f x u v≤unitArithmeticMass f x u*unitArithmeticMass f x v := by
  rw [unitArithmeticMass_eq_sum f hf x u,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hd1 : (1:ℝ)≤d := by exact_mod_cast (mem_Icc.mp hd).1
  by_cases hdu : unitResidue q d=u
  · simp only [hdu,ite_true]
    exact mul_le_mul_of_nonneg_left (unitArithmeticMass_mono f hfn (x/d) x (div_le_self hx hd1) v)
      (div_nonneg (hfn d) (Nat.cast_nonneg _))
  · simp only [hdu,ite_false,zero_mul,le_refl]

theorem unitPairMass_convolution {q : ℕ} [NeZero q] (f : ArithmeticFunction ℝ)
    (hf : ∀ n,f n≠0 → n.Coprime q) (x : ℝ) (a : (ZMod q)ˣ) :
    unitArithmeticMass (f*f) x a=∑ u,unitPairMass f x u (u⁻¹*a) := by
  rw [unitArithmeticMass_convolution f f hf]
  unfold unitPairMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp

theorem pair_mass_reindex {G : Type*} [Group G] [Fintype G]
    (V : G → G → ℝ) (H : G → ℝ) :
    (∑ a,(∑ u,V u (u⁻¹*a))*H a)=∑ u,∑ v,V u v*H (u*v) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  have hh := Equiv.sum_comp (Equiv.mulLeft u) (fun a => V u (u⁻¹*a)*H a)
  simpa only [Equiv.coe_mulLeft,inv_mul_cancel_left] using hh.symm

theorem unitPairMass_weighted_sum {q : ℕ} [NeZero q] (f : ArithmeticFunction ℝ)
    (hf : ∀ n,f n≠0 → n.Coprime q) (x : ℝ) (H : (ZMod q)ˣ → ℝ) :
    (∑ a,unitArithmeticMass (f*f) x a*H a)=∑ u,∑ v,unitPairMass f x u v*H (u*v) := by
  simp_rw [unitPairMass_convolution f hf]
  exact pair_mass_reindex (unitPairMass f x) H

theorem real_character_sum_units {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℝ q) (hψ : ψ≠1) :
    (∑ u : (ZMod q)ˣ, ψ (u:ZMod q))=0 := by
  obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp hψ
  apply eq_zero_of_mul_eq_self_left hb
  have hh := Equiv.sum_comp (Equiv.mulLeft b) (fun u : (ZMod q)ˣ => ψ (u:ZMod q))
  simpa only [Equiv.coe_mulLeft,Units.val_mul,map_mul,Finset.mul_sum] using hh

end MissingLinnik

end

/- MissingLinnik.GeometricTail -/
section

namespace MissingLinnik

open Finset

theorem weighted_tail_four_power (a : ℕ → ℝ) (C : ℝ) (hC : 0≤C) (R : ℕ) (hR : 1≤R)
    (ha : ∀ n, 0≤a n)
    (hsum : ∀ k : ℕ, (∑ n ∈ Ioc 0 (R^2*4^k), a n)≤C*(R:ℝ)*(2:ℝ)^k) (k : ℕ) :
    (∑ n ∈ Ioc (R^2) (R^2*4^k), a n/(n:ℝ))≤4*C/(R:ℝ)*(1-(2:ℝ)⁻¹^k) := by
  have hR0 : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : R^2*4^k≤R^2*4^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hstart : R^2≤R^2*4^k := Nat.le_mul_of_pos_right _ (by positivity)
    have hsplit := Finset.sum_Ioc_consecutive (f := fun n : ℕ => a n/(n:ℝ)) hstart hpow
    have htail : (∑ n ∈ Ioc (R^2*4^k) (R^2*4^(k+1)), a n/(n:ℝ))≤
        (C*(R:ℝ)*(2:ℝ)^(k+1))/((R:ℝ)^2*(4:ℝ)^k) := by
      calc
        _ ≤ ∑ n ∈ Ioc (R^2*4^k) (R^2*4^(k+1)), a n/((R:ℝ)^2*(4:ℝ)^k) := by
          apply Finset.sum_le_sum
          intro n hn
          apply div_le_div_of_nonneg_left (ha n) (by positivity)
          exact_mod_cast (mem_Ioc.mp hn).1.le
        _ = (∑ n ∈ Ioc (R^2*4^k) (R^2*4^(k+1)), a n)/((R:ℝ)^2*(4:ℝ)^k) := by rw [Finset.sum_div]
        _ ≤ (∑ n ∈ Ioc 0 (R^2*4^(k+1)), a n)/((R:ℝ)^2*(4:ℝ)^k) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
          · intro n hn hn'; exact ha n
        _ ≤ _ := div_le_div_of_nonneg_right (hsum (k+1)) (by positivity)
    have he : 4*C/(R:ℝ)*(1-(2:ℝ)⁻¹^k)+
        (C*(R:ℝ)*(2:ℝ)^(k+1))/((R:ℝ)^2*(4:ℝ)^k)=
        4*C/(R:ℝ)*(1-(2:ℝ)⁻¹^(k+1)) := by
      have h4 : (4:ℝ)^k=((2:ℝ)^k)^2 := by rw [pow_two,← mul_pow]; norm_num
      rw [h4]
      simp only [pow_succ,inv_pow]
      field_simp
      ring
    rw [← hsplit]
    exact (add_le_add ih htail).trans he.le

theorem weighted_tail_of_sqrt_growth (a : ℕ → ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ n, 0≤a n) (R : ℕ) (hR : 1≤R)
    (hsmall : ∀ n≤R^2, a n=0)
    (hsum : ∀ N : ℕ, (∑ n ∈ Ioc 0 N, a n)≤C*Real.sqrt N) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a n/(n:ℝ))≤4*C/(R:ℝ) := by
  have hs (k : ℕ) : (∑ n ∈ Ioc 0 (R^2*4^k), a n)≤C*(R:ℝ)*(2:ℝ)^k := by
    have hh := hsum (R^2*4^k)
    have he : Real.sqrt ((R^2*4^k:ℕ):ℝ)=(R:ℝ)*(2:ℝ)^k := by
      push_cast
      have h4 : (4:ℝ)^k=((2:ℝ)^k)^2 := by rw [pow_two,← mul_pow]; norm_num
      rw [h4,← mul_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]
    rw [he] at hh
    convert hh using 1 <;> (first | rfl | ring)
  have hN : N≤R^2*4^N := (Nat.lt_pow_self (by omega : 1<4)).le.trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hh := weighted_tail_four_power a C hC R hR ha hs N
  have hzero : (∑ n ∈ Ioc 0 (R^2), a n/(n:ℝ))=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [hsmall n (mem_Ioc.mp hn).2,zero_div]
  have hsplit := Finset.sum_Ioc_consecutive (f := fun n : ℕ => a n/(n:ℝ))
    (Nat.zero_le (R^2)) (Nat.le_mul_of_pos_right (R^2) (by positivity : 0<4^N))
  rw [hzero,zero_add] at hsplit
  rw [hsplit] at hh
  have hsub : (∑ n ∈ Ioc 0 N, a n/(n:ℝ))≤∑ n ∈ Ioc 0 (R^2*4^N), a n/(n:ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hN⟩
    · intro n hn hn'; exact div_nonneg (ha n) (Nat.cast_nonneg _)
  have hp : 0≤(4*C/(R:ℝ))*(2:ℝ)⁻¹^N := by positivity
  nlinarith only [hh,hsub,hp]

end MissingLinnik

end

/- MissingLinnik.RoughPrimePowers -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

noncomputable def roughProperPrimePowerWeight (Y n : ℕ) : ℝ :=
  if IsRough Y n then properPrimePowerWeight n else 0

theorem roughProperPrimePowerWeight_nonneg (Y n : ℕ) : 0≤roughProperPrimePowerWeight Y n := by
  unfold roughProperPrimePowerWeight
  split_ifs <;> positivity [properPrimePowerWeight_nonneg n]

theorem roughProperPrimePowerWeight_le (Y n : ℕ) :
    roughProperPrimePowerWeight Y n≤properPrimePowerWeight n := by
  unfold roughProperPrimePowerWeight
  split_ifs
  · exact le_rfl
  · exact properPrimePowerWeight_nonneg n

theorem roughProperPrimePowerWeight_small (Y n : ℕ) (hn : n≤Y^2) :
    roughProperPrimePowerWeight Y n=0 := by
  by_cases hr : IsRough Y n
  · rw [roughProperPrimePowerWeight,if_pos hr]
    by_cases hp : n.Prime
    · simp [properPrimePowerWeight,hp]
    · rw [properPrimePowerWeight,if_neg hp]
      by_contra hΛ
      obtain ⟨p,k,hp',hk,hpk⟩ := vonMangoldt_ne_zero_iff.mp hΛ
      have hprime : p.Prime := Nat.prime_iff.mpr hp'
      have hk2 : 2≤k := by
        by_contra h
        have hk1 : k=1 := by omega
        rw [hk1,pow_one] at hpk
        exact hp (hpk ▸ hprime)
      have hdiv : p∣n := hpk ▸ dvd_pow_self p hk.ne'
      have hpY : Y<p := by
        by_contra h
        exact hr p (Nat.mem_primesLE.mpr ⟨le_of_not_gt h,hprime⟩) hdiv
      have hpow : p^2≤n := hpk ▸ Nat.pow_le_pow_right hprime.one_le hk2
      nlinarith
  · rw [roughProperPrimePowerWeight,if_neg hr]

theorem rough_proper_prime_power_mass (Y N : ℕ) (hY : 1≤Y) :
    (∑ n ∈ Ioc 0 N, roughProperPrimePowerWeight Y n/(n:ℝ))≤72/(Y:ℝ) := by
  have hh := weighted_tail_of_sqrt_growth (roughProperPrimePowerWeight Y) 18 (by norm_num)
    (roughProperPrimePowerWeight_nonneg Y) Y hY (roughProperPrimePowerWeight_small Y)
    (fun M => by
      apply (Finset.sum_le_sum (fun n _ => roughProperPrimePowerWeight_le Y n)).trans
      rw [sum_properPrimePowerWeight]
      exact psi_sub_theta_le_eighteen_sqrt M) N
  norm_num at hh ⊢
  exact hh

theorem rough_mangoldt_prime_split (Y n : ℕ) :
    roughRestriction Y vonMangoldt n =
      (if n.Prime ∧ Y<n then Real.log n else 0)+roughProperPrimePowerWeight Y n := by
  rw [roughRestriction_apply]
  unfold roughProperPrimePowerWeight properPrimePowerWeight
  have hpR (hp : n.Prime) : IsRough Y n ↔ Y<n := by
    constructor
    · intro hr
      by_contra h
      exact hr n (Nat.mem_primesLE.mpr ⟨le_of_not_gt h,hp⟩) (dvd_refl _)
    · intro hn p hpm hdiv
      have he : p=n := (hp.eq_one_or_self_of_dvd p hdiv).resolve_left (Nat.mem_primesLE.mp hpm).2.ne_one
      have := (Nat.mem_primesLE.mp hpm).1
      omega
  by_cases hp : n.Prime
  · rw [if_pos hp,vonMangoldt_apply_prime hp]
    by_cases hr : IsRough Y n
    · have hn := (hpR hp).mp hr
      rw [if_pos hr,if_pos hr]
      simp only [hp,hn,ite_true,true_and,add_zero]
    · have hn : ¬Y<n := fun h => hr ((hpR hp).mpr h)
      simp only [hr,hp,hn,ite_false,true_and,add_zero]
  · simp only [hp,false_and,ite_false,zero_add]

end MissingLinnik

end

/- MissingLinnik.InducedAntiConcentration -/
section

namespace MissingLinnik

theorem primitiveCharacter_at_large_prime {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℝ q) (p : ℕ) (hp : p.Prime) (hpq : q < p) :
    χ.primitiveCharacter (p:ZMod χ.conductor) = χ (p:ZMod q) := by
  have hcop : p.Coprime q := (hp.coprime_iff_not_dvd).mpr
    (fun h => (Nat.le_of_dvd (NeZero.pos q) h).not_gt hpq)
  have hu := (ZMod.isUnit_iff_coprime p q).mpr hcop
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
    χ.conductor_dvd_level hu.unit
  rw [χ.changeLevel_primitiveCharacter,hu.unit_spec,
    ZMod.cast_natCast χ.conductor_dvd_level] at he
  exact he.symm

theorem induced_negative_prime_bound
    (A : ℕ → ℕ) (hA : AntiConcentrationBounds A)
    (j q : ℕ) (hq : 2 ≤ q) (χ : DirichletCharacter ℝ q) (hχ : χ ≠ 1)
    (x : ℝ) (hx : (q:ℝ)^A j ≤ x)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hlower : ∀ p ∈ P, q < p) (hupper : ∀ p ∈ P, (p:ℝ) ≤ x)
    (hneg : ∀ p ∈ P, χ (p:ZMod q) = -1) :
    (∑ p ∈ P, Real.log p/p) ≤ (1/2+1/((j:ℝ)+1))*Real.log x := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hf : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hfq : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hprimne : χ.primitiveCharacter ≠ 1 := by
    intro he
    have hh := χ.changeLevel_primitiveCharacter
    rw [he,map_one] at hh
    exact hχ hh.symm
  have hxf : (χ.conductor:ℝ)^A j ≤ x :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hfq) _).trans hx
  have hh := hA j χ.conductor hf χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hprimne x hxf
  apply le_trans _ hh
  unfold negativePrimeMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by have := Nat.le_floor (hupper p hp); omega),hprime p hp,?_⟩
    rw [primitiveCharacter_at_large_prime χ p (hprime p hp) (hlower p hp)]
    exact hneg p hp
  · intro p hp _
    exact div_nonneg (Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)) (Nat.cast_nonneg _)

end MissingLinnik

end

/- MissingLinnik.PrimePowerErrors -/
section

namespace MissingLinnik

open Finset ArithmeticFunction
open scoped Classical

theorem single_log_square_of_no_primes (q c Y : ℕ) (hY : 1≤Y) (x : ℝ) (hx : 1≤x)
    (hno : ∀ p : ℕ, p.Prime → (p:ℝ)≤x → ¬Nat.ModEq q p c) :
    arithmeticClassSum (logWeight (logWeight (roughRestriction Y vonMangoldt))) q c x ≤
      72*(Real.log x)^2/(Y:ℝ) := by
  have hsingle : arithmeticClassSum (logWeight (logWeight (roughRestriction Y vonMangoldt))) q c x ≤
      (Real.log x)^2*∑ n ∈ Ioc 0 (Nat.floor x), roughProperPrimePowerWeight Y n/(n:ℝ) := by
    unfold arithmeticClassSum
    rw [Finset.mul_sum]
    have hset : Icc 1 (Nat.floor x)=Ioc 0 (Nat.floor x) := by ext n; simp only [mem_Icc,mem_Ioc]; omega
    rw [hset]
    apply (Finset.sum_le_sum (fun n hn => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n hn _ => by positivity [roughProperPrimePowerWeight_nonneg Y n]))
    obtain ⟨hn,hnq⟩ := Finset.mem_filter.mp hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast (mem_Ioc.mp hn).1
    have hnx : (n:ℝ)≤x := (show (n:ℝ)≤Nat.floor x by exact_mod_cast (mem_Ioc.mp hn).2).trans
      (Nat.floor_le (by linarith))
    have hnp : ¬n.Prime := fun hp => hno n hp hnx hnq
    have he : roughRestriction Y vonMangoldt n=roughProperPrimePowerWeight Y n := by
      rw [rough_mangoldt_prime_split]
      simp only [hnp,false_and,ite_false,zero_add]
    simp only [logWeight_apply,he]
    have hln : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp hn).1)
    have hl := Real.log_le_log hn0 hnx
    have hsq : (Real.log (n:ℝ))^2≤(Real.log x)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hsq
      (div_nonneg (roughProperPrimePowerWeight_nonneg Y n) hn0.le)
    convert hm using 1 <;> (first | rfl | ring)
  have hh := mul_le_mul_of_nonneg_left (rough_proper_prime_power_mass Y (Nat.floor x) hY) (sq_nonneg (Real.log x))
  apply hsingle.trans
  convert hh using 1 <;> (first | rfl | ring)

noncomputable def negativeRoughMass {q : ℕ} (χ : DirichletCharacter ℝ q) (Y : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 (Nat.floor x)).filter (fun n : ℕ => χ (n:ZMod q)=-1), roughRestriction Y vonMangoldt n/(n:ℝ)

theorem negative_rough_mass_bound (A : ℕ → ℕ) (hA : AntiConcentrationBounds A)
    (q Y : ℕ) (hq : 2≤q) (hqY : q≤Y) (χ : DirichletCharacter ℝ q) (hχ : χ≠1)
    (x : ℝ) (hx : (q:ℝ)^A 7≤x) :
    negativeRoughMass χ Y x≤(5/8:ℝ)*Real.log x+72/(Y:ℝ) := by
  let P := ((Icc 1 (Nat.floor x)).filter (fun n => n.Prime ∧ Y<n ∧ χ (n:ZMod q)=-1))
  have hx0 : 0≤x := (pow_nonneg (Nat.cast_nonneg q) _).trans hx
  have hp := induced_negative_prime_bound A hA 7 q hq χ hχ x hx P
    (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun p hp => hqY.trans_lt (Finset.mem_filter.mp hp).2.2.1)
    (fun p hp => (show (p:ℝ)≤Nat.floor x by exact_mod_cast (mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le hx0))
    (fun p hp => (Finset.mem_filter.mp hp).2.2.2)
  norm_num at hp
  have hsplit : negativeRoughMass χ Y x =
      (∑ p ∈ P, Real.log p/(p:ℝ))+
      ∑ n ∈ (Icc 1 (Nat.floor x)).filter (fun n : ℕ => χ (n:ZMod q)=-1), roughProperPrimePowerWeight Y n/(n:ℝ) := by
    unfold negativeRoughMass
    rw [Finset.sum_filter,Finset.sum_filter]
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [rough_mangoldt_prime_split]
    split_ifs <;> first | (solve | ring) | tauto
  have hproper : (∑ n ∈ (Icc 1 (Nat.floor x)).filter (fun n : ℕ => χ (n:ZMod q)=-1), roughProperPrimePowerWeight Y n/(n:ℝ))≤72/(Y:ℝ) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n hn _ => div_nonneg (roughProperPrimePowerWeight_nonneg Y n) (Nat.cast_nonneg _))).trans
    have hset : Icc 1 (Nat.floor x)=Ioc 0 (Nat.floor x) := by ext n; simp only [mem_Icc,mem_Ioc]; omega
    rw [hset]
    exact rough_proper_prime_power_mass Y (Nat.floor x) (by omega)
  rw [hsplit]
  linarith

end MissingLinnik

end

/- MissingLinnik.CharacterEnergy -/
section

namespace MissingLinnik

open scoped BigOperators

end MissingLinnik

end

/- MissingLinnik.SpectralConcentration -/
section

namespace MissingLinnik

open Classical

theorem spectral_concentration {C : Type*} [Fintype C]
    (b v : C → ℂ) (c₀ : C) (τ : C → C)
    (hb₀ : b c₀ = 1) (hv₀ : v c₀ = 1)
    (hv : ∀ c, ‖v c‖ ≤ 1)
    (hτ : ∀ c, τ (τ c) = c) (hτ₀ : τ c₀ = c₀)
    (hconj : ∀ c, b (τ c) = star (b c))
    (henergy : ∑ c, ‖b c‖^2 ≤ 201/100)
    (hcube : ‖∑ c, v c * (b c)^3‖ ≤ 1/100) :
    ∃ c, c ≠ c₀ ∧ 19/20 < ‖b c‖ ∧ τ c = c := by
  let s := Finset.univ.erase c₀
  have hs₀ : c₀ ∈ (Finset.univ : Finset C) := Finset.mem_univ _
  have h₂ : ∑ c ∈ s, ‖b c‖^2 ≤ 101/100 := by
    have hh := Finset.sum_erase_add (s := Finset.univ) (fun c => ‖b c‖^2) hs₀
    simp only [hb₀, norm_one, one_pow] at hh
    dsimp only [s]
    linarith
  have h₃ : 99/100 ≤ ∑ c ∈ s, ‖b c‖^3 := by
    have he := Finset.sum_erase_add (s := Finset.univ) (fun c => v c * (b c)^3) hs₀
    simp only [hb₀, hv₀, one_pow, mul_one] at he
    have hnorm : ‖∑ c ∈ s, v c * (b c)^3‖ ≤ ∑ c ∈ s, ‖b c‖^3 := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro c _
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (hv c)
    have htri := norm_sub_le (∑ c, v c * (b c)^3) (∑ c ∈ s, v c * (b c)^3)
    have hone : (∑ c, v c * (b c)^3) - (∑ c ∈ s, v c * (b c)^3) = 1 := by
      change (∑ c, v c * (b c)^3) - (∑ c ∈ Finset.univ.erase c₀, v c * (b c)^3) = 1
      rw [← he]
      ring
    rw [hone, norm_one] at htri
    linarith
  have hex : ∃ c ∈ s, 19/20 < ‖b c‖ := by
    by_contra! hh
    have hterm : ∀ c ∈ s, ‖b c‖^3 ≤ (19/20)*‖b c‖^2 := by
      intro c hc
      nlinarith [mul_le_mul_of_nonneg_right (hh c hc) (sq_nonneg ‖b c‖)]
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    linarith
  obtain ⟨c, hc, hlarge⟩ := hex
  have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
  refine ⟨c, hne, hlarge, ?_⟩
  by_contra hnotfixed
  have hτne : τ c ≠ c₀ := by
    intro hh
    have := congrArg τ hh
    rw [hτ, hτ₀] at this
    exact hne this
  have hsub : ({c, τ c} : Finset C) ⊆ s := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hc
    · exact Finset.mem_erase.mpr ⟨hτne, Finset.mem_univ _⟩
  have hp := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c => ‖b c‖^2) hsub
    (fun i _ _ => sq_nonneg ‖b i‖)
  simp only [Finset.sum_pair (Ne.symm hnotfixed), hconj, norm_star] at hp
  nlinarith [sq_nonneg (‖b c‖ - 19/20)]

end MissingLinnik

end

/- MissingLinnik.SignExclusion -/
section

namespace MissingLinnik

open Classical

theorem negative_mass_identity {I : Type*} [Fintype I]
    (w a : I → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    2 * (∑ i ∈ Finset.univ.filter (fun i => a i = -1), w i) =
      (∑ i, w i) - (∑ i, w i * a i) := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases ha i with hi | hi <;> norm_num [hi] <;> (first | rfl | ring)

theorem negative_symmetry_mass_bound {I : Type*} [Fintype I]
    (w u : I → ℝ) (v : I → I → ℝ) (a : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ w i)
    (hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ w i * w j)
    (ha : ∀ i, a i = 1 ∨ a i = -1) :
    (∑ i ∈ Finset.univ.filter (fun i => a i = -1), u i) +
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => a i * a j = -1), v i j) ≤
      3 * (∑ i ∈ Finset.univ.filter (fun i => a i = -1), w i) := by
  classical
  let m : I → ℝ := fun i => if a i = -1 then w i else 0
  have hs : (∑ i, if a i = -1 then u i else 0) ≤ ∑ i, m i := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> simp_all [m, (hu i).2]
  have hp (i j : I) :
      (if a i * a j = -1 then v i j else 0) ≤ m i * w j + w i * m j := by
    rcases ha i with hi | hi <;> rcases ha j with hj | hj <;>
      norm_num [m, hi, hj] <;> nlinarith [(hv i j).2, mul_nonneg (hw i) (hw j)]
  have hps := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hp i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hmass, mul_one, one_mul] at hps
  simp only [Finset.sum_filter]
  change _ ≤ 3 * ∑ i, m i
  linarith

theorem negative_symmetry_mass_identity {I : Type*} [Fintype I]
    (u : I → ℝ) (v : I → I → ℝ) (a : I → ℝ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) :
    2 * ((∑ i ∈ Finset.univ.filter (fun i => a i = -1), u i) +
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => a i * a j = -1), v i j)) =
      (∑ i, u i) + (∑ i, ∑ j, v i j) -
      ((∑ i, u i * a i) + (∑ i, ∑ j, v i j * (a i * a j))) := by
  classical
  have hs := negative_mass_identity u a ha
  have hp (i : I) := negative_mass_identity (v i) (fun j => a i * a j) (by
    intro j
    rcases ha i with hi | hi <;> rcases ha j with hj | hj <;> simp [hi, hj])
  have hps := congrArg (fun f : I → ℝ => ∑ i, f i) (funext hp)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hps
  linarith

theorem positive_sign_excluded {I : Type*} [Fintype I]
    (w u : I → ℝ) (v : I → I → ℝ) (a : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ w i)
    (hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ w i * w j)
    (ha : ∀ i, a i = 1 ∨ a i = -1)
    (htotal : 9/10 ≤ (∑ i, u i) + (∑ i, ∑ j, v i j))
    (hsigned : (∑ i, u i * a i) + (∑ i, ∑ j, v i j * (a i * a j)) ≤ 1/10) :
    (∑ i, w i * a i) ≤ 3/4 := by
  have hbound := negative_symmetry_mass_bound w u v a hw hmass hu hv ha
  have hsym := negative_symmetry_mass_identity u v a ha
  have hmassneg := negative_mass_identity w a ha
  rw [hmass] at hmassneg
  linarith

theorem negative_mass_of_large_abs_bias {I : Type*} [Fintype I]
    (w a : I → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hmass : ∑ i, w i = 1)
    (hpositive : (∑ i, w i * a i) ≤ 3/4)
    (hlarge : 19/20 < |∑ i, w i * a i|) :
    39/40 < ∑ i ∈ Finset.univ.filter (fun i => a i = -1), w i := by
  have hid := negative_mass_identity w a ha
  rw [hmass] at hid
  rcases lt_abs.mp hlarge with h | h <;> linarith

end MissingLinnik

end

/- MissingLinnik.LinnikKernel -/
section

namespace MissingLinnik

open Classical

theorem finite_linnik_contradiction {I C : Type*} [Fintype I] [Fintype C]
    (χ : C → I → ℂ) (w u : I → ℝ) (v : I → I → ℝ)
    (phase : C → ℂ) (c₀ : C) (τ : C → C)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ w i)
    (hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ w i * w j)
    (hprincipal : finiteCoefficient χ w c₀ = 1)
    (hphase₀ : phase c₀ = 1) (hphase : ∀ c, ‖phase c‖ ≤ 1)
    (hτ : ∀ c, τ (τ c) = c) (hτ₀ : τ c₀ = c₀)
    (hconj : ∀ c i, χ (τ c) i = star (χ c i))
    (henergy : ∑ c, ‖finiteCoefficient χ w c‖^2 ≤ 201/100)
    (hcube : ‖∑ c, phase c * (finiteCoefficient χ w c)^3‖ ≤ 1/100)
    (htotal : 9/10 ≤ (∑ i, u i) + (∑ i, ∑ j, v i j))
    (hreal : ∀ c, c ≠ c₀ → τ c = c → ∃ a : I → ℝ,
      (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, χ c i = (a i : ℂ)) ∧
      ((∑ i, u i * a i) + (∑ i, ∑ j, v i j * (a i * a j)) ≤ 1/10) ∧
      (∑ i ∈ Finset.univ.filter (fun i => a i = -1), w i) ≤ 3/4) : False := by
  obtain ⟨c, hc, hlarge, hfixed⟩ := spectral_concentration
    (finiteCoefficient χ w) phase c₀ τ hprincipal hphase₀ hphase hτ hτ₀
    (finiteCoefficient_star χ w τ hconj) henergy hcube
  obtain ⟨a, ha, hχ, hsigned, hanti⟩ := hreal c hc hfixed
  have hb : finiteCoefficient χ w c = ((∑ i, w i * a i : ℝ) : ℂ) := by
    simp only [finiteCoefficient, hχ, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hb, Complex.norm_real, Real.norm_eq_abs] at hlarge
  have hpositive := positive_sign_excluded w u v a hw hmass hu hv ha htotal hsigned
  have hnegative := negative_mass_of_large_abs_bias w a ha hmass hpositive hlarge
  linarith

end MissingLinnik

end

/- MissingLinnik.RealCharacterExtraction -/
section

namespace MissingLinnik

theorem star_fixed_character_im {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : star χ = χ) (x : ZMod q) : (χ x).im = 0 := by
  have hh := congrArg (fun c : DirichletCharacter ℂ q => (c x).im) hχ
  simp only [MulChar.star_apply,RCLike.star_def,Complex.conj_im] at hh
  linarith

noncomputable def realCharacterOfStarFixed {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : star χ = χ) : DirichletCharacter ℝ q where
  toFun := fun x => (χ x).re
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [map_mul,Complex.mul_re,star_fixed_character_im χ hχ,mul_zero,sub_zero]
  map_nonunit' := by
    intro x hx
    simp [MulChar.map_nonunit χ hx]

theorem realCharacterOfStarFixed_cast {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : star χ = χ) (x : ZMod q) :
    (realCharacterOfStarFixed χ hχ x:ℂ) = χ x := by
  apply Complex.ext
  · rfl
  · exact (star_fixed_character_im χ hχ x).symm

theorem realCharacterOfStarFixed_nonprincipal {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : star χ = χ) (hn : χ ≠ 1) :
    realCharacterOfStarFixed χ hχ ≠ 1 := by
  intro he
  apply hn
  ext1 u
  rw [← realCharacterOfStarFixed_cast χ hχ u,he]
  simp

end MissingLinnik

end

/- MissingLinnik.ResidueContradiction -/
section

namespace MissingLinnik

open Classical

theorem residue_linnik_contradiction {q : ℕ} [NeZero q]
    (w u : (ZMod q)ˣ → ℝ) (v : (ZMod q)ˣ → (ZMod q)ˣ → ℝ)
    (a : (ZMod q)ˣ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ w i)
    (hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ w i * w j)
    (hmax : ∀ i, q.totient * w i ≤ 201/100)
    (hcube : ‖∑ χ : DirichletCharacter ℂ q,
      star (χ (a : ZMod q)) * (residueCoefficient w χ)^3‖ ≤ 1/100)
    (htotal : 9/10 ≤ (∑ i, u i) + (∑ i, ∑ j, v i j))
    (hsigned : ∀ ψ : DirichletCharacter ℝ q, ψ ≠ 1 →
      ((∑ i, u i * ψ (i : ZMod q)) +
       (∑ i, ∑ j, v i j * (ψ (i : ZMod q) * ψ (j : ZMod q)))) ≤ 1/10)
    (hanti : ∀ ψ : DirichletCharacter ℝ q, ψ ≠ 1 →
      (∑ i ∈ Finset.univ.filter (fun i : (ZMod q)ˣ => ψ (i : ZMod q) = -1), w i) ≤ 3/4) :
    False := by
  apply finite_linnik_contradiction (fun χ i => χ (i : ZMod q)) w u v
    (fun χ => star (χ (a : ZMod q))) (1 : DirichletCharacter ℂ q) star
    hw hmass hu hv
  · simpa only [residueCoefficient, hmass, Complex.ofReal_one] using residueCoefficient_principal w
  · simp
  · intro χ
    rw [norm_star]
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity a)).le
  · exact star_star
  · exact star_one _
  · intro χ i
    exact MulChar.star_apply χ (i : ZMod q)
  · simpa only [residueCoefficient, hmass, mul_one] using residue_energy_bound w (201/100) hw hmax
  · exact hcube
  · exact htotal
  · intro χ hχ hfixed
    let ψ := realCharacterOfStarFixed χ hfixed
    have hψ : ψ ≠ 1 := realCharacterOfStarFixed_nonprincipal χ hfixed hχ
    refine ⟨fun i => ψ (i : ZMod q), ?_, ?_, hsigned ψ hψ, hanti ψ hψ⟩
    · intro i
      rcases real_character_quadratic ψ (i : ZMod q) with hz | hp | hn
      · exact ((MulChar.apply_ne_zero_iff.mpr i.isUnit) hz).elim
      · exact Or.inl hp
      · exact Or.inr hn
    · intro i
      exact (realCharacterOfStarFixed_cast χ hfixed (i : ZMod q)).symm

end MissingLinnik

end

/- MissingLinnik.ResidueNormalization -/
section

namespace MissingLinnik

open scoped Classical

theorem residueCoefficient_div {q : ℕ} [NeZero q] (W : (ZMod q)ˣ → ℝ) (M : ℝ)
    (χ : DirichletCharacter ℂ q) :
    residueCoefficient (fun i => W i/M) χ=residueCoefficient W χ/(M:ℂ) := by
  unfold residueCoefficient finiteCoefficient
  simp only [Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div]

theorem residue_cubic_div {q : ℕ} [NeZero q] (W : (ZMod q)ˣ → ℝ) (M : ℝ)
    (a : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, star (χ (a:ZMod q))*(residueCoefficient (fun i => W i/M) χ)^3)=
      (∑ χ : DirichletCharacter ℂ q, star (χ (a:ZMod q))*(residueCoefficient W χ)^3)/(M:ℂ)^3 := by
  simp only [residueCoefficient_div,div_pow,← mul_div_assoc,← Finset.sum_div]

theorem residue_contradiction_of_raw_bounds {q : ℕ} [NeZero q]
    (W U : (ZMod q)ˣ → ℝ) (V : (ZMod q)ˣ → (ZMod q)ˣ → ℝ)
    (a : (ZMod q)ˣ) (L M : ℝ) (hL : 0<L)
    (hMl : (999/1000:ℝ)*L≤M) (hMu : M≤(1001/1000:ℝ)*L)
    (hW : ∀ i, 0≤W i) (hmass : ∑ i, W i=M)
    (hU : ∀ i, 0≤U i ∧ U i≤L*W i)
    (hV : ∀ i j, 0≤V i j ∧ V i j≤W i*W j)
    (hmax : ∀ i, q.totient*W i≤(2001/1000:ℝ)*L)
    (hcube : ‖∑ χ : DirichletCharacter ℂ q, star (χ (a:ZMod q))*(residueCoefficient W χ)^3‖≤L^3/1000)
    (htotal : (999/1000:ℝ)*L^2≤(∑ i,U i)+(∑ i,∑ j,V i j))
    (hsigned : ∀ ψ : DirichletCharacter ℝ q, ψ≠1 →
      (∑ i,U i*ψ (i:ZMod q))+(∑ i,∑ j,V i j*(ψ (i:ZMod q)*ψ (j:ZMod q)))≤L^2/1000)
    (hanti : ∀ ψ : DirichletCharacter ℝ q, ψ≠1 →
      (∑ i ∈ Finset.univ.filter (fun i : (ZMod q)ˣ => ψ (i:ZMod q)=-1), W i)≤(313/500:ℝ)*L) : False := by
  let T := max L M
  have hM : 0<M := by linarith
  have hT : 0<T := hL.trans_le (le_max_left _ _)
  have hTL : L≤T := le_max_left _ _
  have hTM : M≤T := le_max_right _ _
  have hTu : T≤(1001/1000:ℝ)*L := max_le (by linarith) hMu
  have hP : 0<T*M := mul_pos hT hM
  have hPl : (999/1000:ℝ)*L^2≤T*M := by nlinarith [mul_le_mul hTL hMl (by linarith : 0≤(999/1000:ℝ)*L) hT.le]
  have hPu : T*M≤((1001/1000:ℝ)^2)*L^2 := by nlinarith [mul_le_mul hTu hMu hM.le (by positivity : 0≤(1001/1000:ℝ)*L)]
  apply residue_linnik_contradiction (fun i => W i/M) (fun i => U i/(T*M))
    (fun i j => V i j/(T*M)) a
  · intro i; exact div_nonneg (hW i) hM.le
  · rw [← Finset.sum_div,hmass,div_self hM.ne']
  · intro i
    refine ⟨div_nonneg (hU i).1 hP.le,?_⟩
    apply (div_le_iff₀ hP).mpr
    have he : W i/M*(T*M)=T*W i := by field_simp <;> (first | rfl | ring)
    rw [he]
    exact (hU i).2.trans (mul_le_mul_of_nonneg_right hTL (hW i))
  · intro i j
    refine ⟨div_nonneg (hV i j).1 hP.le,?_⟩
    apply (div_le_iff₀ hP).mpr
    have he : W i/M*(W j/M)*(T*M)=W i*W j*(T/M) := by field_simp <;> (first | rfl | ring)
    rw [he]
    have hratio : 1≤T/M := (le_div_iff₀ hM).mpr (by simpa)
    exact (hV i j).2.trans (by nlinarith [mul_le_mul_of_nonneg_left hratio (mul_nonneg (hW i) (hW j))])
  · intro i
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hM).mpr
    have hh := hmax i
    nlinarith only [hh,hMl,hL]
  · rw [residue_cubic_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
    apply (div_le_iff₀ (show 0<M^3 by positivity)).mpr
    have hm3 := pow_le_pow_left₀ (by positivity : 0≤(999/1000:ℝ)*L) hMl 3
    have hL3 : 0≤L^3 := by positivity
    nlinarith only [hcube,hm3,hL3]
  · simp only [← Finset.sum_div,← add_div]
    apply (le_div_iff₀ hP).mpr
    have hL2 := sq_nonneg L
    nlinarith only [htotal,hPu,hL2]
  · intro ψ hψ
    simp only [div_mul_eq_mul_div,← Finset.sum_div,← add_div]
    apply (div_le_iff₀ hP).mpr
    have hh := hsigned ψ hψ
    have hL2 := sq_nonneg L
    nlinarith only [hh,hPl,hL2]
  · intro ψ hψ
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hM).mpr
    have hh := hanti ψ hψ
    nlinarith only [hh,hMl,hL]

end MissingLinnik

end

/- MissingLinnik.UnitRawWeights -/
section

namespace MissingLinnik
open Finset ArithmeticFunction
open scoped Classical

theorem logWeight_nonneg (f : ArithmeticFunction ℝ) (hf : ∀ n,0≤f n) :
    ∀ n,0≤logWeight f n := by
  intro n
  by_cases hn : n=0
  · simp [hn]
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))) (hf n)

theorem unitArithmeticMass_log_le {q : ℕ} (f : ArithmeticFunction ℝ)
    (hf : ∀ n,0≤f n) (x : ℝ) (hx : 1≤x) (u : (ZMod q)ˣ) :
    unitArithmeticMass (logWeight f) x u≤Real.log x*unitArithmeticMass f x u := by
  unfold unitArithmeticMass arithmeticClassSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hnx : (n:ℝ)≤x := (show (n:ℝ)≤Nat.floor x by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le (by linarith))
  have hh := mul_le_mul_of_nonneg_right (Real.log_le_log hn0 hnx) (div_nonneg (hf n) hn0.le)
  simpa only [logWeight_apply,mul_div_assoc] using hh

theorem rough_unit_mass_total {q : ℕ} [NeZero q] (Y : ℕ) (hqY : q≤Y) (x : ℝ) :
    (∑ u : (ZMod q)ˣ,unitArithmeticMass (roughRestriction Y vonMangoldt) x u)=roughMangoldtMass Y x := by
  rw [unitArithmeticMass_total _ (roughRestriction_support_coprime q Y (NeZero.pos q) hqY)]
  simp only [roughRestriction_mangoldt_div]
  unfold roughMangoldtMass
  rw [sum_Icc_zero_eq_one (roughMangoldtCoefficient_zero Y)]

theorem unit_two_mass_weighted {q : ℕ} [NeZero q] (f : ArithmeticFunction ℝ)
    (hf : ∀ n,f n≠0 → n.Coprime q) (x : ℝ) (H : (ZMod q)ˣ → ℝ) :
    (∑ u,unitArithmeticMass (logWeight f) x u*H u)+
      (∑ u,∑ v,unitPairMass f x u v*H (u*v))=
        ∑ u,unitArithmeticMass (twoKernel f) x u*H u := by
  rw [← unitPairMass_weighted_sum f hf,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [twoKernel,unitArithmeticMass,arithmeticClassSum_add,add_mul]

theorem rough_negative_unit_mass {q : ℕ} [NeZero q] (Y : ℕ) (hqY : q≤Y)
    (x : ℝ) (ψ : DirichletCharacter ℝ q) :
    (∑ u ∈ univ.filter (fun u : (ZMod q)ˣ => ψ (u:ZMod q)=-1),
      unitArithmeticMass (roughRestriction Y vonMangoldt) x u)=negativeRoughMass ψ Y x := by
  have hf := roughRestriction_support_coprime q Y (NeZero.pos q) hqY
  rw [Finset.sum_filter]
  have he : (∑ u : (ZMod q)ˣ,if ψ (u:ZMod q)=-1 then unitArithmeticMass (roughRestriction Y vonMangoldt) x u else 0)=
      ∑ u : (ZMod q)ˣ,unitArithmeticMass (roughRestriction Y vonMangoldt) x u*(if ψ (u:ZMod q)=-1 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro u hu
    split_ifs <;> simp
  rw [he,unitArithmeticMass_weighted_sum _ hf]
  unfold negativeRoughMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hfn : roughRestriction Y vonMangoldt n=0
  · simp [hfn]
  · rw [unitResidue_coe q n (hf n hfn)]
    split_ifs <;> simp

theorem rough_signed_two_bound (q k : ℕ) [NeZero q] (hq : 2≤q) (hk : 1≤k)
    (x : ℝ) (hx : 1≤x) (ψ : DirichletCharacter ℝ q) (hψ : ψ≠1) :
    (∑ u : (ZMod q)ˣ,unitArithmeticMass (logWeight (roughRestriction (q^(170*k)) vonMangoldt)) x u*ψ (u:ZMod q))+
      (∑ u : (ZMod q)ˣ,∑ v,unitPairMass (roughRestriction (q^(170*k)) vonMangoldt) x u v*(ψ (u:ZMod q)*ψ (v:ZMod q)))≤
        (10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*Real.log x := by
  have hqY : q≤q^(170*k) := (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hf := roughRestriction_support_coprime q (q^(170*k)) (NeZero.pos q) hqY
  have hh := unit_two_mass_weighted (roughRestriction (q^(170*k)) vonMangoldt) hf x (fun u : (ZMod q)ˣ => ψ (u:ZMod q))
  simp only [Units.val_mul,map_mul] at hh
  rw [hh]
  have he : (∑ u : (ZMod q)ˣ,unitArithmeticMass (twoKernel (roughRestriction (q^(170*k)) vonMangoldt)) x u*ψ (u:ZMod q))=
      ∑ u : (ZMod q)ˣ,(roughQ q (u:ZMod q).val (q^(170*k)) x-(Real.log x)^2/q.totient)*ψ (u:ZMod q) := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,real_character_sum_units ψ hψ,mul_zero,sub_zero,roughQ_eq_arithmeticClassSum,unitArithmeticMass]
  rw [he]
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<q)
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, (10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*Real.log x/q.totient := by
      apply Finset.sum_le_sum
      intro u hu
      have hb := rough_two_real q k (u:ZMod q).val hq hk (ZMod.val_coe_unit_coprime u) x hx
      have habs : |ψ (u:ZMod q)|=1 := by
        rcases real_character_quadratic ψ (u:ZMod q) with hz | hp | hn
        · exact ((MulChar.apply_ne_zero_iff.mpr u.isUnit) hz).elim
        · simp [hp]
        · simp [hn]
      exact (le_abs_self _).trans (by rw [abs_mul,habs,mul_one]; exact hb)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]; field_simp

end MissingLinnik

end

/- MissingLinnik.UnitWeightBounds -/
section

namespace MissingLinnik
open Finset ArithmeticFunction
open scoped Classical

theorem rough_unit_two_lower (q k : ℕ) [NeZero q] (hq : 2≤q) (hk : 1≤k)
    (x : ℝ) (hx : 1≤x) :
    (Real.log x)^2-(10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*Real.log x≤
      (∑ u : (ZMod q)ˣ,unitArithmeticMass (logWeight (roughRestriction (q^(170*k)) vonMangoldt)) x u)+
      (∑ u : (ZMod q)ˣ,∑ v,unitPairMass (roughRestriction (q^(170*k)) vonMangoldt) x u v) := by
  have hqY : q≤q^(170*k) := (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hh := unit_two_mass_weighted (roughRestriction (q^(170*k)) vonMangoldt)
    (roughRestriction_support_coprime q (q^(170*k)) (NeZero.pos q) hqY) x (fun _ : (ZMod q)ˣ => 1)
  simp only [mul_one] at hh
  rw [hh]
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<q)
  calc
    _ = ∑ u : (ZMod q)ˣ, ((Real.log x)^2-(10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*Real.log x)/q.totient := by
      simp only [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      have hb := (abs_le.mp (rough_two_real q k (u:ZMod q).val hq hk (ZMod.val_coe_unit_coprime u) x hx)).1
      rw [roughQ_eq_arithmeticClassSum] at hb
      change _≤unitArithmeticMass (twoKernel (roughRestriction (q^(170*k)) vonMangoldt)) x u
      rw [sub_div]
      unfold unitArithmeticMass
      linarith only [hb]

theorem rough_unit_cube_bound (q k : ℕ) [NeZero q] (hq : 2≤q) (hk : 1≤k)
    (x : ℝ) (hx : ((q^(170*k):ℕ):ℝ)≤x) (a : (ZMod q)ˣ)
    (hno : ∀ p : ℕ,p.Prime → (p:ℝ)≤x^3 → ¬Nat.ModEq q p (a:ZMod q).val) :
    ‖∑ χ : DirichletCharacter ℂ q, star (χ (a:ZMod q))*
      (residueCoefficient (unitArithmeticMass (roughRestriction (q^(170*k)) vonMangoldt) x) χ)^3‖≤
      (9/2:ℝ)*(72+(10:ℝ)^46*Real.log ((q^(170*k):ℕ):ℝ))*(Real.log x)^2 := by
  let Y := q^(170*k)
  let f := roughRestriction Y vonMangoldt
  have hqY : q≤Y := (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2≤Y := hq.trans hqY
  have hx1 : 1≤x := (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y by omega)).trans hx
  have hx0 : 0<x := by linarith
  have hx3 : (Y:ℝ)≤x^3 := hx.trans (by nlinarith [sq_nonneg (x-1)])
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<q)
  have hf := roughRestriction_mangoldt_nonneg Y
  have hc := roughRestriction_support_coprime q Y (NeZero.pos q) hqY
  have hs := (abs_le.mp (rough_three_real q k (a:ZMod q).val hq hk (ZMod.val_coe_unit_coprime a) (x^3) hx3)).2
  have hp := single_log_square_of_no_primes q (a:ZMod q).val Y (by omega) (x^3) (one_le_pow₀ hx1) hno
  have hbox := unitArithmeticMass_cube_bound f hc hf x hx1 a
  rw [residue_cubic_norm _ (fun u => unitArithmeticMass_nonneg f hf x u)]
  have hφY : (q.totient:ℝ)≤Y := by exact_mod_cast (Nat.totient_le q).trans hqY
  have hY0 : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hsingle : (q.totient:ℝ)*arithmeticClassSum (logWeight (logWeight f)) q (a:ZMod q).val (x^3)≤72*(Real.log (x^3))^2 := by
    apply (mul_le_mul_of_nonneg_left hp hφ.le).trans
    have hm := mul_le_mul_of_nonneg_right hφY (show 0≤72*(Real.log (x^3))^2 by positivity)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hY0).mpr
    nlinarith only [hm]
  have hsym := mul_le_mul_of_nonneg_left hs hφ.le
  have hb := mul_le_mul_of_nonneg_left hbox hφ.le
  have hcancel : (q.totient:ℝ)*((10:ℝ)^46*Real.log (Y:ℝ)*(Real.log (x^3))^2/q.totient)=
      (10:ℝ)^46*Real.log (Y:ℝ)*(Real.log (x^3))^2 := by field_simp
  change (q.totient:ℝ)*(2*unitArithmeticMass (f*f*f) (x^3) a-unitArithmeticMass (logWeight (logWeight f)) (x^3) a)≤_ at hsym
  rw [hcancel,Real.log_pow] at hsym
  rw [Real.log_pow] at hsingle
  change (q.totient:ℝ)*unitArithmeticMass (logWeight (logWeight f)) (x^3) a≤_ at hsingle
  norm_num only [Nat.cast_ofNat] at hsym hsingle
  change (q.totient:ℝ)*groupConvolution (unitArithmeticMass f x) (groupConvolution (unitArithmeticMass f x) (unitArithmeticMass f x)) a≤_
  change _≤(9/2:ℝ)*(72+(10:ℝ)^46*Real.log (Y:ℝ))*(Real.log x)^2
  nlinarith only [hsym,hsingle,hb]

end MissingLinnik

end

/- MissingLinnik.LinnikAssembly -/
section

namespace MissingLinnik
open Finset ArithmeticFunction
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem linnik_contradiction_at_cutoff (A : ℕ → ℕ) (hA : AntiConcentrationBounds A)
    (q k : ℕ) [NeZero q] (hq : 2≤q) (hk : 1≤k) (x : ℝ)
    (hx : ((q^(170*k):ℕ):ℝ)≤x) (hanti : (q:ℝ)^A 7≤x)
    (hlarge : (10:ℝ)^9≤Real.log x)
    (herror : (10:ℝ)^46*Real.log ((q^(170*k):ℕ):ℝ)≤Real.log x/1000000)
    (hBT : (10:ℝ)^42*Real.log ((q^(170*k):ℕ):ℝ)*
      (1+Real.log (Real.log x)-Real.log (Real.log ((q^(170*k):ℕ):ℝ)))≤Real.log x/1000000)
    (a : (ZMod q)ˣ)
    (hno : ∀ p : ℕ,p.Prime → (p:ℝ)≤x^3 → ¬Nat.ModEq q p (a:ZMod q).val) : False := by
  let Y := q^(170*k)
  let f := roughRestriction Y vonMangoldt
  let L := Real.log x
  let M := roughMangoldtMass Y x
  let W : (ZMod q)ˣ → ℝ := unitArithmeticMass f x
  let U : (ZMod q)ˣ → ℝ := unitArithmeticMass (logWeight f) x
  let V : (ZMod q)ˣ → (ZMod q)ˣ → ℝ := unitPairMass f x
  have hqY : q≤Y := (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hY : 2≤Y := hq.trans hqY
  have hx1 : 1≤x := (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y by omega)).trans hx
  have hL : 0<L := by dsimp [L]; linarith only [hlarge]
  have hyl := log_nat_ge_half Y hY
  have herr : Real.log (Y:ℝ)+157≤L/1000 := by
    change (10:ℝ)^46*Real.log (Y:ℝ)≤L/1000000 at herror
    nlinarith only [herror,hyl,hL]
  have hm := abs_le.mp (rough_mangoldt_mertens Y hY x hx1)
  have hf := roughRestriction_mangoldt_nonneg Y
  have hc := roughRestriction_support_coprime q Y (NeZero.pos q) hqY
  have hs : (10:ℝ)^42*Real.log (Y:ℝ)*L≤L^2/1000 := by
    have he : (10:ℝ)^42*Real.log (Y:ℝ)≤L/1000000 := by
      change (10:ℝ)^46*Real.log (Y:ℝ)≤L/1000000 at herror
      nlinarith only [herror,hyl]
    have hh := mul_le_mul_of_nonneg_right he hL.le
    nlinarith only [hh,sq_nonneg L]
  apply residue_contradiction_of_raw_bounds W U V a L M hL
  · change (999/1000:ℝ)*L≤roughMangoldtMass Y x
    linarith only [hm.1,herr]
  · change roughMangoldtMass Y x≤(1001/1000:ℝ)*L
    linarith only [hm.2,herr]
  · intro u; exact unitArithmeticMass_nonneg f hf x u
  · exact rough_unit_mass_total Y hqY x
  · intro u
    exact ⟨unitArithmeticMass_nonneg _ (logWeight_nonneg f hf) x u,unitArithmeticMass_log_le f hf x hx1 u⟩
  · intro u v
    exact ⟨unitPairMass_nonneg f hf x u v,unitPairMass_le f hc hf x (by linarith) u v⟩
  · intro u
    have hb := rough_brun_titchmarsh q k (u:ZMod q).val hq hk (ZMod.val_coe_unit_coprime u) x hx
    have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<q)
    have hh := (le_div_iff₀ hφ).mp hb
    change W u*q.totient≤2*L+_ at hh
    nlinarith only [hh,hBT,hL]
  · have hh := rough_unit_cube_bound q k hq hk x hx a hno
    change _≤(9/2:ℝ)*(72+(10:ℝ)^46*Real.log (Y:ℝ))*L^2 at hh
    apply hh.trans
    have hcub : (9/2:ℝ)*(72+(10:ℝ)^46*Real.log (Y:ℝ))≤L/1000 := by
      change (10:ℝ)^46*Real.log (Y:ℝ)≤L/1000000 at herror
      change (10:ℝ)^9≤L at hlarge
      linarith only [herror,hlarge]
    have hb := mul_le_mul_of_nonneg_right hcub (sq_nonneg L)
    nlinarith only [hb]
  · have hh := rough_unit_two_lower q k hq hk x hx1
    change L^2-(10:ℝ)^42*Real.log (Y:ℝ)*L≤(∑ u,U u)+(∑ u,∑ v,V u v) at hh
    linarith only [hh,hs]
  · intro ψ hψ
    exact (rough_signed_two_bound q k hq hk x hx1 ψ hψ).trans hs
  · intro ψ hψ
    rw [show W=unitArithmeticMass (roughRestriction Y vonMangoldt) x from rfl,rough_negative_unit_mass Y hqY x ψ]
    apply (negative_rough_mass_bound A hA q Y hq hqY ψ hψ x hanti).trans
    have h72 : 72/(Y:ℝ)≤72 := div_le_self (by norm_num) (by exact_mod_cast (show 1≤Y by omega))
    change (10:ℝ)^9≤L at hlarge
    change (5/8:ℝ)*L+72/(Y:ℝ)≤(313/500:ℝ)*L
    linarith only [h72,hlarge]

end MissingLinnik

end

/- MissingLinnik.LinnikParameters -/
section

namespace MissingLinnik

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def linnikScale (a : ℕ) : ℕ := 10^60*(a+1)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def linnikB (a : ℕ) : ℕ := (170*linnikScale a)*(170*linnikScale a)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def linnikSieveIndex (a : ℕ) : ℕ := 170*(linnikScale a)^2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def linnikCandidateExponent (a : ℕ) : ℕ := 3*(linnikB a*linnikB a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem linnikB_eq_sieve_index (a : ℕ) : linnikB a=170*linnikSieveIndex a := by
  unfold linnikB linnikSieveIndex
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem linnikSieveIndex_pos (a : ℕ) : 1≤linnikSieveIndex a := by
  apply Nat.succ_le_iff.mpr
  unfold linnikSieveIndex linnikScale
  positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem linnikB_large (a : ℕ) : 10^60≤linnikB a ∧ a≤linnikB a := by
  have hs : 10^60≤linnikScale a := by unfold linnikScale; nlinarith
  have hsa : a≤linnikScale a := by unfold linnikScale; nlinarith
  unfold linnikB
  constructor <;> nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem linnikB_covers_anti_exponent (a : ℕ) : a≤(linnikB a)^2 := by
  have h := linnikB_large a
  nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem linnik_logarithmic_error (a : ℕ) :
    (10:ℝ)^46*(1+Real.log (linnikB a:ℝ))/(linnikB a:ℝ) ≤ 1/1000000 := by
  let P : ℝ := 170*(linnikScale a:ℝ)
  have hs : (10:ℝ)^60≤linnikScale a := by
    exact_mod_cast (show 10^60≤linnikScale a by unfold linnikScale; nlinarith)
  have hP : 170*(10:ℝ)^60≤P := by dsimp [P]; linarith
  have hP0 : 0<P := by linarith
  have hB : (linnikB a:ℝ)=P^2 := by simp only [linnikB,Nat.cast_mul,Nat.cast_ofNat,P,pow_two]
  rw [hB,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  apply (div_le_iff₀ (sq_pos_of_pos hP0)).mpr
  have hl := Real.log_le_sub_one_of_pos hP0
  have hm := mul_le_mul_of_nonneg_left hl (show 0≤2*(10:ℝ)^46 by positivity)
  have hprod := mul_nonneg hP0.le (show 0≤P-2*(10:ℝ)^52 by linarith)
  nlinarith only [hm,hprod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem linnik_constant_error (a : ℕ) : (10:ℝ)^46/(linnikB a:ℝ) ≤ 1/1000000 := by
  have hB := linnikB_large a
  have hB1 : (1:ℝ)≤linnikB a := by exact_mod_cast (show 1≤linnikB a by omega)
  have hl := Real.log_nonneg hB1
  have hm := div_le_div_of_nonneg_right
    (show (10:ℝ)^46≤(10:ℝ)^46*(1+Real.log (linnikB a:ℝ)) by nlinarith only [hl])
    (Nat.cast_nonneg (linnikB a))
  exact hm.trans (linnik_logarithmic_error a)

end MissingLinnik

end

/- MissingLinnik.LinnikCutoffs -/
section

namespace MissingLinnik

set_option maxRecDepth 10000 in
theorem linnik_cutoffs (a q : ℕ) (hq : 2≤q) :
    let B := linnikB a
    let Y := q^B
    let Z : ℝ := (q:ℝ)^(B*B)
    q≤Y ∧ 2≤Y ∧ (Y:ℝ)≤Z ∧ 1≤Z ∧
    (B:ℝ)≤Real.log Z ∧ Real.log (Y:ℝ)=Real.log Z/B ∧
    1+Real.log (Real.log Z)-Real.log (Real.log (Y:ℝ))=1+Real.log (B:ℝ) ∧
    (q.totient:ℝ)≤Y ∧ (q:ℝ)^a≤Z := by
  dsimp only
  let B := linnikB a
  have hBbig := (linnikB_large a).1
  have hB2 : 2≤B := by dsimp [B]; omega
  have hB0 : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have hB2r : (2:ℝ)≤B := by exact_mod_cast hB2
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hlogq := log_nat_ge_half q hq
  have hqY : q≤q^B := (show q=q^1 by simp).trans_le (Nat.pow_le_pow_right (by omega : 1≤q) (by omega))
  have hYZ : ((q^B:ℕ):ℝ)≤(q:ℝ)^(B*B) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hq1 (by nlinarith only [hB2])
  have hZ1 : (1:ℝ)≤(q:ℝ)^(B*B) := one_le_pow₀ hq1
  have hlZ : Real.log ((q:ℝ)^(B*B))=(B:ℝ)^2*Real.log q := by rw [Real.log_pow,Nat.cast_mul,pow_two]
  have hlY : Real.log ((q^B:ℕ):ℝ)=(B:ℝ)*Real.log q := by rw [Nat.cast_pow,Real.log_pow]
  have hL : (B:ℝ)≤Real.log ((q:ℝ)^(B*B)) := by
    rw [hlZ]
    have hm := mul_le_mul_of_nonneg_left hlogq (sq_nonneg (B:ℝ))
    have hn := mul_nonneg hB0.le (show 0≤(B:ℝ)-2 by linarith)
    nlinarith only [hm,hn]
  refine ⟨hqY,hq.trans hqY,hYZ,hZ1,hL,?_,?_,?_,?_⟩
  · rw [hlY,hlZ]
    field_simp
    rfl
  · rw [hlY,hlZ,Real.log_mul (by positivity : (B:ℝ)^2≠0) (by linarith : Real.log (q:ℝ)≠0),
      Real.log_mul hB0.ne' (by linarith : Real.log (q:ℝ)≠0),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  · exact_mod_cast (Nat.totient_le q).trans hqY
  · apply pow_le_pow_right₀ hq1
    simpa only [pow_two] using linnikB_covers_anti_exponent a

end MissingLinnik

end

/- MissingLinnik.LinnikConclusion -/
section

namespace MissingLinnik
open scoped Classical

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem linnik_from_anti_concentration (A : ℕ → ℕ) (hA : AntiConcentrationBounds A) :
    ∀ q : ℕ,2≤q → ∀ a : ℤ,IsCoprime a (q:ℤ) →
      ∃ p : ℕ,p.Prime ∧ p≤q^linnikCandidateExponent (A 7) ∧ Int.ModEq q (p:ℤ) a := by
  intro q hq a ha
  letI : NeZero q := ⟨by omega⟩
  let B := linnikB (A 7)
  let k := linnikSieveIndex (A 7)
  let Y := q^B
  let Z : ℝ := (q:ℝ)^(B*B)
  have hBk : B=170*k := linnikB_eq_sieve_index (A 7)
  have hk : 1≤k := linnikSieveIndex_pos (A 7)
  obtain ⟨hqY,hY,hYZ,hZ1,hL,hlY,hlogs,hφY,hAZ⟩ := linnik_cutoffs (A 7) q hq
  change q≤Y at hqY
  change 2≤Y at hY
  change (Y:ℝ)≤Z at hYZ
  change 1≤Z at hZ1
  change (B:ℝ)≤Real.log Z at hL
  change Real.log (Y:ℝ)=Real.log Z/B at hlY
  change 1+Real.log (Real.log Z)-Real.log (Real.log (Y:ℝ))=1+Real.log (B:ℝ) at hlogs
  have hBbig : (10:ℝ)^60≤B := by exact_mod_cast (linnikB_large (A 7)).1
  have hB0 : (0:ℝ)<B := by linarith only [hBbig]
  have hlarge : (10:ℝ)^9≤Real.log Z := by linarith only [hBbig,hL]
  have hL0 : 0≤Real.log Z := Real.log_nonneg hZ1
  have herror : (10:ℝ)^46*Real.log (Y:ℝ)≤Real.log Z/1000000 := by
    have hh := mul_le_mul_of_nonneg_right (linnik_constant_error (A 7)) hL0
    rw [hlY]
    convert hh using 1 <;> (first | rfl | ring)
  have hBT : (10:ℝ)^42*Real.log (Y:ℝ)*
      (1+Real.log (Real.log Z)-Real.log (Real.log (Y:ℝ)))≤Real.log Z/1000000 := by
    rw [hlogs,hlY]
    have hh := mul_le_mul_of_nonneg_right (linnik_logarithmic_error (A 7)) hL0
    have hlogB : 0≤1+Real.log (B:ℝ) := by
      have := Real.log_nonneg (show (1:ℝ)≤B by linarith only [hBbig])
      linarith
    have he : (10:ℝ)^42*(Real.log Z/B)*(1+Real.log (B:ℝ))≤
        (10:ℝ)^46*(1+Real.log (B:ℝ))/(B:ℝ)*Real.log Z := by
      have hp : 0≤(Real.log Z/B)*(1+Real.log (B:ℝ)) := mul_nonneg (div_nonneg hL0 hB0.le) hlogB
      have hc := mul_le_mul_of_nonneg_right (show (10:ℝ)^42≤10^46 by norm_num) hp
      convert hc using 1 <;> (first | rfl | ring)
    exact he.trans (by convert hh using 1 <;> (first | rfl | ring))
  have hau : IsUnit (a:ZMod q) := by
    have hh := ha.map (Int.castRingHom (ZMod q))
    simpa only [Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_self,isCoprime_zero_right] using hh
  obtain ⟨u,hu⟩ := hau
  by_contra hno
  apply linnik_contradiction_at_cutoff A hA q k hq hk Z
    (by simpa only [← hBk] using hYZ) hAZ hlarge
    (by simpa only [← hBk] using herror)
    (by simpa only [← hBk] using hBT) u
  intro p hp hpZ hpu
  apply hno
  refine ⟨p,hp,?_,?_⟩
  · have hpow : Z^3=((q^linnikCandidateExponent (A 7):ℕ):ℝ) := by
      simp only [Z,linnikCandidateExponent,← pow_mul,Nat.cast_pow]
      exact congrArg (fun n : ℕ => (q:ℝ)^n) (Nat.mul_comm (B*B) 3)
    rw [hpow] at hpZ
    exact_mod_cast hpZ
  · apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
    have hh := (ZMod.natCast_eq_natCast_iff p (u:ZMod q).val q).mpr hpu
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,hu] using hh

end MissingLinnik

end

namespace MissingLinnik.CurrentPaper

private def powerExponent (k : ℕ) : ℕ := (70000 * (k + 1)) ^ 2

private theorem powerExponent_bounds : AntiConcentrationBounds powerExponent := by
  intro k f hf ψ hprim hnontriv x hx
  have hf₂ : 2 ≤ f := by
    have hf₁ : f ≠ 1 := fun h => hnontriv (DirichletCharacter.level_one' ψ h)
    omega
  have h := one_parameter (70000 * (k + 1)) f (by omega) hf₂ ψ hprim x hx
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac : (70000 : ℝ) / ((70000 * (k + 1) : ℕ) : ℝ) = 1 / ((k : ℝ) + 1) := by
    push_cast
    field_simp
  simpa only [hfrac] using h

end MissingLinnik.CurrentPaper

theorem OMA.solution : OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2.H2 := by
  let A := MissingLinnik.CurrentPaper.powerExponent
  refine ⟨MissingLinnik.linnikCandidateExponent (A 7), ?_⟩
  intro q a hq ha
  have hcop : IsCoprime (a : ℤ) (q : ℤ) := ha.isCoprime
  obtain ⟨p, hp, hbound, hmod⟩ := MissingLinnik.linnik_from_anti_concentration A
    MissingLinnik.CurrentPaper.powerExponent_bounds q hq (a : ℤ) hcop
  exact ⟨p, hp, Int.natCast_modEq_iff.mp hmod, hbound⟩
