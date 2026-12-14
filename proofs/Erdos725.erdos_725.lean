import FormalConjectures.ErdosProblems.«725»
import Mathlib

/-!
# An exponentially sparse asymptotic formula for Latin rectangles

Credit: @lastguru-net.

For a k-by-n sign matrix x let P(x) be its rectangular permanent, the signed
sum over injections of the k rows into the n columns. The proposed leading term is

  2^(-kn) ∑_{|P(x)| ≥ (n/16)^k} (∏ xᵢⱼ) P(x)^n.

The relative error is at most (9/16)^n throughout 0 ≤ k ≤ n, including k = n.
The fraction of the sign cube retained is at most 2^(-k⌊n/1024⌋).
This is a signed sum with exponentially many possible terms. The sparsity
estimate concerns its support, without any claim of polynomial running time.

* `exact_count` projects onto the monomial using each sign exactly once.
  A choice of n injections survives exactly when it gives a Latin rectangle.
* `lower` counts row extensions using the van der Waerden permanent bound.
* `sparse` uses high moments, comparing the signed injection sum to the
  product of independent row sums, then bounding each Rademacher moment.
* `uniform_error` and `finish` give exponential relative accuracy and uniform
  asymptotic equivalence, including the empty rectangle case.

The permanent bound below is adapted from @LordMike and @VinnyMo's assembled
proof proofs/Erdos499.vanDerWaerden.lean (blob 8df60c94d4ab703045e4a89443bdba6e1bb4e067).
The row-extension bijection is adapted from @marcusbuffett's
proofs/Erdos725.erdos_725.variants.yamamoto.lean (blob dadf73c3513acbfb95ab151a697a19993189ade5).
-/

noncomputable section
namespace Rect725
open Finset

abbrev Signs (k n : ℕ) := Fin k × Fin n → Bool
def wt (b : Bool) : ℝ := if b then -1 else 1
def allSign {k n : ℕ} (x : Signs k n) : ℝ := ∏ t, wt (x t)

/-- Rectangular permanent, assigning one distinct column to each row. -/
def P {k n : ℕ} (x : Signs k n) : ℝ :=
  ∑ σ : Fin k ↪ Fin n, ∏ i : Fin k, wt (x (i, σ i))

/-- Keep only large rectangular permanents. -/
def approx (k n : ℕ) : ℝ :=
  (Fintype.card (Signs k n) : ℝ)⁻¹ *
    ∑ x ∈ univ.filter (fun x : Signs k n => ((n : ℝ) / 16)^k ≤ |P x|), allSign x * (P x)^n
end Rect725
end

/- A sign projection for Latin rectangles. In the expansion by injections, a
nonbijective row misses some symbol. Negating the sign attached to that
row and symbol cancels its term. Every surviving term has weight one. -/

noncomputable section
namespace Rect725
open Finset

namespace ColumnProjection

abbrev Columns (k n : ℕ) := Fin n → (Fin k ↪ Fin n)

variable {k n : ℕ}

def good (σ : Columns k n) : Prop :=
  ∀ i : Fin k, Function.Injective fun j : Fin n => σ j i

def equiv (k n : ℕ) :
    {M : Fin k → Fin n → Fin n // Erdos725.IsLatinRectangle M} ≃
      {σ : Columns k n // good σ} where
  toFun M := ⟨fun j => ⟨fun i => M.val i j, M.property.2 j⟩, M.property.1⟩
  invFun σ := ⟨fun i j => σ.val j i, σ.property, fun j => (σ.val j).injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

def monomial (x : Signs k n) (σ : Columns k n) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin k, wt (x (i, σ j i))

lemma expand (x : Signs k n) : P x ^ n = ∑ σ : Columns k n, monomial x σ := by
  calc
    _ = ∏ _j : Fin n, P x := by simp
    _ = _ := Fintype.prod_sum
      (κ := fun _ : Fin n => Fin k ↪ Fin n)
      (fun _ σ => ∏ i : Fin k, wt (x (i, σ i)))

lemma monomial_good (x : Signs k n) (σ : Columns k n) (h : good σ) :
    monomial x σ = allSign x := by
  rw [monomial, prod_comm, allSign, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  exact Fintype.prod_bijective (fun j => σ j i)
    (Finite.injective_iff_bijective.mp (h i)) _ (fun j => wt (x (i, j))) (fun _ => rfl)

def changeOne (u : Fin k × Fin n) (x : Signs k n) : Signs k n :=
  fun t => if t = u then !(x t) else x t

lemma inv (u : Fin k × Fin n) : Function.Involutive (changeOne u) := by
  intro x
  funext t
  by_cases h : t = u <;> simp [changeOne,h]

lemma flip_sign (u : Fin k × Fin n) (x : Signs k n) :
    allSign (changeOne u x) = -allSign x := by
  have hu : u ∈ (univ : Finset (Fin k × Fin n)) := mem_univ _
  unfold allSign
  rw [← mul_prod_erase _ (fun t => wt (changeOne u x t)) hu,
    ← mul_prod_erase _ (fun t => wt (x t)) hu]
  have h : wt (changeOne u x u) = -wt (x u) := by
    cases hx : x u <;> simp [changeOne,wt,hx]
  rw [h, neg_mul]
  congr 2
  apply prod_congr rfl
  intro t ht
  simp [changeOne,(mem_erase.mp ht).1]

lemma monomial_bad (σ : Columns k n) (h : ¬good σ) :
    (∑ x : Signs k n, allSign x * monomial x σ) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hn : ¬Function.Surjective (fun j => σ j i) :=
    mt Finite.injective_iff_surjective.mpr hi
  obtain ⟨a,ha⟩ := not_forall.mp hn
  let u := (i,a)
  have miss (j : Fin n) (r : Fin k) : (r,σ j r) ≠ u := by
    intro he
    obtain ⟨rfl,e⟩ := Prod.mk.inj he
    exact ha ⟨j,e⟩
  have same (x : Signs k n) : monomial (changeOne u x) σ = monomial x σ := by
    simp [monomial, changeOne, miss]
  have he := Equiv.sum_comp ((inv u).toPerm _) (fun x => allSign x * monomial x σ)
  change (∑ x, allSign (changeOne u x) * monomial (changeOne u x) σ) =
    ∑ x, allSign x * monomial x σ at he
  simp only [flip_sign,same,neg_mul,sum_neg_distrib] at he
  linarith

lemma weighted_sum (σ : Columns k n) [Decidable (good σ)] :
    (∑ x : Signs k n, allSign x * monomial x σ) =
    (Fintype.card (Signs k n) : ℝ) * (if good σ then 1 else 0) := by
  split_ifs with h
  · have one (x : Signs k n) : allSign x * monomial x σ = 1 := by
      rw [monomial_good x σ h,allSign,← prod_mul_distrib]
      apply prod_eq_one
      intro t _
      cases hx : x t <;> simp [wt]
    simp [one]
  · rw [monomial_bad σ h, mul_zero]

end ColumnProjection

open ColumnProjection in
theorem exact_count (k n : ℕ) :
    (Erdos725.L k n : ℝ) =
    (Fintype.card (Signs k n) : ℝ)⁻¹ * ∑ x : Signs k n, allSign x * (P x)^n := by
  classical
  have hne : (Fintype.card (Signs k n) : ℝ) ≠ 0 := by positivity
  have ex (x : Signs k n) : allSign x * (P x)^n =
      ∑ σ : Columns k n, allSign x * monomial x σ := by rw [expand, mul_sum]
  simp_rw [ex]
  rw [sum_comm]
  simp_rw [weighted_sum]
  rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, sum_boole, ← Fintype.card_subtype]
  rw [Erdos725.L, Nat.card_congr (equiv k n), Nat.card_eq_fintype_card]

end Rect725
end

section
open Matrix

/-
Erdős Problem 499 — van der Waerden permanent bound.
Assembled from reduction R1 (Gurvits 2008 / Laurent–Schrijver 2010) and proofs of
H1 (real-rootedness / stability), H2 (derivative of permanent), and H3 (univariate Gurvits inequality).
-/

namespace OMA.Erdos499Vdw

/-- Real-rootedness (Gurvits): for nonnegative vectors `v, w` and a nonnegative matrix `C`, the
permanent of the matrix whose first `k` columns are `v + t w` and whose other columns are those of
`C` is, as a function of `t`, of the form `a * prod (t + r i)` with `a ≥ 0`, at most `k` factors
and all `r i ≥ 0`. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (v w : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) → (∀ i j, 0 ≤ C i j) →
    ∃ m ≤ k, ∃ a : ℝ, 0 ≤ a ∧ ∃ r : Fin m → ℝ, (∀ i, 0 ≤ r i) ∧
      ∀ t : ℝ, (Matrix.of fun i j : Fin n => if (j : ℕ) < k then v i + t * w i else C i j).permanent
        = a * ∏ i, (t + r i)

/-- Derivative of a permanent (multilinearity in the columns plus symmetry under column
permutations): for `1 ≤ k ≤ n`, the derivative at `t = 0` of the permanent of the matrix with first
`k` columns `v + t w` (other columns from `C`) is `k` times the permanent of the matrix with
columns `v` before position `k - 1`, `w` at position `k - 1` and `C` after it. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (v w : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ),
    HasDerivAt
      (fun t : ℝ =>
        (Matrix.of fun i j : Fin n => if (j : ℕ) < k then v i + t * w i else C i j).permanent)
      ((k : ℝ) * (Matrix.of fun i j : Fin n =>
        if (j : ℕ) + 1 < k then v i else if (j : ℕ) + 1 = k then w i else C i j).permanent)
      0

/-- Univariate Gurvits inequality: if `f t = a * prod_{i<m} (t + r i)` with `a ≥ 0`, `r i ≥ 0`,
`m ≤ d`, `d ≥ 1`, and `L * t ≤ f t` for all `t > 0`, then `((d-1)/d)^(d-1) * L ≤ f'(0)`. -/
def H3 : Prop :=
  ∀ (d m : ℕ), 1 ≤ d → m ≤ d → ∀ (a : ℝ) (r : Fin m → ℝ) (L D : ℝ), 0 ≤ a → (∀ i, 0 ≤ r i) →
    (∀ t : ℝ, 0 < t → L * t ≤ a * ∏ i, (t + r i)) →
    HasDerivAt (fun t : ℝ => a * ∏ i, (t + r i)) D 0 →
    (((d : ℝ) - 1) / d) ^ (d - 1) * L ≤ D

namespace H1Impl

open Matrix Finset Polynomial

section

variable {n : ℕ}

/-- The matrix whose columns of index below `k` all equal `u`, the others being those of `D`. -/
def colMat {R : Type} (k : ℕ) (u : Fin n → R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (j : ℕ) < k then u i else D i j

lemma perm_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) : f M.permanent = (M.map f).permanent := by
  simp [Matrix.permanent, map_sum, map_prod]

lemma colMat_map {R S : Type} (f : R → S) (k : ℕ) (u : Fin n → R) (D : Matrix (Fin n) (Fin n) R) :
    (colMat k u D).map f = colMat k (fun i => f (u i)) (D.map f) := by
  ext i j
  simp only [colMat, map_apply, of_apply]
  split_ifs <;> rfl

lemma card_lt (k : ℕ) (hk : k ≤ n) : #{i : Fin n | (i : ℕ) < k} = k := by
  rw [Fin.card_filter_val_lt]; omega

/-- Derivative at `0` of the permanent along a line in the repeated column. -/
lemma eval_deriv_perm (u c : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hk : k < n)
    (hc : ∀ i, c i = D i ⟨k, hk⟩) :
    eval 0 (derivative (colMat (k + 1) (fun i => C (u i) + X * C (c i)) (D.map C)).permanent)
      = ((k : ℂ) + 1) * (colMat k u D).permanent := by
  classical
  have key : ∀ l : Fin n, (l : ℕ) < k + 1 →
      ∑ σ : Equiv.Perm (Fin n), (∏ j ∈ univ.erase l, colMat (k + 1) u D (σ j) j) * c (σ l)
        = (colMat k u D).permanent := by
    intro l hl
    rw [← permanent_permute_rows (Equiv.swap l ⟨k, hk⟩) (colMat k u D)]
    simp only [permanent]
    refine sum_congr rfl fun σ _ => ?_
    rw [← prod_erase_mul univ
      (fun i => (colMat k u D).submatrix id (Equiv.swap l ⟨k, hk⟩) (σ i) i) (mem_univ l)]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      have hjl : j ≠ l := ne_of_mem_erase hj
      simp only [colMat, of_apply, submatrix_apply, id]
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        rw [Equiv.swap_apply_right]
        have : (l : ℕ) ≠ k := fun h => hjl (Fin.ext h.symm)
        rw [if_pos (by simp), if_pos (by omega)]
      · rw [Equiv.swap_apply_of_ne_of_ne hjl hjk]
        have : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
        by_cases h1 : (j : ℕ) < k
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
    · simp only [colMat, of_apply, submatrix_apply, id, Equiv.swap_apply_left]
      rw [if_neg (by simp), hc]
  simp only [permanent, derivative_sum, derivative_prod_finset, eval_finsetSum, eval_mul,
    eval_prod]
  rw [sum_comm]
  have h2 : ∀ l : Fin n, ∑ σ : Equiv.Perm (Fin n),
      (∏ j ∈ univ.erase l, eval 0 (colMat (k + 1) (fun i => C (u i) + X * C (c i)) (D.map C) (σ j) j))
        * eval 0 (derivative (colMat (k + 1) (fun i => C (u i) + X * C (c i)) (D.map C) (σ l) l))
      = if (l : ℕ) < k + 1 then (colMat k u D).permanent else 0 := by
    intro l
    have hev : ∀ (i j : Fin n),
        eval 0 (colMat (k + 1) (fun i => C (u i) + X * C (c i)) (D.map C) i j)
          = colMat (k + 1) u D i j := by
      intro i j
      simp only [colMat, of_apply, map_apply]
      split_ifs <;> simp
    split_ifs with hl
    · rw [← key l hl]
      refine sum_congr rfl fun σ _ => ?_
      congr 1
      · exact prod_congr rfl fun j _ => hev _ _
      · simp only [colMat, of_apply, if_pos hl]
        simp
    · refine sum_eq_zero fun σ _ => ?_
      simp only [colMat, of_apply, map_apply, if_neg hl]
      simp
  rw [sum_congr rfl fun l _ => h2 l, sum_ite, sum_const_zero, add_zero, sum_const, card_lt (k + 1) hk]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, permanent]

/-- Top coefficient of the permanent along a line in the repeated column. -/
lemma coeff_perm (u c : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hk : k ≤ n) :
    (colMat k (fun i => C (u i) + X * C (c i)) (D.map C)).permanent.coeff k
      = (colMat k c D).permanent := by
  classical
  simp only [permanent, finsetSum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  simp only [colMat, of_apply, map_apply]
  rw [prod_ite, prod_ite]
  have h1 : (∏ x ∈ univ.filter (fun x : Fin n => ¬ (x : ℕ) < k), C (D (σ x) x))
      = C (∏ x ∈ univ.filter (fun x : Fin n => ¬ (x : ℕ) < k), D (σ x) x) := (map_prod C _ _).symm
  rw [h1, coeff_mul_C]
  congr 1
  have h2 := coeff_prod_of_natDegree_le (s := univ.filter (fun x : Fin n => (x : ℕ) < k))
    (fun x => C (u (σ x)) + X * C (c (σ x))) 1 (fun p _ => by compute_degree)
  rw [card_lt k hk, mul_one] at h2
  rw [h2]
  refine prod_congr rfl fun x _ => ?_
  simp

lemma perm_pos (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) : 0 < A.permanent :=
  Finset.sum_pos (fun _ _ => prod_pos fun _ _ => hA _ _) univ_nonempty

/-- Stability: the permanent with `k` columns equal to `u` and the other columns positive does not
vanish when all entries of `u` lie in an open half plane containing the positive reals. -/
lemma stab (lam : ℂ) (_hlam : 0 < lam.re) (Dr : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, 0 < Dr i j) :
    ∀ d k : ℕ, k + d = n → ∀ u : Fin n → ℂ, (∀ i, 0 < (lam * u i).re) →
      (colMat k u (Dr.map Complex.ofRealHom)).permanent ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk u hu
    have hk' : k = n := by omega
    subst hk'
    have h0 : ∀ i, u i ≠ 0 := fun i h => by have := hu i; simp [h] at this
    simp only [permanent, colMat, of_apply, Fin.is_lt, if_true]
    have : ∀ σ : Equiv.Perm (Fin k), ∏ i, u (σ i) = ∏ i, u i := fun σ => Equiv.prod_comp σ u
    simp only [this, sum_const, nsmul_eq_mul]
    refine mul_ne_zero ?_ (prod_ne_zero_iff.2 fun i _ => h0 i)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_ne_zero k
  | succ d ih =>
    intro k hk u hu
    have hkn : k < n := by omega
    set D : Matrix (Fin n) (Fin n) ℂ := Dr.map Complex.ofRealHom with hDdef
    set c : Fin n → ℂ := fun i => D i ⟨k, hkn⟩ with hcdef
    have hcr : ∀ i, c i = ((Dr i ⟨k, hkn⟩ : ℝ) : ℂ) := fun i => rfl
    set q : ℂ[X] := (colMat (k + 1) (fun i => C (u i) + X * C (c i)) (D.map C)).permanent with hq
    have heval : ∀ s : ℂ, eval s q = (colMat (k + 1) (fun i => u i + s * c i) D).permanent := by
      intro s
      have := perm_map (evalRingHom s) (colMat (k + 1) (fun i => C (u i) + X * C (c i)) (D.map C))
      rw [coe_evalRingHom] at this
      rw [hq, this, colMat_map]
      congr 1
      · congr 1
        · ext i; simp; exact mul_comm _ _
        · ext i j; simp
    have hroots : ∀ s : ℂ, eval s q = 0 → (lam * s).re < 0 := by
      intro s hs
      by_contra hcon
      rw [not_lt] at hcon
      rw [heval] at hs
      refine ih (k + 1) (by omega) (fun i => u i + s * c i) (fun i => ?_) hs
      have e : lam * (u i + s * c i) = lam * u i + ((Dr i ⟨k, hkn⟩ : ℝ) : ℂ) * (lam * s) := by
        rw [hcr]; ring
      rw [e, Complex.add_re, Complex.re_ofReal_mul]
      have := hu i
      have := mul_nonneg (hD i ⟨k, hkn⟩).le hcon
      linarith
    have hcoeff : q.coeff (k + 1) ≠ 0 := by
      rw [hq, coeff_perm u c D (k + 1) hkn]
      have e : colMat (k + 1) c D
          = (colMat (k + 1) (fun i => Dr i ⟨k, hkn⟩) Dr).map Complex.ofRealHom := by
        rw [colMat_map]; rfl
      rw [e, ← perm_map]
      have hp := perm_pos (colMat (k + 1) (fun i => Dr i ⟨k, hkn⟩) Dr) (fun i j => by
        simp only [colMat, of_apply]; split_ifs <;> exact hD _ _)
      simpa using hp.ne'
    have hdeg : 0 < q.degree := by
      have h1 := le_degree_of_ne_zero hcoeff
      have h2 : ((0 : ℕ) : WithBot ℕ) < ((k + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.succ_pos k
      exact lt_of_lt_of_le (by simpa using h2) h1
    intro hzero
    have hd0 : eval 0 (derivative q) = 0 := by
      rw [hq, eval_deriv_perm u c D k hkn (fun i => rfl), hzero, mul_zero]
    have hmem := eq_centerMass_of_eval_derivative_eq_zero hdeg hd0
    have hconv : Convex ℝ {s : ℂ | (lam * s).re < 0} := by
      refine convex_halfSpace_lt ⟨fun x y => ?_, fun a x => ?_⟩ 0
      · simp [mul_add]
      · simp [mul_left_comm]; ring
    have hin : (0 : ℂ) ∈ {s : ℂ | (lam * s).re < 0} := by
      rw [hmem]
      refine hconv.centerMass_mem (fun i _ => derivRootWeight_nonneg _ _ _)
        (sum_derivRootWeight_pos hdeg 0) (fun i hi => ?_)
      have hi' : i ∈ q.roots := Multiset.mem_toFinset.1 hi
      exact hroots i (mem_roots'.1 hi').2
    simp at hin

lemma exists_lam (t : ℂ) (ht : t.im ≠ 0 ∨ 0 < t.re) :
    ∃ lam : ℂ, 0 < lam.re ∧ 0 < (lam * t).re := by
  by_cases h : 0 < t.re
  · exact ⟨1, by simp, by simpa using h⟩
  · have hy : t.im ≠ 0 := ht.resolve_right h
    refine ⟨⟨1, -((|t.re| + 1) / t.im)⟩, by simp, ?_⟩
    have h1 : (|t.re| + 1) / t.im * t.im = |t.re| + 1 := div_mul_cancel₀ _ hy
    have h2 := neg_abs_le t.re
    rw [Complex.mul_re]
    simp only
    nlinarith

lemma nonvanish (v w : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (Dr : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 < Dr i j) (k : ℕ) (hk : k ≤ n) (t : ℂ)
    (ht : t.im ≠ 0 ∨ 0 < t.re) :
    (colMat k (fun i => (v i : ℂ) + t * (w i : ℂ)) (Dr.map Complex.ofRealHom)).permanent ≠ 0 := by
  obtain ⟨lam, h1, h2⟩ := exists_lam t ht
  refine stab lam h1 Dr hD (n - k) k (by omega) _ fun i => ?_
  have e : lam * ((v i : ℂ) + t * (w i : ℂ)) = (v i : ℂ) * lam + (w i : ℂ) * (lam * t) := by ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have := mul_pos (hv i) h1
  have := mul_pos (hw i) h2
  linarith

/-- A real polynomial all of whose complex roots are real and nonpositive is a constant
times a product of factors `X + r` with `r ≥ 0`. -/
lemma factor (p : ℝ[X]) (h1 : 0 ≤ p.eval 1)
    (hroots : ∀ t : ℂ, (p.map (algebraMap ℝ ℂ)).eval t = 0 → t.im = 0 ∧ t.re ≤ 0) :
    ∃ m : ℕ, m ≤ p.natDegree ∧ ∃ a : ℝ, 0 ≤ a ∧ ∃ r : Fin m → ℝ, (∀ i, 0 ≤ r i) ∧
      p = C a * ∏ i, (X + C (r i)) := by
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hs : p.Splits := by
    refine Splits.of_splits_map_of_injective hinj (IsAlgClosed.splits _) fun a ha => ?_
    have h0 := (mem_roots'.1 ha).2
    obtain ⟨him, _⟩ := hroots a h0
    exact ⟨a.re, Complex.ext (by simp) (by simp [him])⟩
  have hrt : ∀ x ∈ p.roots, x ≤ 0 := by
    intro x hx
    have h0 : eval x p = 0 := (mem_roots'.1 hx).2
    have h2 : (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ x) = 0 := by
      rw [eval_map, eval₂_at_apply, h0, map_zero]
    simpa using (hroots _ h2).2
  have hl : (p.roots.map fun a => X - C a).prod
      = (p.roots.toList.map fun a => (X - C a : ℝ[X])).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have heq : p = C p.leadingCoeff * ∏ i : Fin p.roots.toList.length,
      (X + C (-(p.roots.toList[i.1]))) := by
    conv_lhs => rw [hs.eq_prod_roots, hl, ← Fin.prod_univ_fun_getElem]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp [sub_eq_add_neg]
  have hr : ∀ i : Fin p.roots.toList.length, 0 ≤ -(p.roots.toList[i.1]) := fun i =>
    neg_nonneg.2 (hrt _ (Multiset.mem_toList.1 (List.getElem_mem _)))
  refine ⟨p.roots.toList.length, ?_, p.leadingCoeff, ?_, _, hr, heq⟩
  · rw [Multiset.length_toList]; exact hs.natDegree_eq_card_roots.ge
  · by_contra hneg
    rw [not_le] at hneg
    have h3 := congrArg (eval 1) heq
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X] at h3
    have hpos : 0 < ∏ i : Fin p.roots.toList.length, (1 + -(p.roots.toList[i.1])) :=
      prod_pos fun i _ => by have := hr i; linarith
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith

lemma exists_delta (t : ℂ) (ht : t.im ≠ 0 ∨ 0 < t.re) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℝ, 0 ≤ r → δ * (1 + r) ≤ ‖t + (r : ℂ)‖ := by
  by_cases h : 0 < t.re
  · refine ⟨min t.re 1, lt_min h one_pos, min_le_right _ _, fun r hr => ?_⟩
    have h1 : (t + (r : ℂ)).re ≤ ‖t + (r : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.add_re, Complex.ofReal_re] at h1
    have h2 := min_le_left t.re 1
    have h3 := min_le_right t.re 1
    nlinarith [mul_le_mul_of_nonneg_right h3 hr]
  · have hy := ht.resolve_right h
    have hy' : 0 < |t.im| := abs_pos.2 hy
    have hx := abs_nonneg t.re
    refine ⟨|t.im| / (|t.im| + 1 + |t.re|), by positivity,
      (div_le_one (by positivity)).2 (by linarith), fun r hr => ?_⟩
    have h1 : |t.im| ≤ ‖t + (r : ℂ)‖ := by simpa using Complex.abs_im_le_norm (t + (r : ℂ))
    have h2 : |t.re + r| ≤ ‖t + (r : ℂ)‖ := by simpa using Complex.abs_re_le_norm (t + (r : ℂ))
    have h3 : r - |t.re| ≤ |t.re + r| := by
      have := neg_abs_le t.re
      have := le_abs_self (t.re + r)
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans h2) hy'.le,
      mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 + |t.re|)]

/-- The permanent with `k` columns `v + X w`, as a real polynomial. -/
noncomputable def polyP (k : ℕ) (v w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  (colMat k (fun i => C (v i) + X * C (w i)) (A.map C)).permanent

lemma polyP_eval (k : ℕ) (v w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    eval t (polyP k v w A) = (colMat k (fun i => v i + t * w i) A).permanent := by
  have := perm_map (evalRingHom t) (colMat k (fun i => C (v i) + X * C (w i)) (A.map C))
  rw [coe_evalRingHom] at this
  rw [polyP, this, colMat_map]
  congr 1
  congr 1
  · ext i; simp; exact mul_comm _ _
  · ext i j; simp

lemma polyP_evalC (k : ℕ) (v w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (t : ℂ) :
    eval t ((polyP k v w A).map (algebraMap ℝ ℂ))
      = (colMat k (fun i => (v i : ℂ) + t * (w i : ℂ)) (A.map Complex.ofRealHom)).permanent := by
  have := perm_map (eval₂RingHom (algebraMap ℝ ℂ) t)
    (colMat k (fun i => C (v i) + X * C (w i)) (A.map C))
  rw [coe_eval₂RingHom] at this
  rw [eval_map, polyP, this, colMat_map]
  congr 1
  congr 1
  · ext i; simp; exact mul_comm _ _
  · ext i j; simp

lemma polyP_natDegree (k : ℕ) (v w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (polyP k v w A).natDegree ≤ k := by
  unfold polyP permanent
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ i : Fin n, (if (i : ℕ) < k then 1 else 0) := sum_le_sum fun i _ => by
          simp only [colMat, of_apply, map_apply]
          split_ifs
          · compute_degree
          · simp
    _ = #{i : Fin n | (i : ℕ) < k} := by simp
    _ ≤ k := by rw [Fin.card_filter_val_lt]; exact min_le_right _ _

lemma main_pos (v w : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) (k : ℕ) (hk : k ≤ n) :
    ∃ m : ℕ, m ≤ k ∧ ∃ a : ℝ, 0 ≤ a ∧ ∃ r : Fin m → ℝ, (∀ i, 0 ≤ r i) ∧
      polyP k v w A = C a * ∏ i, (X + C (r i)) := by
  have h1 : 0 < eval 1 (polyP k v w A) := by
    rw [polyP_eval]
    refine perm_pos _ fun i j => ?_
    simp only [colMat, of_apply]
    split_ifs
    · have := hv i; have := hw i; linarith
    · exact hA i j
  obtain ⟨m, hm, a, ha, r, hr, heq⟩ := factor (polyP k v w A) h1.le (by
    intro t ht
    by_contra hcon
    have ht' : t.im ≠ 0 ∨ 0 < t.re := by
      by_contra hc
      rw [not_or, not_not, not_lt] at hc
      exact hcon ⟨hc.1, hc.2⟩
    rw [polyP_evalC] at ht
    exact nonvanish v w hv hw A hA k hk t ht' ht)
  exact ⟨m, hm.trans (polyP_natDegree k v w A), a, ha, r, hr, heq⟩

lemma bound (p : ℝ[X]) (k m : ℕ) (hm : m ≤ k) (a : ℝ) (ha : 0 ≤ a) (r : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i) (heq : p = C a * ∏ i, (X + C (r i))) (t : ℂ) (δ : ℝ) (h0 : 0 < δ)
    (h1 : δ ≤ 1) (hδ : ∀ r : ℝ, 0 ≤ r → δ * (1 + r) ≤ ‖t + (r : ℂ)‖) :
    δ ^ k * eval 1 p ≤ ‖eval t (p.map (algebraMap ℝ ℂ))‖ := by
  have e1 : eval 1 p = a * ∏ i, (1 + r i) := by
    rw [heq]; simp [eval_prod]
  have e2 : ‖eval t (p.map (algebraMap ℝ ℂ))‖ = a * ∏ i, ‖t + (r i : ℂ)‖ := by
    rw [heq]
    simp [eval_prod, Polynomial.map_prod, abs_of_nonneg ha]
  rw [e1, e2]
  have hP : 0 ≤ ∏ i, (1 + r i) := prod_nonneg fun i _ => by have := hr i; linarith
  calc δ ^ k * (a * ∏ i, (1 + r i)) ≤ δ ^ m * (a * ∏ i, (1 + r i)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1 hm) (mul_nonneg ha hP)
    _ = a * ∏ i, (δ * (1 + r i)) := by
        rw [prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ a * ∏ i, ‖t + (r i : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => mul_nonneg h0.le
          (by have := hr i; linarith)) fun i _ => hδ _ (hr i)) ha

lemma limit_bound (v w : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (hk : k ≤ n) (t : ℂ)
    (ht : t.im ≠ 0 ∨ 0 < t.re) :
    ∃ δ : ℝ, 0 < δ ∧
      δ ^ k * eval 1 (polyP k v w A) ≤ ‖eval t ((polyP k v w A).map (algebraMap ℝ ℂ))‖ := by
  obtain ⟨δ, h0, h1, hδ⟩ := exists_delta t ht
  refine ⟨δ, h0, ?_⟩
  set S : Set ℝ := {ε : ℝ | δ ^ k * eval 1 (polyP k (fun i => v i + ε) (fun i => w i + ε)
      (Matrix.of fun i j => A i j + ε)) ≤
    ‖eval t ((polyP k (fun i => v i + ε) (fun i => w i + ε)
      (Matrix.of fun i j => A i j + ε)).map (algebraMap ℝ ℂ))‖} with hS
  have hclosed : IsClosed S := by
    rw [hS]
    simp only [polyP_eval, polyP_evalC]
    refine isClosed_le (continuous_const.mul ?_) (Continuous.norm ?_)
    · simp only [permanent, colMat, of_apply]
      exact continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ => by
        split_ifs <;> fun_prop
    · simp only [permanent, colMat, of_apply, map_apply, Complex.ofRealHom_eq_coe]
      exact continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ => by
        split_ifs <;> fun_prop
  have hsub : Set.Ioi (0 : ℝ) ⊆ S := by
    intro ε hε
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨m, hm, a, ha, r, hr, heq⟩ := main_pos (fun i => v i + ε) (fun i => w i + ε)
      (fun i => by have := hv i; linarith) (fun i => by have := hw i; linarith)
      (Matrix.of fun i j => A i j + ε) (fun i j => by
        have := hA i j; simp only [of_apply]; linarith) k hk
    exact bound _ k m hm a ha r hr heq t δ h0 h1 hδ
  have hcl : closure (Set.Ioi (0 : ℝ)) ⊆ S := hclosed.closure_subset_iff.2 hsub
  rw [closure_Ioi] at hcl
  have h00 : (0 : ℝ) ∈ S := hcl Set.self_mem_Ici
  have e1 : (fun i => v i + (0 : ℝ)) = v := by ext; simp
  have e2 : (fun i => w i + (0 : ℝ)) = w := by ext; simp
  have e3 : (Matrix.of fun i j => A i j + (0 : ℝ)) = A := by ext; simp
  rw [hS, Set.mem_ofPred_eq, e1, e2, e3] at h00
  exact h00

end

lemma proof : H1 := by
  intro n k v w A hv hw hA
  have hkn : min k n ≤ n := min_le_right _ _
  have hmat : ∀ t : ℝ,
      (Matrix.of fun i j : Fin n => if (j : ℕ) < k then v i + t * w i else A i j).permanent
        = eval t (polyP (min k n) v w A) := by
    intro t
    rw [polyP_eval]
    congr 1
    ext i j
    simp only [colMat, of_apply]
    have hj : ((j : ℕ) < k ↔ (j : ℕ) < min k n) := by
      have := j.isLt
      omega
    simp only [hj]
  have hnn : 0 ≤ eval 1 (polyP (min k n) v w A) := by
    rw [polyP_eval]
    refine Finset.sum_nonneg fun σ _ => prod_nonneg fun i _ => ?_
    simp only [colMat, of_apply]
    split_ifs
    · have := hv (σ i); have := hw (σ i); linarith
    · exact hA _ _
  by_cases h1 : eval 1 (polyP (min k n) v w A) = 0
  · have hz : ∀ t : ℝ, eval t (polyP (min k n) v w A) = 0 := by
      intro t
      rw [polyP_eval] at h1 ⊢
      unfold permanent at h1 ⊢
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => prod_nonneg fun i _ => by
        simp only [colMat, of_apply]
        split_ifs
        · have := hv (σ i); have := hw (σ i); linarith
        · exact hA _ _)).1 h1
      refine Finset.sum_eq_zero fun σ hσ => ?_
      obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.1 (h2 σ hσ)
      refine prod_eq_zero (mem_univ i) ?_
      simp only [colMat, of_apply] at hi ⊢
      split_ifs at hi ⊢ with hh
      · have a1 := hv (σ i)
        have a2 := hw (σ i)
        have a3 : v (σ i) = 0 := by linarith
        have a4 : w (σ i) = 0 := by linarith
        rw [a3, a4]; ring
      · exact hi
    refine ⟨0, Nat.zero_le _, 0, le_rfl, fun i => i.elim0, fun i => i.elim0, fun t => ?_⟩
    rw [hmat, hz t]; simp
  · have hpos : 0 < eval 1 (polyP (min k n) v w A) := lt_of_le_of_ne hnn (Ne.symm h1)
    obtain ⟨m, hm, a, ha, r, hr, heq⟩ := factor (polyP (min k n) v w A) hnn (by
      intro t ht
      by_contra hcon
      have ht' : t.im ≠ 0 ∨ 0 < t.re := by
        by_contra hc
        rw [not_or, not_not, not_lt] at hc
        exact hcon ⟨hc.1, hc.2⟩
      obtain ⟨δ, h0, hb⟩ := limit_bound v w hv hw A hA (min k n) hkn t ht'
      rw [ht, norm_zero] at hb
      have := mul_pos (pow_pos h0 (min k n)) hpos
      linarith)
    refine ⟨m, (hm.trans (polyP_natDegree _ v w A)).trans (min_le_left _ _), a, ha, r, hr,
      fun t => ?_⟩
    rw [hmat, heq]
    simp [eval_prod]

end H1Impl

namespace H2Impl

open Matrix Finset

lemma proof : H2 := by
  classical
  intro n k hk hkn v w C
  let p : Fin n := ⟨k - 1, by omega⟩
  have hp : p.val < k := by dsimp [p]; omega
  let A (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if j.val < k then v i + t * w i else C i j
  let B (j : Fin n) : Matrix (Fin n) (Fin n) ℝ := (A 0).updateCol j w
  have exch (j : Fin n) (hj : j.val < k) : (B j).permanent = (B p).permanent := by
    rw [← Matrix.permanent_permute_rows (Equiv.swap p j) (B p)]
    congr 1
    ext i l
    by_cases hl : l = j
    · subst l
      simp [B, Matrix.submatrix_apply]
    by_cases hlp : l = p
    · subst l
      have hjp := Ne.symm hl
      simp [B, A, Matrix.submatrix_apply, hl, hjp, hp, hj]
    · simp [B, Matrix.submatrix_apply, hl, hlp,
        Equiv.swap_apply_of_ne_of_ne hlp hl]
  have hf (σ : Equiv.Perm (Fin n)) (j : Fin n) :
      HasDerivAt (fun t => A t (σ j) j) (if j.val < k then w (σ j) else 0) 0 := by
    by_cases hj : j.val < k
    · simpa [A, hj, Pi.add_def] using ((hasDerivAt_const (0 : ℝ) (v (σ j))).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (w (σ j))))
    · simpa [A, hj] using hasDerivAt_const (0 : ℝ) (C (σ j) j)
  have hpterm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
      (∏ l ∈ univ.erase j, A 0 (σ l) l) • (if j.val < k then w (σ j) else 0) =
      if j.val < k then ∏ l, B j (σ l) l else 0 := by
    by_cases hj : j.val < k
    · simp only [if_pos hj, smul_eq_mul]
      rw [← prod_erase_mul _ _ (mem_univ j)]
      congr 1
      · apply prod_congr rfl
        intro l hl
        simp [B, (mem_erase.mp hl).1]
      · simp [B]
    · simp [hj]
  have hd := HasDerivAt.fun_sum (u := univ) (fun σ _ =>
    HasDerivAt.fun_finsetProd (u := univ) (fun j _ => hf σ j))
  simp_rw [hpterm] at hd
  rw [sum_comm] at hd
  have one (j : Fin n) : (∑ σ : Equiv.Perm (Fin n), if j.val < k then ∏ l, B j (σ l) l else 0) =
      if j.val < k then (B p).permanent else 0 := by
    by_cases hj : j.val < k
    · simpa only [if_pos hj, Matrix.permanent] using exch j hj
    · simp [hj]
  simp_rw [one] at hd
  let e : Fin k ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  have hs : (univ.filter fun j : Fin n => j.val < k) = univ.map e := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · exact fun h => ⟨⟨j.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [← sum_filter, sum_const, hs, card_map, card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  have he : B p = Matrix.of (fun i j : Fin n =>
      if j.val + 1 < k then v i else if j.val + 1 = k then w i else C i j) := by
    ext i j
    by_cases h : j = p
    · subst j
      simp [B, p, show k - 1 + 1 = k by omega]
    · have hh : j.val ≠ k - 1 := fun hv => h (Fin.ext hv)
      simp [B, A, h, show j.val + 1 ≠ k by omega,
        show (j.val + 1 < k) ↔ j.val < k by omega]
  rw [he] at hd
  exact hd

end H2Impl

namespace H3Impl

open Finset Filter Topology

/-- AM-GM in power form. -/
lemma h3_prod_le_avg_pow {k : ℕ} (hk : 0 < k) (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  have h := Real.geom_mean_le_arith_mean (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) z
    (fun _ _ => zero_le_one) (by simp [hk]) (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have hP : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => hz i
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  calc ∏ i, z i = ((∏ i, z i) ^ ((k : ℝ))⁻¹) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP, inv_mul_cancel₀ hkr.ne', Real.rpow_one]
    _ ≤ ((∑ i, z i) / k) ^ k :=
        pow_le_pow_left₀ (Real.rpow_nonneg hP _) h k

/-- `prod (1 + t / r i)` bound. -/
lemma h3_one_add_bound {k : ℕ} (hk : 0 < k) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ)
    (ht : 0 ≤ t) :
    ∏ i, (1 + t / r i) ≤ (1 + t * (∑ i, 1 / r i) / k) ^ k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  refine (h3_prod_le_avg_pow hk _ fun i => by have := hr i; positivity).trans_eq ?_
  congr 1
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sum]
  field_simp

/-- Optimal choice of `t`. -/
lemma h3_opt_t {k : ℕ} (hk : 2 ≤ k) (a0 a1 : ℝ) (h0 : 0 < a0) (h1 : 0 < a1) :
    let t := k * a0 / ((k - 1) * a1)
    0 < t ∧ a0 * (1 + a1 * t / (k * a0)) ^ k / t = a1 * ((k : ℝ) / (k - 1)) ^ (k - 1) := by
  intro t
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hkm : (0 : ℝ) < k - 1 := by linarith
  have hkp : (0 : ℝ) < k := by linarith
  refine ⟨by positivity, ?_⟩
  have e : 1 + a1 * t / (k * a0) = (k : ℝ) / (k - 1) := by
    simp only [t]; field_simp; ring
  rw [e]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ, t]
  push_cast at hkm ⊢
  field_simp

/-- Derivative of `a * prod (t + r i)` at `0`. -/
lemma h3_deriv_formula {m : ℕ} (a : ℝ) (r : Fin m → ℝ) (D : ℝ)
    (h : HasDerivAt (fun t : ℝ => a * ∏ i, (t + r i)) D 0) :
    D = a * ∑ i, ∏ j ∈ univ.erase i, r j := by
  have h1 : HasDerivAt (fun t : ℝ => ∏ i, (t + r i))
      (∑ i, (∏ j ∈ univ.erase i, (0 + r j)) • (1 : ℝ)) 0 :=
    HasDerivAt.fun_finsetProd (fun i _ => (hasDerivAt_id' (0 : ℝ)).add_const (r i))
  have h2 := h.unique (h1.const_mul a)
  simpa [smul_eq_mul] using h2

lemma h3_D_nonneg {m : ℕ} (a : ℝ) (r : Fin m → ℝ) (ha : 0 ≤ a) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ a * ∑ i, ∏ j ∈ univ.erase i, r j :=
  mul_nonneg ha (sum_nonneg fun _ _ => prod_nonneg fun j _ => hr j)

/-- Zero case: if `r i0 = 0`, then `L ≤ a * prod_{j ≠ i0} r j` (limit `t → 0`). -/
lemma h3_zero_case {m : ℕ} (a L : ℝ) (r : Fin m → ℝ) (i0 : Fin m) (hi0 : r i0 = 0)
    (h : ∀ t : ℝ, 0 < t → L * t ≤ a * ∏ i, (t + r i)) :
    L ≤ a * ∏ j ∈ univ.erase i0, r j := by
  have hq : ∀ t : ℝ, 0 < t → L ≤ a * ∏ j ∈ univ.erase i0, (t + r j) := by
    intro t ht
    have h1 := h t ht
    have hprod : ∏ i, (t + r i) = (t + r i0) * ∏ j ∈ univ.erase i0, (t + r j) :=
      (Finset.mul_prod_erase univ (fun i => t + r i) (mem_univ i0)).symm
    rw [hprod, hi0, add_zero] at h1
    have e : a * (t * ∏ j ∈ univ.erase i0, (t + r j)) =
        (a * ∏ j ∈ univ.erase i0, (t + r j)) * t := by ring
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 ht
  have hcont : Continuous (fun t : ℝ => a * ∏ j ∈ univ.erase i0, (t + r j)) := by
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), L ≤ a * ∏ j ∈ univ.erase i0, (t + r j) :=
    eventually_nhdsWithin_of_forall fun t ht => hq t ht
  have := ge_of_tendsto hlim hev
  simpa using this

/-- AM-GM with `p+1` terms (one term `1`, `p` terms `(p+1)/p`). -/
lemma h3_amgm_step (p : ℕ) (hp : 1 ≤ p) :
    (((p : ℝ) + 1) / p) ^ p ≤ (((p : ℝ) + 2) / ((p : ℝ) + 1)) ^ (p + 1) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp0 : (p : ℝ) ≠ 0 := hpr.ne'
  let z : Fin (p + 1) → ℝ := fun i => if (i : ℕ) = 0 then 1 else ((p : ℝ) + 1) / p
  have hz : ∀ i, 0 ≤ z i := fun i => by
    simp only [z]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (by linarith) hpr.le
  have h := h3_prod_le_avg_pow (by omega : 0 < p + 1) z hz
  have hprod : ∏ i, z i = (((p : ℝ) + 1) / p) ^ p := by
    rw [Fin.prod_univ_succ]
    simp [z, Fin.succ_ne_zero, div_pow]
  have hsum : ∑ i, z i = (p : ℝ) + 2 := by
    rw [Fin.sum_univ_succ]
    simp [z, Fin.succ_ne_zero]
    field_simp
    ring
  rw [hprod, hsum] at h
  push_cast at h
  exact h

lemma h3_g_step (n : ℕ) (hn : 1 ≤ n) :
    ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - 1) ≤ (((n : ℝ) - 1) / n) ^ (n - 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    norm_num
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have hp : 1 ≤ p := by omega
    have hpr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have A := h3_amgm_step p hp
    rw [show p + 1 + 1 - 1 = p + 1 by omega, show p + 1 - 1 = p by omega]
    push_cast
    have e1 : ((p : ℝ) + 1 + 1 - 1) / ((p : ℝ) + 1 + 1) = (((p : ℝ) + 2) / ((p : ℝ) + 1))⁻¹ := by
      rw [inv_div]; ring
    have e2 : ((p : ℝ) + 1 - 1) / ((p : ℝ) + 1) = (((p : ℝ) + 1) / (p : ℝ))⁻¹ := by
      rw [inv_div]; ring
    rw [e1, e2, inv_pow, inv_pow]
    exact inv_anti₀ (pow_pos (div_pos (by linarith) hpr) _) A

lemma h3_g_anti (m d : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    (((d : ℝ) - 1) / d) ^ (d - 1) ≤ (((m : ℝ) - 1) / m) ^ (m - 1) := by
  induction d, hmd using Nat.le_induction with
  | base => exact le_refl _
  | succ n hmn ih => exact le_trans (h3_g_step n (by omega)) ih

/-- Positive core: all `r i > 0`, `a > 0`, `k ≥ 2` factors. -/
lemma h3_core_pos {k : ℕ} (hk : 2 ≤ k) (a L D : ℝ) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (ha : 0 < a) (hD : D = a * ∑ i, ∏ j ∈ univ.erase i, r j)
    (h : ∀ t : ℝ, 0 < t → L * t ≤ a * ∏ i, (t + r i)) :
    (((k : ℝ) - 1) / k) ^ (k - 1) * L ≤ D := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hPpos : 0 < ∏ i, r i := prod_pos fun i _ => hr i
  have hsum : ∑ i, ∏ j ∈ univ.erase i, r j = (∏ i, r i) * ∑ i, 1 / r i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← prod_erase_mul univ r (mem_univ i)]
    have := (hr i).ne'
    field_simp
  have hDS : D = (a * ∏ i, r i) * ∑ i, 1 / r i := by
    rw [hD, hsum]; ring
  have ha0 : 0 < a * ∏ i, r i := mul_pos ha hPpos
  have hS : 0 < ∑ i, 1 / r i := sum_pos (fun i _ => by have := hr i; positivity) univ_nonempty
  have ha1 : 0 < D := by rw [hDS]; exact mul_pos ha0 hS
  have key : ∀ t : ℝ, 0 < t → L * t ≤ (a * ∏ i, r i) * (1 + D * t / (k * (a * ∏ i, r i))) ^ k := by
    intro t ht
    have h1 := h t ht
    have h2 : ∏ i, (t + r i) = (∏ i, r i) * ∏ i, (1 + t / r i) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := (hr i).ne'
      field_simp
      ring
    have h3 := h3_one_add_bound (by omega) r hr t ht.le
    have hk0 : (k : ℝ) ≠ 0 := by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      exact this.ne'
    have h4 : 1 + t * (∑ i, 1 / r i) / k = 1 + D * t / (k * (a * ∏ i, r i)) := by
      rw [hDS]
      have : a * ∏ i, r i ≠ 0 := ha0.ne'
      field_simp
    calc L * t ≤ a * ∏ i, (t + r i) := h1
      _ = (a * ∏ i, r i) * ∏ i, (1 + t / r i) := by rw [h2]; ring
      _ ≤ (a * ∏ i, r i) * (1 + t * (∑ i, 1 / r i) / k) ^ k :=
          mul_le_mul_of_nonneg_left h3 ha0.le
      _ = (a * ∏ i, r i) * (1 + D * t / (k * (a * ∏ i, r i))) ^ k := by rw [h4]
  obtain ⟨htpos, heq⟩ := h3_opt_t hk (a * ∏ i, r i) D ha0 ha1
  have hL2 : L ≤ D * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) := by
    rw [← heq]
    exact (le_div_iff₀ htpos).mpr (key _ htpos)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hc : (((k : ℝ) - 1) / k) * ((k : ℝ) / ((k : ℝ) - 1)) = 1 := by
    have : (k : ℝ) - 1 ≠ 0 := by linarith
    have : (k : ℝ) ≠ 0 := by linarith
    field_simp
  calc (((k : ℝ) - 1) / k) ^ (k - 1) * L
      ≤ (((k : ℝ) - 1) / k) ^ (k - 1) * (D * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left hL2 (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    _ = D * ((((k : ℝ) - 1) / k) * ((k : ℝ) / ((k : ℝ) - 1))) ^ (k - 1) := by rw [mul_pow]; ring
    _ = D := by rw [hc, one_pow, mul_one]

/-- Proof of H3. -/
lemma proof : H3 := by
  intro d m hd hmd a r L D ha hr hL hder
  have hDf := h3_deriv_formula a r D hder
  have hD0 : 0 ≤ D := hDf ▸ h3_D_nonneg a r ha hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hg0 : 0 ≤ (((d : ℝ) - 1) / d) ^ (d - 1) :=
    pow_nonneg (div_nonneg (by linarith) hdpos.le) _
  have hg1 : (((d : ℝ) - 1) / d) ^ (d - 1) ≤ 1 :=
    pow_le_one₀ (div_nonneg (by linarith) hdpos.le) ((div_le_one hdpos).mpr (by linarith))
  rcases le_or_gt L 0 with hL0 | hLpos
  · have := mul_nonneg hg0 (neg_nonneg.mpr hL0)
    linarith
  · rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exfalso
      subst hm0
      have h1 := hL ((a + 1) / L) (div_pos (by linarith) hLpos)
      have e : L * ((a + 1) / L) = a + 1 := by field_simp
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
      rw [e] at h1
      linarith
    · by_cases hz : ∃ i0, r i0 = 0
      · obtain ⟨i0, hi0⟩ := hz
        have hle := h3_zero_case a L r i0 hi0 hL
        have hLD : L ≤ D := by
          rw [hDf]
          refine hle.trans (mul_le_mul_of_nonneg_left ?_ ha)
          exact single_le_sum (f := fun i => ∏ j ∈ univ.erase i, r j)
            (fun i _ => prod_nonneg fun j _ => hr j) (mem_univ i0)
        calc (((d : ℝ) - 1) / d) ^ (d - 1) * L ≤ 1 * L := mul_le_mul_of_nonneg_right hg1 hLpos.le
          _ ≤ D := by linarith
      · push Not at hz
        have hpos : ∀ i, 0 < r i := fun i => lt_of_le_of_ne (hr i) (hz i).symm
        have ha' : 0 < a := by
          rcases lt_or_eq_of_le ha with h | h
          · exact h
          · exfalso
            have := hL 1 one_pos
            rw [← h] at this
            simp at this
            linarith
        by_cases hm1 : m = 1
        · subst hm1
          have hDa : D = a := by rw [hDf]; simp
          have hLa : L ≤ a := by
            by_contra hcon
            push Not at hcon
            have hLa' : 0 < L - a := by linarith
            have ht : 0 < (a * r 0 + 1) / (L - a) :=
              div_pos (by have := mul_nonneg ha (hr 0); linarith) hLa'
            have hh := hL _ ht
            rw [Fin.prod_univ_one] at hh
            have e : (L - a) * ((a * r 0 + 1) / (L - a)) = a * r 0 + 1 := by
              field_simp
            nlinarith
          have : (((d : ℝ) - 1) / d) ^ (d - 1) * L ≤ 1 * L := mul_le_mul_of_nonneg_right hg1 hLpos.le
          linarith
        · have hm2 : 2 ≤ m := by omega
          have hcore := h3_core_pos hm2 a L D r hpos ha' (hDf) hL
          have hmono := h3_g_anti m d hmpos hmd
          calc (((d : ℝ) - 1) / d) ^ (d - 1) * L ≤ (((m : ℝ) - 1) / m) ^ (m - 1) * L :=
                mul_le_mul_of_nonneg_right hmono hLpos.le
            _ ≤ D := hcore

end H3Impl

namespace Reduction

open Matrix Finset Nat

/-- Weighted AM-GM: for doubly stochastic `M` and positive `x`, `prod x ≤ prod (M x)`. -/
lemma cap_ge_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ doublyStochastic ℝ (Fin n))
    (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    ∏ j, x j ≤ ∏ i, ∑ j, M i j * x j := by
  obtain ⟨h0, hr, hc⟩ := hM
  have hrow : ∀ i, ∑ j, M i j = 1 := fun i => by
    have := congrFun hr i; simpa [mulVec, dotProduct] using this
  have hcol : ∀ j, ∑ i, M i j = 1 := fun j => by
    have := congrFun hc j; simpa [vecMul, dotProduct] using this
  calc ∏ j, x j = ∏ j, x j ^ (∑ i, M i j) := by simp [hcol]
    _ = ∏ j, ∏ i, x j ^ M i j := by
        refine prod_congr rfl fun j _ => ?_
        rw [Real.rpow_sum_of_pos (hx j)]
    _ = ∏ i, ∏ j, x j ^ M i j := prod_comm
    _ ≤ ∏ i, ∑ j, M i j * x j := by
        refine prod_le_prod (fun i _ => prod_nonneg fun j _ => (Real.rpow_nonneg (hx j).le _))
          fun i _ => ?_
        exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun j _ => h0 i j) (hrow i)
          (fun j _ => (hx j).le)

/-- The permanent of a matrix all of whose columns equal `u` is `n! * prod u`. -/
lemma permanent_const_cols {n : ℕ} (u : Fin n → ℝ) :
    (Matrix.of fun i (_ : Fin n) => u i).permanent = (n ! : ℝ) * ∏ i, u i := by
  simp only [permanent, of_apply]
  have : ∀ σ : Equiv.Perm (Fin n), ∏ i, u (σ i) = ∏ i, u i := fun σ => Equiv.prod_comp σ u
  simp only [this, sum_const, nsmul_eq_mul]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

lemma pow_self_ne_zero (n : ℕ) : ((n : ℝ) ^ n) ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact pow_ne_zero _ (by exact_mod_cast h.ne')

/-- Telescoping of the constants: `((k+1-1)/(k+1))^k * (k+1)^(k+1) = k^k * (k+1)`. -/
lemma const_step (k : ℕ) :
    ((((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 - 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)
      = (k : ℝ) ^ k * ((k : ℝ) + 1) := by
  push_cast
  simp only [add_sub_cancel_right]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow, pow_succ]
  field_simp

lemma main (hH1 : H1) (hH2 : H2) (hH3 : H3) : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M ∈ doublyStochastic ℝ (Fin n) → (n : ℝ) ^ (- (n : ℤ)) * (n.factorial : ℝ) ≤ M.permanent := by
  intro n M hM
  have hM0 : ∀ i j, 0 ≤ M i j := hM.1
  set c : ℝ := (n ! : ℝ) / (n : ℝ) ^ n with hc
  have key : ∀ j : ℕ, j ≤ n → ∀ y : Fin n → ℝ, (∀ l, 0 < y l) →
      c * ((n - j : ℕ) : ℝ) ^ (n - j) * ∏ l : Fin n, (if (l : ℕ) < n - j then y l else 1) ≤
        (Matrix.of fun i jj : Fin n => if (jj : ℕ) < n - j then
          ∑ l : Fin n, (if (l : ℕ) < n - j then M i l * y l else 0) else M i jj).permanent := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      simp only [Nat.sub_zero, Fin.is_lt, if_true]
      rw [permanent_const_cols]
      have h1 := cap_ge_one M hM y hy
      have : c * (n : ℝ) ^ n = n ! := by
        rw [hc]; exact div_mul_cancel₀ _ (pow_self_ne_zero n)
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    | succ j ih =>
      intro hj y hy
      obtain ⟨k', hk'⟩ : ∃ k', n - j = k' + 1 := ⟨n - j - 1, by omega⟩
      have hk'' : n - (j + 1) = k' := by omega
      have ihk := ih (by omega)
      rw [hk'] at ihk
      rw [hk'']
      have hk'n : k' < n := by omega
      set idx : Fin n := ⟨k', hk'n⟩ with hidx
      set v : Fin n → ℝ := fun i => ∑ l : Fin n, (if (l : ℕ) < k' then M i l * y l else 0) with hv
      set w : Fin n → ℝ := fun i => M i idx with hw
      set P : ℝ := ∏ l : Fin n, (if (l : ℕ) < k' then y l else 1) with hP
      have hv0 : ∀ i, 0 ≤ v i := fun i => sum_nonneg fun l _ => by
        split_ifs
        · exact mul_nonneg (hM0 i l) (hy l).le
        · exact le_refl _
      have hw0 : ∀ i, 0 ≤ w i := fun i => hM0 i idx
      obtain ⟨m, hm, a, ha, r, hr, hfac⟩ := hH1 n (k' + 1) v w M hv0 hw0 hM0
      have hder := hH2 n (k' + 1) (by omega) (by omega) v w M
      have hfun : (fun t : ℝ =>
          (Matrix.of fun i jj : Fin n => if (jj : ℕ) < k' + 1 then v i + t * w i
            else M i jj).permanent) = fun t => a * ∏ i, (t + r i) := funext hfac
      rw [hfun] at hder
      have hline : ∀ t : ℝ, 0 < t →
          (c * ((k' + 1 : ℕ) : ℝ) ^ (k' + 1) * P) * t ≤ a * ∏ i, (t + r i) := by
        intro t ht
        have hyt : ∀ l, 0 < Function.update y idx t l := by
          intro l
          by_cases hl : l = idx
          · subst hl; simp [ht]
          · simp [Function.update_of_ne hl, hy l]
        have h := ihk (Function.update y idx t) hyt
        have hprod : ∏ l : Fin n, (if (l : ℕ) < k' + 1 then Function.update y idx t l else 1)
            = P * t := by
          rw [show P * t = P * ∏ l : Fin n, (if l = idx then t else 1) by simp, hP,
            ← prod_mul_distrib]
          refine prod_congr rfl fun l _ => ?_
          by_cases hl : l = idx
          · subst hl; simp [hidx]
          · have hl' : (l : ℕ) ≠ k' := fun h => hl (Fin.ext h)
            rw [Function.update_of_ne hl, if_neg hl]
            by_cases hlt : (l : ℕ) < k'
            · simp [hlt, show (l : ℕ) < k' + 1 by omega]
            · simp [hlt, show ¬ (l : ℕ) < k' + 1 by omega]
        have hmat : (Matrix.of fun i jj : Fin n => if (jj : ℕ) < k' + 1 then
            ∑ l : Fin n, (if (l : ℕ) < k' + 1 then M i l * Function.update y idx t l else 0)
            else M i jj) =
            (Matrix.of fun i jj : Fin n => if (jj : ℕ) < k' + 1 then v i + t * w i
              else M i jj) := by
          ext i jj
          simp only [of_apply]
          split_ifs with hjj
          · rw [hv, hw]
            simp only
            rw [show t * M i idx = ∑ l : Fin n, (if l = idx then t * M i l else 0) by simp,
              ← sum_add_distrib]
            refine sum_congr rfl fun l _ => ?_
            by_cases hl : l = idx
            · subst hl; simp [hidx, mul_comm]
            · rw [Function.update_of_ne hl, if_neg hl]
              have hl' : (l : ℕ) ≠ k' := fun h => hl (Fin.ext h)
              by_cases hlt : (l : ℕ) < k'
              · simp [hlt, show (l : ℕ) < k' + 1 by omega]
              · simp [hlt, show ¬ (l : ℕ) < k' + 1 by omega]
          · rfl
        rw [hprod, hmat, hfac] at h
        linarith [h]
      have h3 := hH3 (k' + 1) m (by omega) hm a r _ _ ha hr hline hder
      have hY : (Matrix.of fun i jj : Fin n =>
          if (jj : ℕ) + 1 < k' + 1 then v i else if (jj : ℕ) + 1 = k' + 1 then w i else M i jj) =
          (Matrix.of fun i jj : Fin n => if (jj : ℕ) < k' then
            ∑ l : Fin n, (if (l : ℕ) < k' then M i l * y l else 0) else M i jj) := by
        ext i jj
        simp only [of_apply]
        by_cases h1 : (jj : ℕ) < k'
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
          by_cases h2 : (jj : ℕ) = k'
          · rw [if_pos (by omega), hw]
            simp only
            congr 1
            exact Fin.ext h2.symm
          · rw [if_neg (by omega)]
      rw [hY] at h3
      have hcs := const_step k'
      have hPnn : 0 ≤ P := prod_nonneg fun l _ => by
        split_ifs
        · exact (hy l).le
        · exact zero_le_one
      have hpos : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
      have h4 : ((k' : ℝ) + 1) * (c * (k' : ℝ) ^ k' * P) ≤ ((k' : ℝ) + 1) *
          (Matrix.of fun i jj : Fin n => if (jj : ℕ) < k' then
            ∑ l : Fin n, (if (l : ℕ) < k' then M i l * y l else 0) else M i jj).permanent := by
        have e : ((((k' + 1 : ℕ) : ℝ) - 1) / ((k' + 1 : ℕ) : ℝ)) ^ (k' + 1 - 1) *
            (c * ((k' + 1 : ℕ) : ℝ) ^ (k' + 1) * P) = ((k' : ℝ) + 1) * (c * (k' : ℝ) ^ k' * P) := by
          calc _ = c * P * (((((k' + 1 : ℕ) : ℝ) - 1) / ((k' + 1 : ℕ) : ℝ)) ^ (k' + 1 - 1) *
                ((k' + 1 : ℕ) : ℝ) ^ (k' + 1)) := by ring
            _ = _ := by rw [hcs]; ring
        rw [← e]
        push_cast at h3 ⊢
        exact h3
      exact le_of_mul_le_mul_left h4 hpos
  have h0 := key n le_rfl (fun _ => 1) (fun _ => zero_lt_one)
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.not_lt_zero, if_false, prod_const_one,
    CharP.cast_eq_zero] at h0
  have hMeq : (Matrix.of fun i jj : Fin n => M i jj) = M := by ext; rfl
  rw [hMeq] at h0
  rw [_root_.zpow_neg, zpow_natCast]
  calc ((n : ℝ) ^ n)⁻¹ * (n ! : ℝ) = c := by rw [hc, div_eq_inv_mul]
    _ ≤ M.permanent := h0

end Reduction

end OMA.Erdos499Vdw

theorem Rect725.vdw : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M ∈ doublyStochastic ℝ (Fin n) → (n : ℝ) ^ (- (n : ℤ)) * (n.factorial : ℝ) ≤ M.permanent :=
  OMA.Erdos499Vdw.Reduction.main
    OMA.Erdos499Vdw.H1Impl.proof
    OMA.Erdos499Vdw.H2Impl.proof
    OMA.Erdos499Vdw.H3Impl.proof

end

/- Lower bound for Latin rectangles. The recurrence follows @marcusbuffett's proof of
Erdos725.erdos_725.variants.yamamoto. -/

namespace Rect725
open Finset
open scoped Classical

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

private noncomputable def avoids {n} (F : Board n) := (univ : Finset (Perm n)).filter
  fun p => ∀ i, (i,p i) ∉ F

private abbrev Rect (r n : ℕ) := {M : Fin r → Fin n → Fin n // Erdos725.IsLatinRectangle M}

private noncomputable def permRow {r n} (M : Rect r n) (a : Fin r) : Perm n :=
  Equiv.ofBijective (M.val a) (Finite.injective_iff_bijective.1 (M.property.1 a))

private noncomputable def used {r n} (M : Rect r n) : Board n :=
  univ.image fun x : Fin r × Fin n => (x.2,M.val x.1 x.2)

private lemma mem_used {r n} {M : Rect r n} {i j : Fin n} :
    (i,j) ∈ used M ↔ ∃ a, M.val a i = j := by
  classical
  simp only [used,mem_image,mem_univ,true_and,Prod.exists,Prod.mk.injEq]
  aesop

private def tailRect {r n} (M : Rect (r+1) n) : Rect r n :=
  ⟨fun a => M.val a.succ,fun _ => M.property.1 _,fun i => (M.property.2 i).comp (Fin.succ_injective _)⟩

private noncomputable def splitRect {r n} (M : Rect (r+1) n) :
    Σ T : Rect r n, ↥(avoids (used T)) := by
  refine ⟨tailRect M, permRow M 0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro i h
  obtain ⟨a,ha⟩ := mem_used.mp h
  have he : M.val a.succ i = M.val 0 i := ha
  exact Fin.succ_ne_zero a (M.property.2 i he)

private def joinRect {r n} (x : Σ T : Rect r n, ↥(avoids (used T))) : Rect (r+1) n := by
  rcases x with ⟨M,p,hp⟩
  refine ⟨Fin.cons (α := fun _ => Fin n → Fin n) (p : Fin n → Fin n) M.val,?_,?_⟩
  · intro a
    cases a using Fin.cases with
    | zero => exact p.injective
    | succ a => exact M.property.1 a
  · intro i
    have he : (fun a => Fin.cons (α := fun _ => Fin n → Fin n) (p : Fin n → Fin n) M.val a i) =
        Fin.cons (p i) (fun a => M.val a i) := by
      funext a
      cases a using Fin.cases <;> rfl
    rw [he,Fin.cons_injective_iff]
    exact ⟨fun ⟨a,ha⟩ => (mem_filter.mp hp).2 i (mem_used.mpr ⟨a,ha⟩),M.property.2 i⟩

private noncomputable def extendEquiv (r n : ℕ) :
    Rect (r+1) n ≃ Σ T : Rect r n, ↥(avoids (used T)) where
  toFun := splitRect
  invFun := joinRect
  left_inv := by
    intro M
    apply Subtype.ext
    funext a
    cases a using Fin.cases <;> rfl
  right_inv := by
    rintro ⟨T,p,hp⟩
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    apply Subtype.ext
    exact Equiv.ext fun _ => rfl

private lemma recurrence (r n : ℕ) :
    (Erdos725.L (r+1) n : ℝ) = ∑ M : Rect r n, ((avoids (used M)).card:ℝ) := by
  classical
  unfold Erdos725.L
  rw [Nat.card_congr (extendEquiv r n),Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  simp

private lemma zero_rows (n : ℕ) : Erdos725.L 0 n = 1 := by
  let e : Rect 0 n ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ a => Fin.elim0 a⟩
    left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp)

private lemma factorial_lb (n : ℕ) : ((n : ℝ) / 3)^n ≤ (n.factorial : ℝ) := by
  have hexp : Real.exp (n : ℝ) ≤ (3 : ℝ)^n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hb := (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n).trans hexp
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hb

private lemma used_row {r n : ℕ} (M : Rect r n) (i : Fin n) :
    (univ.filter fun j => (i,j) ∈ used M).card = r := by
  have h : univ.filter (fun j => (i,j) ∈ used M) = univ.image (fun a => M.val a i) := by
    ext j
    simp [mem_used]
  rw [h, card_image_of_injective _ (M.property.2 i)]
  simp

private lemma used_col {r n : ℕ} (M : Rect r n) (j : Fin n) :
    (univ.filter fun i => (i,j) ∈ used M).card = r := by
  have h : univ.filter (fun i => (i,j) ∈ used M) =
      univ.image (fun a => (permRow M a).symm j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_used, Equiv.symm_apply_eq]
    exact exists_congr fun a => eq_comm
  have hi : Function.Injective (fun a => (permRow M a).symm j) := by
    intro a b hab
    apply M.property.2 ((permRow M a).symm j)
    change permRow M a ((permRow M a).symm j) = permRow M b ((permRow M a).symm j)
    change (permRow M a).symm j = (permRow M b).symm j at hab
    rw [Equiv.apply_symm_apply, hab, Equiv.apply_symm_apply]
  rw [h, card_image_of_injective _ hi]
  simp

private lemma sum_allowed {n r : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hp : (univ.filter P).card = r) :
    (∑ i, if ¬P i then (1:ℝ) else 0) = ((n-r:ℕ):ℝ) := by
  have h := Finset.card_filter_add_card_filter_not (s := univ) P
  rw [hp, card_univ, Fintype.card_fin] at h
  rw [Finset.sum_boole]
  congr 1
  omega

private lemma extend_lower {r n : ℕ} (hr : r < n) (M : Rect r n) :
    (((n-r:ℕ):ℝ) / 3)^n ≤ ((avoids (used M)).card:ℝ) := by
  let d := ((n-r:ℕ):ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast Nat.sub_pos_of_lt hr
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hr
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if (j,i) ∉ used M then 1 else 0
  have hA : A.permanent = ((avoids (used M)).card:ℝ) := by
    simp only [A, Matrix.permanent, Matrix.of_apply, prod_ite_zero, prod_const_one,
      mem_univ, forall_const, sum_boole, avoids]
  have hB : d⁻¹ • A ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply]
      split <;> positivity
    · intro i
      simp only [Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply, ← mul_sum]
      rw [sum_allowed (fun j => (j,i) ∈ used M) (used_col M i)]
      exact inv_mul_cancel₀ hd.ne'
    · intro j
      simp only [Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply, ← mul_sum]
      rw [sum_allowed (fun i => (j,i) ∈ used M) (used_row M j)]
      exact inv_mul_cancel₀ hd.ne'
  have hv := vdw n (d⁻¹ • A) hB
  rw [Matrix.permanent_smul, Fintype.card_fin, zpow_neg, zpow_natCast, hA, inv_pow] at hv
  have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ d^n by positivity)
  rw [← mul_assoc (d^n) (d^n)⁻¹, mul_inv_cancel₀ (by positivity), one_mul] at h
  calc
    _ = d^n * (((n:ℝ)^n)⁻¹ * ((n:ℝ)/3)^n) := by
      change (d/3)^n = _
      rw [div_pow, div_pow]
      field_simp
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (factorial_lb n) (by positivity)) (by positivity)) h

private lemma rows_lower {n : ℕ} (r : ℕ) (hr : r ≤ n) :
    ((n.descFactorial r:ℝ) / (3:ℝ)^r)^n ≤ (Erdos725.L r n:ℝ) := by
  induction r with
  | zero => simp [zero_rows]
  | succ r ih =>
    rw [recurrence, Nat.descFactorial, Nat.cast_mul, pow_succ (3 : ℝ)]
    have hr' : r < n := hr
    calc
      _ = (((n-r:ℕ):ℝ) / 3)^n * ((n.descFactorial r:ℝ) / 3^r)^n := by
        rw [← mul_pow]
        congr 1
        ring
      _ ≤ (((n-r:ℕ):ℝ) / 3)^n * (Erdos725.L r n:ℝ) :=
        mul_le_mul_of_nonneg_left (ih hr'.le) (by positivity)
      _ = ∑ _M : Rect r n, (((n-r:ℕ):ℝ) / 3)^n := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, Erdos725.L, Nat.card_eq_fintype_card]
      _ ≤ _ := sum_le_sum fun M _ => extend_lower hr' M

private lemma descending {k n : ℕ} (hk : k ≤ n) :
    ((n:ℝ)/3)^k ≤ (n.descFactorial k:ℝ) := by
  by_cases hk0 : k = 0
  · simp [hk0]
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  calc
    _ = ((n:ℝ)/k)^k * ((k:ℝ)/3)^k := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ ((n:ℝ)/k)^k * (k.factorial:ℝ) :=
      mul_le_mul_of_nonneg_left (factorial_lb k) (by positivity)
    _ ≤ _ := by
      have hpow : ((n:ℝ)/k)^k = ∏ _i ∈ range k, (n:ℝ)/k := by rw [prod_const, card_range]
      rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod, hpow, ← prod_mul_distrib]
      apply prod_le_prod
      · intro i hi
        positivity
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.cast_sub hi'.le, Nat.cast_sub (hi'.le.trans hk), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by exact_mod_cast hk)
        (Nat.cast_nonneg (α:=ℝ) i)]

theorem lower (k n : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    ((n : ℝ) / 9)^(k*n) ≤ (Erdos725.L k n : ℝ) := by
  rw [pow_mul]
  apply le_trans _ (rows_lower k hk)
  apply pow_le_pow_left₀ (by positivity)
  rw [le_div_iff₀ (by positivity), ← mul_pow, show (n:ℝ)/9 * 3 = (n:ℝ)/3 by ring]
  exact descending hk

end Rect725

/-
## Even scalar moments of independent signs

Pair the two choices of a sign, factor the difference of the odd powers
and bound each symmetric pair of monomials by the two pure powers.
-/

noncomputable section
namespace Rect725
open Finset

private lemma sym_monomial (x y : ℝ) (i j q : ℕ) (h : i+j = 2*q) :
    x^i * y^j + y^i * x^j ≤ x^(2*q) + y^(2*q) := by
  have he : Even (2*q) := ⟨q, two_mul q⟩
  have hn : 0 ≤ (|x|^i - |y|^i) * (|x|^j - |y|^j) := by
    rcases le_total |x| |y| with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg x) hxy _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg x) hxy _))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg y) hyx _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg y) hyx _))
  apply (add_le_add (le_abs_self (x^i * y^j)) (le_abs_self (y^i * x^j))).trans
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow,
    ← he.pow_abs x, ← he.pow_abs y, ← h, pow_add, pow_add]
  linarith

private lemma scalar_pair (q : ℕ) (x y s : ℝ) (hxy : x-y = 2*s) (hs : s^2=1) :
    s*x^(2*q+1) + (-s)*y^(2*q+1) ≤ (2*q+1:ℝ)*(x^(2*q)+y^(2*q)) := by
  let G (u v : ℝ) := ∑ i ∈ range (2*q+1), u^i * v^(2*q+1-1-i)
  have he : s*x^(2*q+1) + (-s)*y^(2*q+1) = G x y + G y x := by
    calc
      _ = s * (x^(2*q+1) - y^(2*q+1)) := by ring
      _ = s * (G x y * (2*s)) := by rw [← hxy]; exact congrArg (s * ·) (geom_sum₂_mul x y _).symm
      _ = G x y + G x y := by linear_combination 2 * G x y * hs
      _ = _ := congrArg (G x y + ·) (geom_sum₂_comm x y _)
  rw [he]
  unfold G
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _i ∈ range (2*q+1), (x^(2*q)+y^(2*q)) := by
      refine sum_le_sum fun i hi => sym_monomial x y _ _ q ?_
      have := mem_range.mp hi
      omega
    _ = _ := by simp [mul_add]

private def flipCoordinate {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x j => if i = j then !(x j) else x j) (by
    intro x
    funext j
    by_cases h : i = j <;> simp [h])

private lemma wt_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    wt (flipCoordinate i x i) = -wt (x i) := by
  change wt (if i = i then !(x i) else x i) = _
  cases x i <;> simp [wt]

private def scalarSum {n : ℕ} (x : Fin n → Bool) : ℝ := ∑ j, wt (x j)

private lemma sum_diff_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    scalarSum x - scalarSum (flipCoordinate i x) = 2*wt (x i) := by
  unfold scalarSum
  rw [← sum_sub_distrib, sum_eq_single i, wt_flip]
  · ring
  · intro j _ hji
    change wt (x j) - wt (if i = j then !(x j) else x j) = 0
    rw [if_neg hji.symm, sub_self]
  · simp

private lemma scalar_coord {n : ℕ} (q : ℕ) (i : Fin n) :
    (∑ x : Fin n → Bool, wt (x i) * scalarSum x ^ (2*q+1)) ≤
      (2*q+1:ℝ) * ∑ x : Fin n → Bool, scalarSum x ^ (2*q) := by
  let F (x : Fin n → Bool) := wt (x i) * scalarSum x ^ (2*q+1)
  let H (x : Fin n → Bool) := scalarSum x ^ (2*q)
  have hp (x : Fin n → Bool) :
      F x + F (flipCoordinate i x) ≤ (2*q+1:ℝ) * (H x + H (flipCoordinate i x)) := by
    unfold F H
    rw [wt_flip]
    exact scalar_pair q _ _ _ (sum_diff_flip i x) (by cases x i <;> norm_num [wt])
  have h := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, Equiv.sum_comp (flipCoordinate i) F,
    Equiv.sum_comp (flipCoordinate i) H] at h
  change (∑ x, F x) ≤ (2*q+1:ℝ) * ∑ x, H x
  linarith

theorem scalar_moment (n q : ℕ) :
    (∑ x : Fin n → Bool, (∑ j, wt (x j))^(2*q)) ≤
    (Fintype.card (Fin n → Bool) : ℝ) * ((2*q:ℝ)*n)^q := by
  change (∑ x : Fin n → Bool, scalarSum x^(2*q)) ≤ _
  induction q with
  | zero => simp
  | succ q ih =>
    let C : ℝ := Fintype.card (Fin n → Bool)
    have hpow : ((2*q:ℝ)*n)^q ≤ ((2*(q+1:ℕ):ℝ)*n)^q := by
      push_cast
      gcongr
      linarith
    have hc : 0 ≤ C := by unfold C; positivity
    calc
      _ = ∑ x : Fin n → Bool, ∑ i, wt (x i) * scalarSum x ^ (2*q+1) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, show 2 * (q+1) = (2*q+1)+1 by omega, pow_succ']
        rfl
      _ ≤ ∑ _i : Fin n, (2*q+1:ℝ) * ∑ x : Fin n → Bool, scalarSum x ^ (2*q) := by
        rw [sum_comm]
        exact sum_le_sum fun i _ => scalar_coord q i
      _ = (n:ℝ) * ((2*q+1:ℝ) * ∑ x : Fin n → Bool, scalarSum x ^ (2*q)) := by simp
      _ ≤ (n:ℝ) * ((2*q+1:ℝ) * (C * ((2*(q+1:ℕ):ℝ)*n)^q)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ih.trans (mul_le_mul_of_nonneg_left hpow hc)
      _ ≤ (n:ℝ) * ((2*(q+1:ℕ):ℝ) * (C * ((2*(q+1:ℕ):ℝ)*n)^q)) := by
        push_cast
        gcongr
        linarith
      _ = _ := by unfold C; rw [pow_succ]; ring

end Rect725
end

/- Compare moments by summing sign monomials before discarding the
restriction to injections. Each monomial is a multiplicative character
for bitwise xor, so its total is nonnegative. -/

noncomputable section
namespace Rect725
open Finset

private lemma xor_weight (a b : Bool) : wt (a ^^ b) = wt a * wt b := by
  cases a <;> cases b <;> simp [wt]

private def mono725 {k n m : ℕ} (u : Fin m → Fin k → Fin n) (x : Signs k n) : ℝ :=
  ∏ r : Fin m, ∏ i : Fin k, wt (x (i, u r i))

private lemma mono725_sum_nonneg {k n m : ℕ} (u : Fin m → Fin k → Fin n) :
    0 ≤ ∑ x : Signs k n, mono725 u x := by
  by_cases h : ∀ x, 0 ≤ mono725 u x
  · exact sum_nonneg fun x _ => h x
  push Not at h
  obtain ⟨y,hy⟩ := h
  let T : Signs k n → Signs k n := fun x t => y t ^^ x t
  have inv : Function.Involutive T := by
    intro x
    funext t
    exact (Bool.xor_assoc (y t) (y t) (x t)).symm.trans (by simp)
  let e : Signs k n ≃ Signs k n := ⟨T,T,inv,inv⟩
  have mul : ∀ x, mono725 u (e x) = mono725 u y * mono725 u x := by
    intro x
    change mono725 u (T x) = _
    simp only [mono725, T, xor_weight, prod_mul_distrib]
  have hz : (mono725 u y - 1) * (∑ x : Signs k n, mono725 u x) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp_rw [← mul]
    exact sub_eq_zero.mpr (Equiv.sum_comp e (mono725 u))
  exact le_of_eq ((mul_eq_zero.mp hz).resolve_left (by linarith)).symm

private lemma sum_pow_maps {α : Type} [Fintype α] (f : α → ℝ) (m : ℕ) :
    (∑ a, f a)^m = ∑ u : Fin m → α, ∏ r : Fin m, f (u r) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin m => α) (fun _ a => f a))

theorem compare_moment (k n m : ℕ) :
    (∑ x : Signs k n, (P x)^m) ≤
      ∑ x : Signs k n, (∏ i : Fin k, ∑ j : Fin n, wt (x (i,j)))^m := by
  classical
  let forget : (Fin m → Fin k ↪ Fin n) → Fin m → Fin k → Fin n :=
    fun u r i => u r i
  have hinj : Function.Injective forget := by
    intro u v huv
    funext r
    exact Function.Embedding.ext fun i => congrFun (congrFun huv r) i
  have lhs (x : Signs k n) : (P x)^m =
      ∑ u : Fin m → Fin k ↪ Fin n, mono725 (forget u) x :=
    sum_pow_maps (fun (a : Fin k ↪ Fin n) => ∏ i : Fin k, wt (x (i, a i))) m
  have rhs (x : Signs k n) : (∏ i : Fin k, ∑ j : Fin n, wt (x (i,j)))^m =
      ∑ u : Fin m → Fin k → Fin n, mono725 u x := by
    rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin n) (fun i j => wt (x (i,j)))]
    exact sum_pow_maps (fun (a : Fin k → Fin n) => ∏ i : Fin k, wt (x (i,a i))) m
  simp_rw [lhs,rhs]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x u => mono725 u x)]
  calc
    _ = ∑ u ∈ Finset.univ.image forget, ∑ x : Signs k n, mono725 u x :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => mono725_sum_nonneg u)

end Rect725
end

/-
The leading terms are exponentially sparse.
-/
noncomputable section
namespace Rect725
open Finset

private theorem product_moment (k n m : ℕ) :
    (∑ x : Signs k n, (∏ i : Fin k, ∑ j : Fin n, wt (x (i,j)))^m) =
      (∑ y : Fin n → Bool, (∑ j, wt (y j))^m)^k := by
  let f := fun (_ : Fin k) (y : Fin n → Bool) => (∑ j, wt (y j))^m
  calc
    _ = ∑ x : Fin k → Fin n → Bool, ∏ i : Fin k, f i (x i) := by
      refine Fintype.sum_equiv (Equiv.curry (Fin k) (Fin n) Bool) _ _ ?_
      intro x
      rw [← Finset.prod_pow]
      rfl
    _ = ∏ i : Fin k, ∑ y : Fin n → Bool, f i y := (Fintype.prod_sum f).symm
    _ = _ := by simp [f]

/-- At most a fraction 2^(-k⌊n/1024⌋) of all sign matrices enter the approximation. -/
theorem sparse
    (k n : ℕ) (hn : 0 < n) :
    (univ.filter fun x : Signs k n => ((n : ℝ) / 16)^k ≤ |P x|).card *
      2^(n / 1024 * k) ≤ Fintype.card (Signs k n) := by
  let S := univ.filter fun x : Signs k n => ((n : ℝ) / 16)^k ≤ |P x|
  let q := n / 1024
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : (q : ℝ) * 1024 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 1024
  have base : (2 * q : ℝ) * n * 2 ≤ ((n : ℝ) / 16)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hq hn'.le]
  have hstep : (((2 * q : ℝ) * n)^q)^k * 2^(q*k) ≤ (((n : ℝ) / 16)^k)^(2*q) := by
    rw [pow_mul 2 q k, ← mul_pow, ← mul_pow, pow_mul _ 2 q, ← pow_mul _ k 2, mul_comm k 2,
      pow_mul, ← pow_mul _ k q, mul_comm k q, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) base q) k
  have cap : (S.card : ℝ) * (((n : ℝ) / 16)^k)^(2*q) ≤
      (Fintype.card (Signs k n) : ℝ) * (((2 * q : ℝ) * n)^q)^k := by
    calc
      _ ≤ ∑ x ∈ S, (P x)^(2*q) := by
        rw [← nsmul_eq_mul]
        apply card_nsmul_le_sum
        intro x hx
        have h := pow_le_pow_left₀ (by positivity) (mem_filter.mp hx).2 (2*q)
        rwa [(even_two_mul q).pow_abs] at h
      _ ≤ ∑ x : Signs k n, (P x)^(2*q) :=
        sum_le_univ_sum_of_nonneg fun x => (even_two_mul q).pow_nonneg _
      _ ≤ _ := by
        refine (compare_moment k n (2*q)).trans ?_
        rw [product_moment]
        have h := pow_le_pow_left₀ (sum_nonneg fun _ _ => (even_two_mul q).pow_nonneg _)
          (scalar_moment n q) k
        rw [mul_pow] at h
        rw [Fintype.card_congr (Equiv.curry (Fin k) (Fin n) Bool), Fintype.card_fun,
          Fintype.card_fin, Nat.cast_pow]
        exact h
  have last : (S.card : ℝ) * 2^(q*k) ≤ Fintype.card (Signs k n) := by
    apply (mul_le_mul_iff_left₀ (show 0 < (((n : ℝ) / 16)^k)^(2*q) by positivity)).mp
    calc
      _ = S.card * (((n : ℝ) / 16)^k)^(2*q) * 2^(q*k) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ (2:ℝ)^(q*k))).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hstep (by positivity))
  exact_mod_cast last

end Rect725
end

/-
## A uniform truncation estimate for the signed average

A discarded term has absolute value at most (n/16)^(kn).  Dividing the
sum by the number of signs leaves the same error bound.  For k positive
this costs at most (9/16)^n of the count by the lower bound.  For k zero
the unique empty embedding contributes one, so no term is discarded.
-/

namespace Rect725
open Finset Filter Asymptotics Topology

private lemma sign_abs_one {k n : ℕ} (x : Signs k n) : |allSign x| = 1 := by
  rw [allSign, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro t _
  cases h : x t <;> simp [wt]

private lemma tail_term {k n : ℕ} (x : Signs k n) :
    |(if ((n : ℝ) / 16)^k ≤ |P x| then allSign x * (P x)^n else 0)
      - allSign x * (P x)^n| ≤
      (9/16 : ℝ)^n * ((n : ℝ) / 9)^(k*n) := by
  split
  · rw [sub_self, abs_zero]
    positivity
  · rename_i h
    have hk : 0 < k := by
      by_contra! hle
      have hk0 : k = 0 := by omega
      subst k
      have hP : P x = 1 := by simp [P]
      simp [hP] at h
    rw [zero_sub, abs_neg, abs_mul, sign_abs_one, one_mul, abs_pow]
    calc
      _ ≤ (((n : ℝ) / 16)^k)^n := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) n
      _ = (9/16 : ℝ)^(k*n) * ((n : ℝ) / 9)^(k*n) := by
        rw [← pow_mul, ← mul_pow]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left n hk))
        (by positivity)

private theorem tail_error (k n : ℕ)
    (hcount : (Erdos725.L k n : ℝ) = (Fintype.card (Signs k n) : ℝ)⁻¹ *
      ∑ x : Signs k n, allSign x * (P x)^n)
    (hlower : ((n : ℝ) / 9)^(k*n) ≤ (Erdos725.L k n : ℝ)) :
    |approx k n - (Erdos725.L k n : ℝ)| ≤ (9 / 16 : ℝ)^n * (Erdos725.L k n : ℝ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ (9/16 : ℝ)^n))
  have hcard : (0 : ℝ) < Fintype.card (Signs k n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Signs k n))
  rw [approx, sum_filter, hcount, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hcard.le)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (Fintype.card (Signs k n) : ℝ)⁻¹ *
        ∑ _x : Signs k n, (9 / 16 : ℝ)^n * ((n : ℝ) / 9)^(k*n) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => tail_term x)
        (inv_nonneg.mpr hcard.le)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ hcard.ne']

/-- The leading term has exponentially small relative error uniformly in the height. -/
theorem uniform_error (k n : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    |approx k n - (Erdos725.L k n : ℝ)| ≤ (9 / 16 : ℝ)^n * (Erdos725.L k n : ℝ) :=
  tail_error k n (exact_count k n) (lower k n hn hk)

theorem finish
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (fun n ↦ (Erdos725.L (k n) n : ℝ)) ~[atTop] fun n ↦ approx (k n) n := by
  apply Asymptotics.IsEquivalent.symm
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ ↦ (9/16 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n he hn
  simp only [Pi.sub_apply, Real.norm_eq_abs, Nat.abs_cast]
  exact (uniform_error (k n) n hn (hk n)).trans
    (mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg _))

end Rect725

noncomputable def OMA.answer : ℕ → ℕ → ℝ := Rect725.approx

theorem OMA.solution : Erdos725.erdos_725.answer = OMA.answer → type_of% @Erdos725.erdos_725 := by
  intro h
  rw [h]
  exact Rect725.finish
