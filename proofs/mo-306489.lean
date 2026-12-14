import OMAStatements.S_mo_306489
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

-- Crux. For every positive natural r, every real T ≥ 2, and every monic
-- Q in Z[X], let q be its image in C[X] and assume q.natDegree = r.
-- Suppose that every complex root z of q satisfies |z| ≤ T^(3*r+1).
-- For every v : Fin r → Z with |v(i)| ≤ T^((4*r+1)*r) for all i : Fin r,
-- and every nonzero root y of q, put m = rootMultiplicity y q,
-- g = q / (X-y)^m, and R_k = (X-y)^k * g for k : Fin m.
-- Define A(k,l) = sum_{i : Fin r} coeff(R_k,i) * i^l * y^i
-- for all k, l : Fin m, and b(k) = sum_{i : Fin r} coeff(R_k,i) * v(i)
-- for all k : Fin m. For every w : Fin m → C with A*w = b and every
-- j : Fin m with w(j) ≠ 0, one has 1 ≤ |w(j)| * T^((r+1)*(r+2)^4).
-- Each row polynomial is a monic divisor of q. Cramer's rule recovers w(j)
-- as a ratio in Q(y), and the numerator has a nonzero integer field norm.

open Polynomial
open scoped BigOperators Matrix

noncomputable section

private def euler {K : Type*} [CommRing K] : K[X] →ₗ[K] K[X] :=
  (LinearMap.mulLeft K X).comp derivative

private def moment {K : Type*} [CommRing K] (y : K) (j : ℕ) : K[X] →ₗ[K] K :=
  (leval y).comp ((euler : K[X] →ₗ[K] K[X]) ^ j)

private lemma euler_X_pow {K : Type*} [CommRing K] (n : ℕ) :
    euler (X ^ n : K[X]) = (n : K) • X ^ n := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    simp only [euler, LinearMap.comp_apply, LinearMap.mulLeft_apply, derivative_X_pow,
      Nat.add_sub_cancel]
    rw [mul_comm (X : K[X]), mul_assoc, ← pow_succ]
    simp [Algebra.smul_def, mul_comm]

private lemma moment_X_pow {K : Type*} [CommRing K] (y : K) (j n : ℕ) :
    moment y j (X ^ n) = (n : K)^j * y^n := by
  induction j with
  | zero => simp [moment]
  | succ j ih =>
    rw [show moment y (j + 1) = (moment y j).comp euler by
      simp [moment, pow_succ, LinearMap.comp_assoc, Module.End.mul_eq_comp]]
    rw [LinearMap.comp_apply, euler_X_pow, map_smul, ih, pow_succ]
    simp only [smul_eq_mul]
    ring

private lemma euler_mul {K : Type*} [CommRing K] (p q : K[X]) :
    euler (p * q) = euler p * q + p * euler q := by
  simp only [euler, LinearMap.comp_apply, LinearMap.mulLeft_apply, derivative_mul]
  ring

private lemma euler_factor {K : Type*} [CommRing K] (y : K) (k : ℕ) (g : K[X]) :
    euler ((X - C y) ^ (k + 1) * g) =
      (X - C y)^k * (X * C (k + 1 : K) * g + (X - C y) * euler g) := by
  rw [euler_mul]
  have h : euler ((X - C y) ^ (k + 1)) =
      X * (X - C y)^k * C (k + 1 : K) := by
    simp only [euler, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      derivative_pow, map_sub, derivative_X, derivative_C, sub_zero, mul_one,
      Nat.add_sub_cancel, Nat.cast_succ, map_add, map_one]
    ring
  rw [h, pow_succ]
  ring

private lemma moment_succ {K : Type*} [CommRing K] (y : K) (j : ℕ) (p : K[X]) :
    moment y (j + 1) p = moment y j (euler p) := by
  simp [moment, pow_succ, LinearMap.comp_assoc, Module.End.mul_eq_comp]

private lemma moment_vanish {K : Type*} [CommRing K] (y : K) (j k : ℕ)
    (hj : j < k) (g : K[X]) : moment y j ((X - C y)^k * g) = 0 := by
  induction j generalizing k g with
  | zero =>
    simpa [moment, Nat.ne_of_gt hj]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [moment_succ, euler_factor]
      exact ih k (by omega) _

private lemma moment_diag {K : Type*} [CommRing K] (y : K) (k : ℕ) (g : K[X]) :
    moment y k ((X - C y)^k * g) = (k.factorial : K) * y^k * g.eval y := by
  induction k generalizing g with
  | zero => simp [moment]
  | succ k ih =>
    rw [moment_succ, euler_factor, ih, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, pow_succ]
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_sub, sub_self, zero_mul, add_zero]
    ring

private def pairCoeff {K : Type*} [CommRing K] {r : ℕ}
    (p : K[X]) (v : Fin r → K) : K := ∑ i : Fin r, p.coeff i * v i

private lemma moment_pairCoeff {K : Type*} [CommRing K] {r : ℕ} (y : K) (j : ℕ)
    (p : K[X]) (hp : ∀ n, r ≤ n → p.coeff n = 0) :
    moment y j p = pairCoeff p (fun i : Fin r ↦ (i.val : K)^j * y^i.val) := by
  have h : p = ∑ i : Fin r, C (p.coeff i) * X^i.val := by
    ext n
    simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hn : n < r
    · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin r)]
      · simp
      · intro i _ hi
        have hne : n ≠ i.val := fun he ↦ hi (Fin.ext he.symm)
        simp [hne, Ne.symm hne]
      · simp
    · rw [hp n (by omega), Finset.sum_eq_zero]
      intro i _
      have hne : n ≠ i.val := by have := i.isLt; omega
      simp [hne, Ne.symm hne]
  conv_lhs => rw [h]
  simp only [pairCoeff, map_sum, ← smul_eq_C_mul, map_smul, moment_X_pow, smul_eq_mul]

private def modeMatrix {K : Type*} [CommRing K] (r m : ℕ) (y : K) (g : K[X]) :
    Matrix (Fin m) (Fin m) K :=
  fun k j ↦ pairCoeff ((X - C y)^k.val * g)
    (fun i : Fin r ↦ (i.val : K)^j.val * y^i.val)

private lemma modeMatrix_det_ne {r m : ℕ} (y : ℂ) (g : ℂ[X])
    (hy : y ≠ 0) (hg : g.eval y ≠ 0)
    (hd : ∀ k : Fin m, ((X - C y)^k.val * g).natDegree < r) :
    (modeMatrix r m y g).det ≠ 0 := by
  have he (k j : Fin m) :
      modeMatrix r m y g k j = moment y j.val ((X - C y)^k.val * g) :=
    (moment_pairCoeff _ _ _ (fun n hn ↦ coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (hd k) hn))).symm
  rw [Matrix.det_of_upperTriangular (fun k j h ↦
    (he k j).trans (moment_vanish y j.val k.val h g))]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
    rw [he, moment_diag]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k.val)
      (pow_ne_zero _ hy)) hg

private def modeQuot {K : Type*} [CommRing K] (q : K[X]) (y : K) (m : ℕ) : K[X] :=
  q /ₘ (X - C y)^m

private lemma mode_factor {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0) (y : K) :
    q = (X - C y) ^ q.rootMultiplicity y * modeQuot q y (q.rootMultiplicity y) ∧
      (modeQuot q y (q.rootMultiplicity y)).eval y ≠ 0 := by
  obtain ⟨g, hg, hgn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq y
  have hm : modeQuot q y (q.rootMultiplicity y) = g := by
    unfold modeQuot
    nth_rw 1 [hg]
    exact mul_divByMonic_cancel_left _ ((monic_X_sub_C y).pow _)
  rw [hm]
  exact ⟨hg, fun hz ↦ hgn (dvd_iff_isRoot.mpr hz)⟩

private lemma mode_row_degree {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0)
    (y : K) (k : Fin (q.rootMultiplicity y)) :
    (((X - C y)^k.val) * modeQuot q y (q.rootMultiplicity y)).natDegree < q.natDegree := by
  obtain ⟨hf, hg⟩ := mode_factor hq y
  have hn : modeQuot q y (q.rootMultiplicity y) ≠ 0 := by
    intro h
    exact hg (by simp [h])
  have hd (i : ℕ) :
      (((X - C y)^i) * modeQuot q y (q.rootMultiplicity y)).natDegree =
        i + (modeQuot q y (q.rootMultiplicity y)).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero y)) hn,
      natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [congrArg natDegree hf, hd, hd]
  exact Nat.add_lt_add_right k.isLt _

private lemma mode_other {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0)
    {z y : K} (hne : z ≠ y) :
    (X - C z)^q.rootMultiplicity z ∣ modeQuot q y (q.rootMultiplicity y) := by
  obtain ⟨hf, hg⟩ := mode_factor hq y
  have hn : modeQuot q y (q.rootMultiplicity y) ≠ 0 := by
    intro h
    exact hg (by simp [h])
  have hnd : ¬ ((X - C y)^(q.rootMultiplicity y) : K[X]).IsRoot z := by
    simp [Polynomial.IsRoot.def, sub_ne_zero.mpr hne, pow_ne_zero]
  have hmul := rootMultiplicity_mul (x := z)
    (mul_ne_zero (pow_ne_zero (q.rootMultiplicity y) (X_sub_C_ne_zero y)) hn)
  have he : q.rootMultiplicity z = (modeQuot q y (q.rootMultiplicity y)).rootMultiplicity z := by
    conv_lhs => rw [hf]
    rw [hmul, rootMultiplicity_eq_zero hnd, zero_add]
  rw [he]
  exact pow_rootMultiplicity_dvd _ _

private abbrev ModeIdx (q : ℂ[X]) :=
  Σ y : {z // z ∈ q.roots.toFinset}, Fin (q.rootMultiplicity y.val)

private def modeSum (q : ℂ[X]) (c : ModeIdx q → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  ∑ a : ModeIdx q, c a • moment a.1.val a.2.val

private lemma modeSum_apply (q : ℂ[X]) (c : ModeIdx q → ℂ) (p : ℂ[X]) :
    modeSum q c p = ∑ a : ModeIdx q, c a * moment a.1.val a.2.val p := by
  simp [modeSum, LinearMap.sum_apply, smul_eq_mul]

private lemma modeSum_pair {q : ℂ[X]} (c : ModeIdx q → ℂ) {r : ℕ} {p : ℂ[X]}
    (hp : p.natDegree < r) :
    modeSum q c p = pairCoeff p (fun i : Fin r ↦ modeSum q c (X^i.val)) := by
  simp only [modeSum_apply, moment_X_pow, pairCoeff, Finset.mul_sum]
  simp_rw [moment_pairCoeff _ _ p
    (fun n hn ↦ coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp hn)),
    pairCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext a
  ring

private lemma modeSum_row {q : ℂ[X]} (hq : q ≠ 0)
    (c : ModeIdx q → ℂ) (y : {z // z ∈ q.roots.toFinset})
    (k : Fin (q.rootMultiplicity y.val)) :
    modeSum q c ((X - C y.val)^k.val * modeQuot q y.val (q.rootMultiplicity y.val)) =
      ((modeMatrix q.natDegree (q.rootMultiplicity y.val) y.val
        (modeQuot q y.val (q.rootMultiplicity y.val))) *ᵥ (fun j ↦ c ⟨y, j⟩)) k := by
  rw [modeSum_apply, Fintype.sum_sigma, Finset.sum_eq_single y]
  · simp only [Matrix.mulVec, dotProduct, modeMatrix]
    apply Finset.sum_congr rfl
    intro j _
    rw [moment_pairCoeff _ _ _
      (fun n hn ↦ coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (mode_row_degree hq _ k) hn))]
    exact mul_comm _ _
  · intro z _ hzy
    have hzy' : z.val ≠ y.val := fun h ↦ hzy (Subtype.ext h)
    obtain ⟨g, hg⟩ := mode_other hq hzy'
    apply Finset.sum_eq_zero
    intro j _
    rw [hg, mul_left_comm, moment_vanish _ _ _ j.isLt, mul_zero]
  · simp

private lemma modeSum_row_at {q : ℂ[X]} (hq : q ≠ 0) {r : ℕ} (hr : q.natDegree = r)
    (c : ModeIdx q → ℂ) (y : {z // z ∈ q.roots.toFinset})
    (k : Fin (q.rootMultiplicity y.val)) :
    modeSum q c ((X - C y.val)^k.val * modeQuot q y.val (q.rootMultiplicity y.val)) =
      ((modeMatrix r (q.rootMultiplicity y.val) y.val
        (modeQuot q y.val (q.rootMultiplicity y.val))) *ᵥ (fun j ↦ c ⟨y, j⟩)) k := by
  subst r
  exact modeSum_row hq c y k

private lemma modeSum_mul {q : ℂ[X]} (c : ModeIdx q → ℂ) (p : ℂ[X]) :
    modeSum q c (p * q) = 0 := by
  rw [modeSum_apply]
  apply Finset.sum_eq_zero
  intro a _
  obtain ⟨g, hg⟩ := pow_rootMultiplicity_dvd q a.1.val
  have he := congrArg (fun t ↦ p * t) hg
  rw [he, mul_left_comm, moment_vanish _ _ _ a.2.isLt, mul_zero]

private lemma cramer_mulVec {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (w : Fin m → K) :
    A.cramer (A *ᵥ w) = A.det • w := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma modes_exist (q : ℂ[X]) (hq : q ≠ 0) (h0 : q.coeff 0 ≠ 0)
    (v : Fin q.natDegree → ℂ) :
    ∃ c : ModeIdx q → ℂ, ∀ i : Fin q.natDegree, modeSum q c (X^i.val) = v i := by
  classical
  let L : (ModeIdx q → ℂ) →ₗ[ℂ] (Fin q.natDegree → ℂ) :=
    { toFun := fun c i ↦ modeSum q c (X^i.val)
      map_add' := by
        intro c d
        ext i
        simp [modeSum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        ext i
        simp [modeSum_apply, mul_assoc, Finset.mul_sum] }
  have hn : Fintype.card (ModeIdx q) = q.natDegree := by
    rw [Fintype.card_sigma, (IsAlgClosed.splits q).natDegree_eq_card_roots]
    simp only [Fintype.card_fin, ← count_roots]
    exact (Finset.sum_subtype q.roots.toFinset (fun _ ↦ Iff.rfl) (fun z ↦ Multiset.count z q.roots)).symm.trans
      (Multiset.sum_count_eq_card (fun z hz ↦ Multiset.mem_toFinset.mpr hz))
  have he : Module.finrank ℂ (ModeIdx q → ℂ) = Module.finrank ℂ (Fin q.natDegree → ℂ) := by
    simp [Module.finrank_pi, hn]
  suffices hi : Function.Injective L by
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi v
    exact ⟨c, congrFun hc⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  have hc' (i : Fin q.natDegree) : modeSum q c (X^i.val) = 0 :=
    congrFun (LinearMap.mem_ker.mp hc) i
  funext a
  rcases a with ⟨y, j⟩
  have hy0 : y.val ≠ 0 := by
    intro h
    have hy := ((mem_roots hq).mp (Multiset.mem_toFinset.mp y.property))
    exact h0 (by simpa only [Polynomial.IsRoot.def, h, coeff_zero_eq_eval_zero] using hy)
  let A := modeMatrix q.natDegree (q.rootMultiplicity y.val) y.val
    (modeQuot q y.val (q.rootMultiplicity y.val))
  have hA : A.det ≠ 0 :=
    modeMatrix_det_ne _ _ hy0 (mode_factor hq _).2 (mode_row_degree hq _)
  have hvec : A *ᵥ (fun k ↦ c ⟨y, k⟩) = 0 := by
    funext k
    rw [← modeSum_row hq c y k, modeSum_pair c (mode_row_degree hq _ k)]
    simp [pairCoeff, hc']
  have hcr := congrFun (congrArg (A.cramer : _ → _) hvec) j
  rw [cramer_mulVec, map_zero] at hcr
  change A.det * c ⟨y, j⟩ = 0 at hcr
  exact (mul_eq_zero.mp hcr).resolve_left hA

private lemma nat_le_base_pow (T : ℝ) (hT : 2 ≤ T) (r : ℕ) :
    (r : ℝ) ≤ T^r := by
  have h : r ≤ 2^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ)^r := pow_pos (by decide) _
      omega
  exact (by exact_mod_cast h : (r : ℝ) ≤ (2 : ℝ)^r).trans
    (pow_le_pow_left₀ (by norm_num) hT _)

private lemma coeff_product_bound (R : ℝ) (hR : 0 ≤ R) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ R) (i : ℕ) :
    ‖((s.map (fun z ↦ X - C z)).prod : ℂ[X]).coeff i‖ ≤ (1+R)^s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty => cases i <;> simp [coeff_one]
  | @cons z s ih =>
    have hz := hs z (by simp)
    have htail : ∀ w ∈ s, ‖w‖ ≤ R := fun w hw ↦ hs w (by simp [hw])
    let p := (s.map (fun z ↦ X - C z)).prod
    have hp (k : ℕ) : ‖p.coeff k‖ ≤ (1+R)^s.card := ih htail k
    have hz' : ‖z‖ * ‖p.coeff i‖ ≤ R * (1+R)^s.card :=
      mul_le_mul hz (hp i) (norm_nonneg _) hR
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul,
      coeff_sub, coeff_C_mul, pow_succ]
    refine (norm_sub_le _ _).trans ?_
    have hx : ‖(X*p).coeff i‖ ≤ (1+R)^s.card := by
      cases i with
      | zero => simp [mul_comm (X : ℂ[X]), coeff_mul_X_zero, add_nonneg zero_le_one hR]
      | succ i => simpa only [coeff_X_mul] using hp i
    rw [norm_mul]
    change ‖(X*p).coeff i‖ + ‖z‖ * ‖p.coeff i‖ ≤ _
    nlinarith

private lemma coeff_monic_bound {p q : ℂ[X]} (hp : p.Monic) (hq : q ≠ 0)
    (hpq : p ∣ q) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ z ∈ q.roots, ‖z‖ ≤ R) (i : ℕ) :
    ‖p.coeff i‖ ≤ (1+R)^p.natDegree := by
  have hs := IsAlgClosed.splits p
  have he : p = (p.roots.map (fun z ↦ X - C z)).prod := by
    conv_lhs => rw [hs.eq_prod_roots]
    simp [hp.leadingCoeff]
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [he]
  apply coeff_product_bound R hR
  intro z hz
  exact hb z ((mem_roots hq).mpr (Polynomial.IsRoot.dvd ((mem_roots hp.ne_zero).mp hz) hpq))

private lemma pairCoeff_bound {r : ℕ} (p : ℂ[X]) (v : Fin r → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hp : ∀ i, ‖p.coeff i‖ ≤ A) (hv : ∀ i, ‖v i‖ ≤ B) :
    ‖pairCoeff p v‖ ≤ (r:ℝ)*A*B := by
  unfold pairCoeff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin r, A * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hp i) (hv i) (norm_nonneg _) hA
    _ = _ := by simp [mul_assoc]

private lemma det_bound {r m : ℕ} (hm : m ≤ r) {T : ℝ} (hT : 2 ≤ T)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ T^((r+2)^3)) :
    ‖A.det‖ ≤ T^((r+2)^4) := by
  let abv : AbsoluteValue ℂ ℝ :=
    { toFun := norm
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ ↦ norm_eq_zero
      add_le' := norm_add_le }
  have hh := Matrix.det_le (A := A) (abv := abv) hA
  change ‖A.det‖ ≤ (Fintype.card (Fin m)).factorial • (T^((r+2)^3))^Fintype.card (Fin m) at hh
  rw [Fintype.card_fin, nsmul_eq_mul] at hh
  refine hh.trans ?_
  have hr : (r : ℝ) ≤ T ^ r := nat_le_base_pow T hT r
  have h1 : 1 ≤ T := by linarith
  have h0 : 0 ≤ T := by linarith
  have hfac : (m.factorial : ℝ) ≤ T^(r*r) := by
    calc
      _ ≤ (m : ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
      _ ≤ (T^r)^m := pow_le_pow_left₀ (by positivity)
        ((by exact_mod_cast hm : (m:ℝ) ≤ r).trans hr) _
      _ ≤ (T^r)^r := pow_le_pow_right₀ (one_le_pow₀ h1) hm
      _ = _ := (pow_mul _ _ _).symm
  calc
    _ ≤ T^(r*r) * (T^((r+2)^3))^m :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = T^(r*r+(r+2)^3*m) := by rw [pow_add, ← pow_mul T ((r+2)^3) m]
    _ ≤ _ := by
      apply pow_le_pow_right₀ h1
      have hh' := Nat.mul_le_mul_left ((r+2)^3) hm
      nlinarith

private lemma row_entry_bound {r : ℕ} (hr : 0 < r) {T : ℝ} (hT : 2 ≤ T)
    {q p : ℂ[X]} (hq : q ≠ 0) (hp : p.Monic) (hpq : p ∣ q) (hpr : p.natDegree ≤ r)
    (hb : ∀ z ∈ q.roots, ‖z‖ ≤ T^(3*r+1))
    (v : Fin r → ℂ) (hv : ∀ i, ‖v i‖ ≤ T^((4*r+1)*r)) :
    ‖pairCoeff p v‖ ≤ T^((r+2)^3) := by
  have h1 : 1 ≤ T := by linarith
  have h0 : 0 ≤ T := by linarith
  have hR : 1 ≤ T^(3*r+1) := one_le_pow₀ h1
  have hcoeff (i : ℕ) : ‖p.coeff i‖ ≤ T^((3*r+2)*r) := calc
    _ ≤ (1+T^(3*r+1))^p.natDegree := coeff_monic_bound hp hq hpq (by positivity) hb i
    _ ≤ (T^(3*r+2))^p.natDegree := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ T^(3*r+1)*2 := by linarith
        _ ≤ T^(3*r+1)*T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T^((3*r+1)+1) := (pow_succ _ _).symm
        _ = _ := by congr 1 <;> omega
    _ ≤ (T^(3*r+2))^r := pow_le_pow_right₀ (one_le_pow₀ h1) hpr
    _ = _ := (pow_mul _ _ _).symm
  calc
    _ ≤ (r:ℝ)*T^((3*r+2)*r)*T^((4*r+1)*r) :=
      pairCoeff_bound p v (by positivity) hcoeff hv
    _ ≤ T^r*T^((3*r+2)*r)*T^((4*r+1)*r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (nat_le_base_pow T hT r) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ h1
      have hh : r*r ≤ r*r*r := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (r*r) hr
      nlinarith

private lemma power_entry_bound {r : ℕ} {T : ℝ} (hT : 2 ≤ T)
    {y : ℂ} (hy : ‖y‖ ≤ T^(3*r+1)) (i : Fin r) {j : ℕ} (hj : j ≤ r) :
    ‖(i.val : ℂ)^j * y^i.val‖ ≤ T^((4*r+1)*r) := by
  have h1 : 1 ≤ T := by linarith
  have h0 : 0 ≤ T := by linarith
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (T^r)^j * (T^(3*r+1))^i.val := by
      gcongr
      exact (by exact_mod_cast i.isLt.le : (i.val : ℝ) ≤ r).trans (nat_le_base_pow T hT r)
    _ ≤ (T^r)^r * (T^(3*r+1))^r :=
      mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ h1) hj)
        (pow_le_pow_right₀ (one_le_pow₀ h1) i.isLt.le) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1 <;> ring

private lemma block_bounds {q : ℂ[X]} (hq : q.Monic) {r m : ℕ} (hr : 0 < r)
    (hdr : q.natDegree = r) {T : ℝ} (hT : 2 ≤ T)
    (hb : ∀ z ∈ q.roots, ‖z‖ ≤ T^(3*r+1)) {y : ℂ} {g : ℂ[X]}
    (hy : ‖y‖ ≤ T^(3*r+1)) (hf : q = (X - C y)^m * g)
    (v : Fin r → ℂ) (hv : ∀ i, ‖v i‖ ≤ T^((4*r+1)*r)) :
    m ≤ r ∧ (∀ i j, ‖modeMatrix r m y g i j‖ ≤ T^((r+2)^3)) ∧
      ∀ i : Fin m, ‖pairCoeff ((X - C y)^i.val * g) v‖ ≤ T^((r+2)^3) := by
  have hmon : g.Monic := ((monic_X_sub_C y).pow m).of_mul_monic_left (hf ▸ hq)
  have hdeg : r = m + g.natDegree := by
    calc
      r = q.natDegree := hdr.symm
      _ = _ := by rw [hf, ((monic_X_sub_C y).pow m).natDegree_mul hmon,
        (monic_X_sub_C y).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hm : m ≤ r := by omega
  have hrow (i : Fin m) (w : Fin r → ℂ) (hw : ∀ k, ‖w k‖ ≤ T^((4*r+1)*r)) :
      ‖pairCoeff ((X - C y)^i.val * g) w‖ ≤ T^((r+2)^3) := by
    let p := (X - C y)^i.val * g
    have hp : p.Monic := ((monic_X_sub_C y).pow _).mul hmon
    have hd : p ∣ q := by
      refine ⟨(X - C y)^(m-i.val), ?_⟩
      rw [hf]
      dsimp [p]
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le i.isLt.le]
    exact row_entry_bound hr hT hq.ne_zero hp hd
      ((natDegree_le_of_dvd hd hq.ne_zero).trans_eq hdr) hb w hw
  exact ⟨hm, fun i j ↦ hrow i _ (fun k ↦ power_entry_bound hT hy k (j.isLt.le.trans hm)),
    fun i ↦ hrow i v hv⟩

private lemma real_prod_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) (B : ℝ)
    (h₀ : ∀ i ∈ s, 0 ≤ f i) (hB : ∀ i ∈ s, f i ≤ B) :
    ∏ i ∈ s, f i ≤ B^s.card := by
  calc
    _ ≤ ∏ i ∈ s, B := Finset.prod_le_prod h₀ hB
    _ = _ := by simp

private lemma integral_eval_lower {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (σ₀ : K →ₐ[ℚ] ℂ) {x : K} (hx : IsIntegral ℤ x)
    (hx0 : x ≠ 0) {r : ℕ} (hd : Module.finrank ℚ K ≤ r) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B) :
    1 ≤ ‖σ₀ x‖ * B^r := by
  classical
  have hInt := Algebra.isIntegral_norm ℚ hx
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hInt
  have ha0 : a ≠ 0 := by
    intro ha0
    apply (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hx0
    rw [← ha, ha0, map_zero]
  have hnorm : (1:ℝ) ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |a| from Int.one_le_abs (by assumption))
  have hn := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← ha] at hn
  have hn' : (a : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ x := by
    simpa using hn
  rw [hn', norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₀)] at hnorm
  refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hcard : (Finset.univ.erase σ₀).card ≤ r :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans (by
      rw [Finset.card_univ, AlgHom.card ℚ K ℂ]
      exact hd)
  exact (real_prod_bound _ _ _ (fun _ _ ↦ norm_nonneg _) (fun σ _ ↦ h σ)).trans
    (pow_le_pow_right₀ hB hcard)

private lemma map_pairCoeff {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) {r : ℕ} (p : K[X]) (v : Fin r → K) :
    f (pairCoeff p v) = pairCoeff (p.map f) (fun i ↦ f (v i)) := by
  simp [pairCoeff]

private lemma map_modeMatrix {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (r m : ℕ) (y : K) (g : K[X]) :
    f.mapMatrix (modeMatrix r m y g) = modeMatrix r m (f y) (g.map f) := by
  ext i j
  change f (modeMatrix r m y g i j) = _
  simp [modeMatrix, map_pairCoeff]

private lemma map_modeQuot {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (q : K[X]) (y : K) (m : ℕ) :
    (modeQuot q y m).map f = modeQuot (q.map f) (f y) m := by
  simp [modeQuot, map_divByMonic f ((monic_X_sub_C y).pow m)]

private lemma int_map_comp {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) :
    f.comp (Int.castRingHom K) = Int.castRingHom L := by
  ext a
  simp

private lemma mode_coefficient_bound (Q : ℤ[X]) (hQ : Q.Monic)
    {q : ℂ[X]} (hq : Q.map (Int.castRingHom ℂ) = q) {r : ℕ} (hr : 0 < r)
    (hdr : q.natDegree = r) {T : ℝ} (hT : 2 ≤ T)
    (hb : ∀ z ∈ q.roots, ‖z‖ ≤ T^(3*r+1))
    (v : Fin r → ℤ) (hv : ∀ i, ‖(v i : ℂ)‖ ≤ T^((4*r+1)*r))
    {y : ℂ} (hy : y ∈ q.roots) (hy₀ : y ≠ 0)
    {w : Fin (q.rootMultiplicity y) → ℂ}
    (hw : modeMatrix r (q.rootMultiplicity y) y (modeQuot q y (q.rootMultiplicity y)) *ᵥ w =
      fun i ↦ pairCoeff ((X - C y)^i.val * modeQuot q y (q.rootMultiplicity y))
        (fun k ↦ (v k : ℂ)))
    (j : Fin (q.rootMultiplicity y)) (hj : w j ≠ 0) :
    1 ≤ ‖w j‖ * T^((r+1)*(r+2)^4) := by
  classical
  have hqm : q.Monic := hq ▸ hQ.map _
  have hyroot : q.IsRoot y := (mem_roots hqm.ne_zero).mp hy
  let K := ↥(IntermediateField.adjoin ℚ {y})
  let ξ : K := IntermediateField.AdjoinSimple.gen ℚ y
  let σ₀ : K →ₐ[ℚ] ℂ := (IntermediateField.adjoin ℚ {y}).val
  have hyξ : σ₀ ξ = y := rfl
  have hξ : IsIntegral ℤ ξ := by
    refine ⟨Q, hQ, ?_⟩
    apply σ₀.injective
    change σ₀.toRingHom (eval₂ (Int.castRingHom K) ξ Q) = σ₀.toRingHom 0
    rw [map_zero, Polynomial.hom_eval₂, int_map_comp, ← eval_map, hq]
    exact hyroot
  have hyint : IsIntegral ℚ y := by
    have hyint' : IsIntegral ℤ y := ⟨Q, hQ, by simpa [aeval_def, ← eval_map, hq] using hyroot⟩
    exact hyint'.tower_top
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hyint
  have hd : Module.finrank ℚ K ≤ r := by
    rw [IntermediateField.adjoin.finrank hyint]
    have hQR : aeval y (Q.map (Int.castRingHom ℚ)) = 0 := by
      change eval₂ (Rat.castHom ℂ) y (Q.map (Int.castRingHom ℚ)) = 0
      rw [eval₂_map, int_map_comp, ← eval_map, hq]
      exact hyroot
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ y hQR) (hQ.map _).ne_zero).trans_eq
      ((hQ.natDegree_map _).trans ((hQ.natDegree_map (Int.castRingHom ℂ)).symm.trans
        ((congrArg natDegree hq).trans hdr)))
  let J := ↥(integralClosure ℤ K)
  let t : J := ⟨ξ, hξ⟩
  let ι : J →+* K := (integralClosure ℤ K).val.toRingHom
  let f (σ : K →ₐ[ℚ] ℂ) : J →+* ℂ := σ.toRingHom.comp ι
  have hft : f σ₀ t = y := rfl
  let m := q.rootMultiplicity y
  let QJ := Q.map (Int.castRingHom J)
  let g := modeQuot QJ t m
  let A := modeMatrix r m t g
  let b (i : Fin m) : J := pairCoeff ((X - C t)^i.val * g) (fun k ↦ (v k : J))
  let N := (A.updateCol j b).det
  have hfQ (σ : K →ₐ[ℚ] ℂ) : QJ.map (f σ) = q := by
    rw [show QJ = Q.map (Int.castRingHom J) by rfl, map_map, int_map_comp, hq]
  have hfg : g.map (f σ₀) = modeQuot q y m := by
    rw [show g = modeQuot QJ t m by rfl, map_modeQuot, hfQ, hft]
  have hfJ : QJ = (X - C t)^m * g := by
    apply Polynomial.map_injective (f σ₀) (σ₀.injective.comp Subtype.val_injective)
    simpa [hfQ, hft, hfg] using (mode_factor hqm.ne_zero y).1
  have hfσ (σ : K →ₐ[ℚ] ℂ) : q = (X - C (f σ t))^m * g.map (f σ) := by
    have he := congrArg (Polynomial.map (f σ)) hfJ
    rwa [hfQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] at he
  have hyσ (σ : K →ₐ[ℚ] ℂ) : ‖f σ t‖ ≤ T^(3*r+1) := by
    apply hb
    apply (mem_roots hqm.ne_zero).mpr
    have hm : m ≠ 0 := Nat.ne_of_gt ((rootMultiplicity_pos hqm.ne_zero).mpr hyroot)
    rw [Polynomial.IsRoot.def, hfσ σ]
    simp [hm]
  have hmapN (σ : K →ₐ[ℚ] ℂ) :
      f σ N = ((modeMatrix r m (f σ t) (g.map (f σ))).updateCol j
        (fun i ↦ pairCoeff ((X - C (f σ t))^i.val * g.map (f σ)) (fun k ↦ (v k : ℂ)))).det := by
    unfold N
    rw [RingHom.map_det]
    congr 1
    ext i k
    change f σ ((A.updateCol j b) i k) = _
    by_cases hh : k = j
    · simp [Matrix.updateCol_apply, hh, b, map_pairCoeff]
    · simp only [Matrix.updateCol_apply, hh, if_false]
      exact congrFun (congrFun (map_modeMatrix (f σ) r m t g) i) k
  have hNbound (σ : K →ₐ[ℚ] ℂ) : ‖f σ N‖ ≤ T^((r+2)^4) := by
    obtain ⟨hm, hM, hB⟩ := block_bounds hqm hr hdr hT hb (hyσ σ) (hfσ σ) _ hv
    rw [hmapN]
    apply det_bound hm hT
    intro i k
    by_cases hh : k = j
    · simpa [Matrix.updateCol_apply, hh] using hB i
    · simpa [Matrix.updateCol_apply, hh] using hM i k
  let Ac := modeMatrix r m y (modeQuot q y m)
  have hdet : Ac.det ≠ 0 :=
    modeMatrix_det_ne _ _ hy₀ (mode_factor hqm.ne_zero y).2
      (fun k ↦ (mode_row_degree hqm.ne_zero y k).trans_eq hdr)
  have hN : f σ₀ N = Ac.det * w j := by
    rw [hmapN, hft, hfg, ← Matrix.cramer_apply]
    change Ac.cramer _ j = _
    rw [← hw, cramer_mulVec]
    rfl
  have hN₀ : ι N ≠ 0 := by
    intro h
    have he : f σ₀ N = 0 := by change σ₀ (ι N) = 0; simp [h]
    exact (mul_ne_zero hdet hj) (hN.symm.trans he)
  have hNint : IsIntegral ℤ (ι N) := N.property
  have h₁ : 1 ≤ T := by linarith
  have hl := integral_eval_lower σ₀ hNint hN₀ hd (one_le_pow₀ h₁) hNbound
  change 1 ≤ ‖f σ₀ N‖ * (T^((r+2)^4))^r at hl
  rw [hN, norm_mul] at hl
  obtain ⟨hm, hma, _⟩ := block_bounds hqm hr hdr hT hb (hb y hy) (mode_factor hqm.ne_zero y).1 _ hv
  have hA : ‖Ac.det‖ ≤ T^((r+2)^4) := det_bound hm hT Ac hma
  calc
    1 ≤ ‖Ac.det‖ * ‖w j‖ * (T^((r+2)^4))^r := hl
    _ ≤ T^((r+2)^4) * ‖w j‖ * (T^((r+2)^4))^r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [Nat.mul_comm (r+1) ((r+2)^4), pow_mul T ((r+2)^4) (r+1),
        pow_succ (T^((r+2)^4)) r]
      ring

private lemma rec_coeff {K : Type*} [CommRing K] (E : LinearRecurrence K) (n : ℕ) :
    E.charPoly.coeff n = (if n = E.order then 1 else 0) -
      (if h : n < E.order then E.coeffs ⟨n, h⟩ else 0) := by
  unfold LinearRecurrence.charPoly
  rw [coeff_sub, finset_sum_coeff]
  simp only [coeff_monomial]
  congr 1
  · split <;> simp_all [eq_comm]
  · by_cases hn : n < E.order
    · rw [dif_pos hn, Finset.sum_eq_single (⟨n, hn⟩ : Fin E.order)]
      · simp
      · intro i _ hi
        exact if_neg (fun he ↦ hi (Fin.ext he))
      · simp
    · rw [dif_neg hn]
      apply Finset.sum_eq_zero
      intro i _
      have hi := i.isLt
      simp [show i.val ≠ n by omega, show n ≠ i.val by omega]

private lemma rec_degree {K : Type*} [CommRing K] [Nontrivial K] (E : LinearRecurrence K) :
    E.charPoly.natDegree = E.order := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [rec_coeff, Nat.ne_of_gt hn, show ¬ n < E.order by omega]
  · apply le_natDegree_of_ne_zero
    simp [rec_coeff]

private lemma rec_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (E : LinearRecurrence K) :
    E.charPoly.map f = (LinearRecurrence.mk E.order (fun i ↦ f (E.coeffs i))).charPoly := by
  ext n
  rw [coeff_map, rec_coeff, rec_coeff]
  by_cases h : n < E.order <;> by_cases h' : n = E.order <;> simp [h,h']

private lemma rec_root_bound (E : LinearRecurrence ℂ) (hr : 0 < E.order)
    {T : ℝ} (hT : 2 ≤ T) (hC : ∀ i, ‖E.coeffs i‖ ≤ T)
    {z : ℂ} (hz : E.charPoly.IsRoot z) :
    ‖z‖ ≤ T^(E.order+1) := by
  have h1 : 1 ≤ T := by linarith
  by_cases hh : ‖z‖ ≤ 1
  · exact hh.trans (one_le_pow₀ h1)
  have hz1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hh)
  have he : z^E.order = ∑ i : Fin E.order, E.coeffs i * z^i.val := by
    have hh := hz
    rw [Polynomial.IsRoot.def] at hh
    simpa only [LinearRecurrence.charPoly, eval_sub, eval_monomial, one_mul, eval_finset_sum,
      sub_eq_zero] using hh
  have hb : ‖z‖^E.order ≤ (E.order : ℝ)*T*‖z‖^(E.order-1) := by
    rw [← norm_pow, he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin E.order, T * ‖z‖^(E.order-1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hC i)
          (pow_le_pow_right₀ hz1 (by have := i.isLt; omega))
          (by positivity) (by linarith)
      _ = _ := by simp [mul_assoc]
  have hc : ‖z‖ ≤ (E.order:ℝ)*T := by
    nth_rw 1 [show E.order = (E.order-1)+1 by omega] at hb
    rw [pow_succ, mul_comm (‖z‖^(E.order-1))] at hb
    by_contra! hn
    exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hn (pow_pos (by linarith) _))
  exact hc.trans (by rw [pow_succ]; gcongr; exact nat_le_base_pow T hT _)

private lemma rat_norm_bound (a : ℚ) {H : ℕ} (ha : a.num.natAbs ≤ 2^H) :
    ‖(a : ℂ)‖ ≤ (2:ℝ)^H := by
  rw [Rat.cast_def, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hd : (1:ℝ) ≤ a.den := by exact_mod_cast a.pos
  have hn : |(a.num : ℝ)| ≤ (2:ℝ)^H := by
    rw [← Int.cast_abs]
    rw [← Int.natCast_natAbs]
    exact_mod_cast ha
  exact (div_le_self (abs_nonneg _) hd).trans hn

private lemma rat_scale_int (a : ℚ) {D : ℕ} (hd : a.den ∣ D) (k : ℕ) (hk : 0 < k) :
    ∃ b : ℤ, (b : ℂ) = (D : ℂ)^k * (a : ℂ) := by
  obtain ⟨d, hd⟩ := hd
  have hden : (a.den : ℂ) ≠ 0 := by exact_mod_cast a.den_nz
  have hde : (D : ℂ) = (a.den : ℂ) * (d : ℂ) := by exact_mod_cast hd
  have hmul : (d:ℂ) * (a.num:ℂ) = (D:ℂ) * (a:ℂ) := by
    rw [Rat.cast_def, hde]
    field_simp
  refine ⟨(D:ℤ)^(k-1) * (d:ℤ) * a.num, ?_⟩
  push_cast
  rw [mul_assoc, hmul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

private lemma mode_isSolution (E : LinearRecurrence ℂ) (c : ModeIdx E.charPoly → ℂ) :
    E.IsSolution (fun n ↦ modeSum E.charPoly c (X^n)) := by
  intro n
  have h := modeSum_mul c (X^n)
  have hm (i : ℕ) (a : ℂ) : monomial i a = a • X^i := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
  have hp : X^n * E.charPoly = X^(n+E.order) -
      ∑ i : Fin E.order, E.coeffs i • X^(n+i.val) := by
    simp only [LinearRecurrence.charPoly, mul_sub, Finset.mul_sum, hm,
      mul_smul_comm, one_smul, pow_add]
  rw [hp, map_sub, map_sum, sub_eq_zero] at h
  simpa only [map_smul, smul_eq_mul] using h

private lemma rec_unique {K : Type*} [CommSemiring K] (E : LinearRecurrence K)
    {v w : ℕ → K} (hv : E.IsSolution v) (hw : E.IsSolution w)
    (h : ∀ i : Fin E.order, v i = w i) : ∀ n, v n = w n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < E.order
    · exact h ⟨n, hn⟩
    · obtain ⟨d, hd⟩ : ∃ d, n = d + E.order := ⟨n-E.order, by omega⟩
      rw [hd, hv, hw]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (d+i.val) (by have := i.isLt; omega)]

private def modePoly (q : ℂ[X]) (c : ModeIdx q → ℂ)
    (y : {z // z ∈ q.roots.toFinset}) : ℂ[X] :=
  ∑ j : Fin (q.rootMultiplicity y.val), monomial j.val (c ⟨y, j⟩)

private lemma modePoly_coeff (q : ℂ[X]) (c : ModeIdx q → ℂ)
    (y : {z // z ∈ q.roots.toFinset}) (j : ℕ) :
    (modePoly q c y).coeff j =
      if h : j < q.rootMultiplicity y.val then c ⟨y, ⟨j,h⟩⟩ else 0 := by
  classical
  simp only [modePoly, finset_sum_coeff, coeff_monomial]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨j,h⟩ : Fin (q.rootMultiplicity y.val))]
    · simp
    · intro i _ hi
      exact if_neg (fun he ↦ hi (Fin.ext he))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    simp [show i.val ≠ j by omega, show j ≠ i.val by omega]

private lemma modePoly_degree (q : ℂ[X]) (hq : q ≠ 0) (c : ModeIdx q → ℂ)
    (y : {z // z ∈ q.roots.toFinset}) :
    (modePoly q c y).natDegree < q.rootMultiplicity y.val := by
  have hpos := (rootMultiplicity_pos hq).mpr
    ((mem_roots hq).mp (Multiset.mem_toFinset.mp y.property))
  apply Nat.lt_of_le_sub_one hpos
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h : ¬ n < q.rootMultiplicity y.val := by omega
  simp [modePoly_coeff, h]

private lemma modeSum_powers (q : ℂ[X]) (c : ModeIdx q → ℂ) (n : ℕ) :
    modeSum q c (X^n) =
      ∑ y : {z // z ∈ q.roots.toFinset}, (modePoly q c y).eval (n:ℂ) * y.val^n := by
  simp only [modeSum_apply, moment_X_pow, Fintype.sum_sigma, modePoly, eval_finset_sum,
    eval_monomial, Finset.sum_mul, mul_assoc]

set_option maxHeartbeats 350000 in
private lemma scaled_mode_output
    (F q : ℂ[X]) (Q : ℤ[X]) (hQ : Q.Monic) (hqZ : Q.map (Int.castRingHom ℂ) = q)
    (hqm : q.Monic) (hq0 : q.coeff 0 ≠ 0) (r H D : ℕ) (hr : 0 < r)
    (hdr : q.natDegree = r) (hDℂ : (D:ℂ) ≠ 0) (hqd : q = F.scaleRoots (D:ℂ))
    (hqr : q.roots = F.roots.map (fun z ↦ (D:ℂ)*z))
    (T : ℝ) (hT : 2 ≤ T) (hTdef : T = (2:ℝ)^(H+1))
    (hDb : (D:ℝ) ≤ T^(2*r)) (hqrb : ∀ y ∈ q.roots, ‖y‖ ≤ T^(3*r+1))
    (u : ℕ → ℚ) (vZ : Fin r → ℤ) (hvB : ∀ i, ‖(vZ i : ℂ)‖ ≤ T^((4*r+1)*r))
    (c : ModeIdx q → ℂ)
    (hs : ∀ n : ℕ, (D:ℂ)^(n+1)*(u n:ℂ) = modeSum q c (X^n))
    (hc : ∀ i : Fin r, modeSum q c (X^i.val) = (vZ i:ℂ)) :
    ∃ P : ℂ → Polynomial ℂ,
      (∀ n : ℕ, (u n : ℂ) = ∑ z ∈ F.roots.toFinset, (P z).eval (n : ℂ)*z^n) ∧
      (∀ z ∈ F.roots.toFinset, (P z).natDegree < rootMultiplicity z F) ∧
      (∀ z ∈ F.roots.toFinset, ∀ j : ℕ, (P z).coeff j ≠ 0 →
        1 ≤ ‖(P z).coeff j‖ * (2:ℝ)^((H+1)*(r+2)^6)) := by
  classical
  have hT1 : 1 ≤ T := by linarith
  let f : ℂ → ℂ := fun z ↦ (D:ℂ)*z
  have hf : Function.Injective f := fun a b h ↦ (mul_left_cancel₀ hDℂ h)
  have hrootmap : q.roots.toFinset = F.roots.toFinset.image f := by
    ext y
    simp [hqr, f, Finset.mem_image, Multiset.mem_map]
  have hroot (z : ℂ) (hz : z ∈ F.roots.toFinset) : f z ∈ q.roots.toFinset := by
    rw [hrootmap]
    exact Finset.mem_image_of_mem _ hz
  have hmult (z : ℂ) : q.rootMultiplicity (f z) = F.rootMultiplicity z := by
    rw [hqd]
    apply rootMultiplicity_scaleRoots
    intro a b h
    exact hf h
  let M : ℂ → ℂ[X] := fun y ↦ if hy : y ∈ q.roots.toFinset then modePoly q c ⟨y,hy⟩ else 0
  let P : ℂ → ℂ[X] := fun z ↦ C ((D:ℂ)⁻¹) * M (f z)
  have hP (z : ℂ) (hz : z ∈ F.roots.toFinset) :
      P z = C ((D:ℂ)⁻¹) * modePoly q c ⟨f z, hroot z hz⟩ := by simp only [P, M, dif_pos (hroot z hz)]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro n
    have hS : modeSum q c (X^n) = ∑ y ∈ q.roots.toFinset, (M y).eval (n:ℂ)*y^n := by
      rw [modeSum_powers]
      refine (Finset.sum_congr rfl ?_).trans
        (Finset.sum_subtype q.roots.toFinset (fun _ ↦ Iff.rfl)
          (fun y ↦ (M y).eval (n:ℂ)*y^n)).symm
      intro y _
      simp only [M, dif_pos y.property]
    apply (mul_right_inj' (pow_ne_zero (n+1) hDℂ)).mp
    change (D:ℂ)^(n+1)*(u n:ℂ) = (D:ℂ)^(n+1) * ∑ z ∈ F.roots.toFinset, (P z).eval (n:ℂ) * z^n
    rw [hs, hS, hrootmap, Finset.sum_image hf.injOn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [hP z hz, eval_mul, eval_C]
    simp only [M, dif_pos (hroot z hz), f, mul_pow, pow_succ]
    field_simp <;> ring
  · intro z hz
    rw [hP z hz, ← hmult z]
    let y : {x // x ∈ q.roots.toFinset} := ⟨f z, hroot z hz⟩
    calc
      (C ((D:ℂ)⁻¹) * modePoly q c y).natDegree ≤
          (C ((D:ℂ)⁻¹)).natDegree + (modePoly q c y).natDegree := natDegree_mul_le
      _ = (modePoly q c y).natDegree := by rw [natDegree_C, zero_add]
      _ < q.rootMultiplicity y.val := modePoly_degree q hqm.ne_zero c y
  · intro z hz j hj
    let y : {z // z ∈ q.roots.toFinset} := ⟨f z, hroot z hz⟩
    have hy : y.val ∈ q.roots := Multiset.mem_toFinset.mp y.property
    have hy0 : y.val ≠ 0 := by
      intro he
      have hh := (mem_roots hqm.ne_zero).mp hy
      rw [Polynomial.IsRoot.def, he, ← coeff_zero_eq_eval_zero] at hh
      exact hq0 hh
    have he : (P z).coeff j = (D:ℂ)⁻¹ * (modePoly q c y).coeff j := by
      rw [hP z hz, coeff_C_mul]
    have hj' : j < q.rootMultiplicity y.val := by
      by_contra h
      exact hj (by rw [he, modePoly_coeff, dif_neg h, mul_zero])
    let k : Fin (q.rootMultiplicity y.val) := ⟨j, hj'⟩
    have hkc : c ⟨y,k⟩ = (D:ℂ)*(P z).coeff j := by
      rw [he, modePoly_coeff, dif_pos hj', ← mul_assoc, mul_inv_cancel₀ hDℂ, one_mul]
    have hcnz : c ⟨y,k⟩ ≠ 0 := by rw [hkc]; exact mul_ne_zero hDℂ hj
    have hb :
        modeMatrix r (q.rootMultiplicity y.val) y.val (modeQuot q y.val (q.rootMultiplicity y.val)) *ᵥ
            (fun i ↦ c ⟨y,i⟩) =
          fun i ↦ pairCoeff ((X - C y.val)^i.val * modeQuot q y.val (q.rootMultiplicity y.val))
            (fun k ↦ (vZ k : ℂ)) := by
      funext i
      have hrow := (mode_row_degree hqm.ne_zero y.val i).trans_eq hdr
      rw [← modeSum_row_at hqm.ne_zero hdr c y i, modeSum_pair c hrow]
      congr 1
      funext k
      exact hc k
    have hl := mode_coefficient_bound Q hQ hqZ hr hdr hT hqrb vZ hvB hy hy0 hb k hcnz
    rw [hkc, norm_mul, Complex.norm_natCast] at hl
    calc
      1 ≤ ((D:ℝ)*‖(P z).coeff j‖) * T^((r+1)*(r+2)^4) := hl
      _ ≤ (T^(2*r)*‖(P z).coeff j‖) * T^((r+1)*(r+2)^4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDb (norm_nonneg _)) (by positivity)
      _ = ‖(P z).coeff j‖ * T^((r+1)*(r+2)^4+2*r) := by rw [pow_add]; ring
      _ ≤ ‖(P z).coeff j‖ * T^((r+2)^6) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply pow_le_pow_right₀ hT1
        rw [show (r+2)^6 = (r+1)*(r+2)^4+2*r +
          (r^6 + 11*r^5 + 51*r^4 + 128*r^3 + 184*r^2 + 142*r + 48) by ring]
        exact Nat.le_add_right _ _
      _ = _ := by rw [hTdef, ← pow_mul]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_306489.main := by
  intro E hr u hu H hcn hcd hun hud h0
  classical
  dsimp only
  let r := E.order
  let T : ℝ := (2:ℝ)^(H+1)
  have hT : 2 ≤ T := by
    exact (show (2:ℝ)^1 ≤ (2:ℝ)^(H+1) from
      pow_le_pow_right₀ (by norm_num) (by omega)).trans' (by norm_num)
  have hT1 : 1 ≤ T := by linarith
  have hTH : (2:ℝ)^H ≤ T := pow_le_pow_right₀ (by norm_num) (by omega)
  let D₁ : ℕ := ∏ i : Fin r, (E.coeffs i).den
  let D₂ : ℕ := ∏ i : Fin r, (u i.val).den
  let D := D₁ * D₂
  have hD₀ : 0 < D := Nat.mul_pos
    (Finset.prod_pos (fun i _ ↦ (E.coeffs i).pos))
    (Finset.prod_pos (fun i _ ↦ (u i.val).pos))
  have hDℂ : (D : ℂ) ≠ 0 := by exact_mod_cast hD₀.ne'
  have hD₁ (i : Fin r) : (E.coeffs i).den ∣ D :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i : Fin r ↦ (E.coeffs i).den)
      (Finset.mem_univ i)) _
  have hD₂ (i : Fin r) : (u i.val).den ∣ D :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i : Fin r ↦ (u i.val).den)
      (Finset.mem_univ i)) _
  have hDb : (D : ℝ) ≤ T^(2*r) := by
    have ha₁ : (D₁:ℝ) ≤ T^r := by
      simp only [D₁, Nat.cast_prod]
      simpa using (real_prod_bound Finset.univ
        (fun i : Fin r ↦ ((E.coeffs i).den:ℝ)) T (fun _ _ ↦ by positivity)
        (fun i _ ↦ (by exact_mod_cast hcd i : ((E.coeffs i).den : ℝ) ≤ (2:ℝ)^H).trans hTH))
    have ha₂ : (D₂:ℝ) ≤ T^r := by
      simp only [D₂, Nat.cast_prod]
      simpa using (real_prod_bound Finset.univ
        (fun i : Fin r ↦ ((u i.val).den:ℝ)) T (fun _ _ ↦ by positivity)
        (fun i _ ↦ (by exact_mod_cast hud i : ((u i.val).den : ℝ) ≤ (2:ℝ)^H).trans hTH))
    rw [show D = D₁*D₂ by rfl, Nat.cast_mul, two_mul, pow_add]
    exact mul_le_mul ha₁ ha₂ (by positivity) (by positivity)
  have hcoef (i : Fin r) : ∃ a : ℤ, (a : ℂ) = (D:ℂ)^(r-i.val) * (E.coeffs i : ℂ) :=
    rat_scale_int _ (hD₁ i) _ (by have := i.isLt; omega)
  let A : LinearRecurrence ℤ := ⟨r, fun i ↦ (hcoef i).choose⟩
  let B : LinearRecurrence ℂ := ⟨r, fun i ↦ (A.coeffs i : ℂ)⟩
  let E₀ : LinearRecurrence ℂ := ⟨r, fun i ↦ (E.coeffs i : ℂ)⟩
  let F := E.charPoly.map (Rat.castHom ℂ)
  let q := B.charPoly
  have hB (i : Fin r) : B.coeffs i = (D:ℂ)^(r-i.val) * E₀.coeffs i :=
    (hcoef i).choose_spec
  have hF : F = E₀.charPoly := rec_map _ _
  have hqZ : A.charPoly.map (Int.castRingHom ℂ) = q := rec_map _ _
  have hqm : q.Monic := B.charPoly_monic
  have hdr : q.natDegree = r := rec_degree B
  have hqd : q = F.scaleRoots (D:ℂ) := by
    rw [hF]
    ext i
    rw [show q = B.charPoly by rfl, coeff_scaleRoots, rec_degree, rec_coeff, rec_coeff]
    change (if i = r then 1 else 0) - (if h : i < r then B.coeffs ⟨i,h⟩ else 0) =
      ((if i = r then 1 else 0) - (if h : i < r then E₀.coeffs ⟨i,h⟩ else 0)) * (D:ℂ)^(r-i)
    by_cases hi : i < r
    · simp [hi, Nat.ne_of_lt hi, hB]
      exact mul_comm _ _
    · by_cases hi' : i = r <;> simp [hi, hi']
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hqd, coeff_scaleRoots, coeff_map]
    refine mul_ne_zero ?_ (pow_ne_zero _ hDℂ)
    change ((E.charPoly.coeff 0 : ℚ) : ℂ) ≠ 0
    exact_mod_cast h0
  have hqr : q.roots = F.roots.map (fun z ↦ (D:ℂ)*z) := by
    rw [hqd, roots_scaleRoots F (isUnit_iff_ne_zero.mpr hDℂ)]
  have hqrb (y : ℂ) (hy : y ∈ q.roots) : ‖y‖ ≤ T^(3*r+1) := by
    rw [hqr] at hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    have hz' : E₀.charPoly.IsRoot z := (mem_roots E₀.charPoly_monic.ne_zero).mp (hF ▸ hz)
    have hzB : ‖z‖ ≤ T^(r+1) :=
      rec_root_bound E₀ hr hT (fun i ↦ (rat_norm_bound _ (hcn i)).trans hTH) hz'
    rw [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ T^(2*r)*T^(r+1) := mul_le_mul hDb hzB (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1 <;> omega
  let v : ℕ → ℂ := fun n ↦ (D:ℂ)^(n+1)*(u n:ℂ)
  have hvi (i : Fin r) : ∃ a : ℤ, (a:ℂ) = v i.val :=
    rat_scale_int _ (hD₂ i) _ (by omega)
  let vZ : Fin r → ℤ := fun i ↦ (hvi i).choose
  have hvZ (i : Fin r) : (vZ i : ℂ) = v i.val := (hvi i).choose_spec
  have hvB (i : Fin r) : ‖(vZ i : ℂ)‖ ≤ T^((4*r+1)*r) := by
    rw [hvZ, show v i.val = (D:ℂ)^(i.val+1)*(u i.val:ℂ) by rfl,
      norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (T^(2*r))^(i.val+1)*T :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hDb _) ((rat_norm_bound _ (hun i)).trans hTH)
          (by positivity) (by positivity)
      _ ≤ (T^(2*r))^r*T := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (one_le_pow₀ hT1) (by have := i.isLt; omega)) (by positivity)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_succ]
        apply pow_le_pow_right₀ hT1
        have hr' : 1 ≤ r := hr
        nlinarith [Nat.zero_le (r*r)]
  have hvs : B.IsSolution v := by
    intro n
    have hu' : (u (n+r) : ℂ) = ∑ i : Fin r, (E.coeffs i : ℂ) * (u (n+i.val) : ℂ) := by
      exact_mod_cast hu n
    change (D:ℂ)^(n+r+1)*(u (n+r):ℂ) = ∑ i : Fin r, B.coeffs i * ((D:ℂ)^(n+i.val+1)*(u (n+i.val):ℂ))
    rw [hu', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hB]
    change _ = (D:ℂ)^(r-i.val)*(E.coeffs i:ℂ)*((D:ℂ)^(n+i.val+1)*(u (n+i.val):ℂ))
    rw [show n+r+1 = (r-i.val)+(n+i.val+1) by have := i.isLt; omega, pow_add]
    ring
  obtain ⟨c, hc⟩ := modes_exist q hqm.ne_zero hq0 (fun i ↦ v i.val)
  have hc' (i : Fin r) : modeSum q c (X^i.val) = v i.val := by
    exact hc ⟨i.val, hdr.symm ▸ i.isLt⟩
  have hs : ∀ n, v n = modeSum q c (X^n) :=
    rec_unique B hvs (mode_isSolution B c) (fun i ↦ (hc' i).symm)
  exact scaled_mode_output F q A.charPoly A.charPoly_monic hqZ hqm hq0 r H D hr hdr hDℂ
    hqd hqr T hT rfl hDb hqrb u vZ hvB c hs (fun i ↦ (hc' i).trans (hvZ i).symm)
