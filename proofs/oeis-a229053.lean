import OMAStatements.S_oeis_a229053
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1ed76e79d43e640cd287017ce50cdc3efc52a781/statements/oeis-a182172.lean#L20-L23 (via LTS Wiki)
-- (the counting function A of the merged statement oeis-a182172, statement credit @max-otc)
namespace A229053Src

noncomputable def A (n k : ℕ) : ℕ :=
  Set.ncard {w : Fin n → Fin k | ∀ m ≤ n, ∀ i j : Fin k, i ≤ j →
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card}

end A229053Src

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1ed76e79d43e640cd287017ce50cdc3efc52a781/proofs/oeis-a182172.lean#L4-L5853 (via LTS Wiki)
-- (Regev's asymptotic for every k, proof of oeis-a182172 by @k-sandhu; only `open OMA.S_oeis_a182172` is replaced by `open A229053Src`)
namespace OeisA182172Proof

open Real MeasureTheory Filter Topology BigOperators Finset
open A229053Src

-- ============================================================================
-- Section 1: Exact SYT / ballot-word dimension formula via determinant identity
-- ============================================================================

section SYTFormula

private def descVandermonde {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (x i - x j)

private def ascVandermonde {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (x j - x i)

private lemma descVandermonde_eq_mul_ascVandermonde {k : ℕ} (x : Fin k → ℝ) :
    descVandermonde x = (-1 : ℝ) ^ (k * (k - 1) / 2) * ascVandermonde x := by
  have hcard : ∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k * (k - 1) / 2 := by
    have h1 : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k - 1 - i.val := by
      intro i
      have heq : Finset.univ.filter (fun j : Fin k => i < j) =
          (Finset.Ioo i.val k).attach.image (fun m => ⟨m.1, (Finset.mem_Ioo.mp m.2).2⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Finset.mem_Ioo, Subtype.exists]
        constructor
        · intro hij
          exact ⟨j.val, ⟨hij, j.isLt⟩, rfl⟩
        · rintro ⟨m, ⟨him, hmk⟩, hjm⟩
          have : m = j.val := congrArg Fin.val hjm
          omega
      rw [heq, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ioo]
        omega
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    simp_rw [h1]
    have hsum : ∑ i : Fin k, (k - 1 - i.val) = ∑ m ∈ Finset.range k, m := by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [Fin.sum_univ_eq_sum_range (fun m => k - m)]
        have := Finset.sum_range_reflect (fun m => m) (k + 1)
        simpa using this
    rw [hsum, Finset.sum_range_id]
  dsimp [descVandermonde, ascVandermonde]
  rw [← hcard, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

private lemma ascVandermonde_eq_det_vandermonde {k : ℕ} (x : Fin k → ℝ) :
    ascVandermonde x = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  dsimp [ascVandermonde]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  ext j
  simp [Finset.mem_Ioi]

private lemma det_eq_det_vandermonde_of_monic_polys {k : ℕ} (P : Fin k → Polynomial ℝ)
    (hdeg : ∀ j : Fin k, (P j).natDegree = j.val)
    (hmonic : ∀ j : Fin k, (P j).Monic)
    (x : Fin k → ℝ) :
    (Matrix.of fun i j : Fin k => (P j).eval (x i)).det = (Matrix.vandermonde x).det := by
  -- Write M = vandermonde x * U where U is upper-triangular with 1s on diagonal
  let U : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r j => (P j).coeff r.val
  have hmul : (Matrix.of fun i j : Fin k => (P j).eval (x i)) = Matrix.vandermonde x * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    rw [Polynomial.eval_eq_sum_range' (n := k) (by rw [hdeg j]; exact j.isLt)]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hU_tri : U.BlockTriangular id := by
    intro r j hlt
    dsimp [U]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hdeg j]
    exact hlt
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_upperTriangular hU_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    dsimp [U]
    rw [← hdeg j]
    exact (hmonic j).coeff_natDegree
  rw [hmul, Matrix.det_mul, hU_det, mul_one]

private noncomputable def fallPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => fallPoly m * (Polynomial.X - Polynomial.C (m : ℝ))

private lemma fallPoly_monic (m : ℕ) : (fallPoly m).Monic := by
  induction m with
  | zero => exact Polynomial.monic_one
  | succ m ih => exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma fallPoly_natDegree (m : ℕ) : (fallPoly m).natDegree = m := by
  induction m with
  | zero => simp [fallPoly]
  | succ m ih =>
    rw [fallPoly, (fallPoly_monic m).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
      Polynomial.natDegree_X_sub_C]

private lemma fallPoly_eval_sub_one (m : ℕ) (t : ℝ) :
    t * (fallPoly m).eval (t - 1) = (fallPoly (m + 1)).eval t := by
  induction m with
  | zero => simp [fallPoly]
  | succ m ih =>
    simp only [fallPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, ih]
    simp only [fallPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    ring

private lemma fallPoly_coeff_sub_one (k : ℕ) :
    (fallPoly k).coeff (k - 1) = if k = 0 then 1 else -((k * (k - 1) / 2 : ℕ) : ℝ) := by
  induction k with
  | zero => simp [fallPoly]
  | succ k ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases k with
    | zero => simp [fallPoly]
    | succ k =>
      rw [fallPoly, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih
      have hlead : (fallPoly (k + 1)).coeff (k + 1) = 1 := by
        have h := (fallPoly_monic (k + 1)).coeff_natDegree
        rwa [fallPoly_natDegree] at h
      rw [ih, hlead, one_mul]
      have htri : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
        have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by positivity)]
      rw [htri]
      push_cast
      ring

private lemma sum_mul_descVandermonde_sub_single {k : ℕ} (x : Fin k → ℝ) :
    ∑ r : Fin k, x r * descVandermonde (Function.update x r (x r - 1)) =
      (∑ r : Fin k, x r - ((k * (k - 1) / 2 : ℕ) : ℝ)) * descVandermonde x := by
  cases k with
  | zero => simp [descVandermonde]
  | succ k =>
    -- Prove the equivalent identity for ascVandermonde (same sign factor (-1)^C(k+1, 2))
    simp_rw [descVandermonde_eq_mul_ascVandermonde, Nat.add_sub_cancel]
    have hmul : ∑ r : Fin (k + 1), x r * ((-1 : ℝ) ^ ((k + 1) * k / 2) *
        ascVandermonde (Function.update x r (x r - 1))) =
        (-1 : ℝ) ^ ((k + 1) * k / 2) *
        ∑ r : Fin (k + 1), x r * ascVandermonde (Function.update x r (x r - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul, ← mul_assoc, mul_comm _ ((-1 : ℝ) ^ _), mul_assoc]
    congr 1
    -- Express ascVandermonde y = det (fallPoly j).eval (y i)
    have hdet_fall : ∀ y : Fin (k + 1) → ℝ,
        ascVandermonde y = (Matrix.of fun i j : Fin (k + 1) => (fallPoly j.val).eval (y i)).det := by
      intro y
      rw [ascVandermonde_eq_det_vandermonde]
      exact (det_eq_det_vandermonde_of_monic_polys (fun j => fallPoly j.val)
        (fun j => fallPoly_natDegree j.val) (fun j => fallPoly_monic j.val) y).symm
    -- Consider polynomial matrix A(T)_{i, j} = C(fallPoly j (x i)) + X * C(fallPoly (j+1) (x i))
    let A : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial ℝ) :=
      Matrix.of fun i j =>
        Polynomial.C ((fallPoly j.val).eval (x i)) +
        Polynomial.X * Polynomial.C ((fallPoly (j.val + 1)).eval (x i))
    -- Helper: coeff of X^1 in a product of linear polynomials (c i + X * d i)
    have hcoeff1_prod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (c d : ι → ℝ),
        (∏ i ∈ s, (Polynomial.C (c i) + Polynomial.X * Polynomial.C (d i))).coeff 1 =
        ∑ r ∈ s, d r * ∏ i ∈ s.erase r, c i := by
      intro ι _ s c d
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.coeff_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ih]
        have hcoeff0 : (∏ i ∈ s, (Polynomial.C (c i) + Polynomial.X * Polynomial.C (d i))).coeff 0 =
            ∏ i ∈ s, c i := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | insert b s hb ihs =>
            rw [Finset.prod_insert hb, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
              Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
              zero_mul, add_zero, ← Polynomial.coeff_zero_eq_eval_zero, ihs, Finset.prod_insert hb]
        rw [hcoeff0, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : a ≠ r := fun h => ha (h ▸ hr)
        have her : (insert a s).erase r = insert a (s.erase r) := Finset.erase_insert_of_ne hne
        rw [her, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
    -- Compute (A.det).coeff 1 in TWO ways!
    -- Way 1: expand by rows (i = row index) -> ∑ r, x r * ascVandermonde (update x r (x r - 1))
    have hway1 : A.det.coeff 1 =
        ∑ r : Fin (k + 1), x r * ascVandermonde (Function.update x r (x r - 1)) := by
      rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
      have hterm : ∀ σ : Equiv.Perm (Fin (k + 1)),
          (Equiv.Perm.sign σ • ∏ i : Fin (k + 1), A (σ i) i).coeff 1 =
          ∑ r : Fin (k + 1), Equiv.Perm.sign σ •
            ((fallPoly ((σ⁻¹ r).val + 1)).eval (x r) *
              ∏ i ∈ Finset.univ.erase (σ⁻¹ r), (fallPoly i.val).eval (x (σ i))) := by
        intro σ
        rw [Units.smul_def, Polynomial.coeff_smul, ← Units.smul_def, ← Finset.smul_sum]
        congr 1
        have hprod := hcoeff1_prod Finset.univ
          (fun i => (fallPoly i.val).eval (x (σ i)))
          (fun i => (fallPoly (i.val + 1)).eval (x (σ i)))
        change (∏ i : Fin (k + 1), (Polynomial.C ((fallPoly i.val).eval (x (σ i))) +
          Polynomial.X * Polynomial.C ((fallPoly (i.val + 1)).eval (x (σ i))))).coeff 1 = _
        rw [hprod]
        refine Fintype.sum_equiv σ _ _ fun i => ?_
        simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdet_fall, Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_smul_comm]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ⁻¹ r))]
      simp only [Matrix.of_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Function.update_self]
      rw [← mul_assoc, fallPoly_eval_sub_one]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : σ i ≠ r := fun h => (Finset.mem_erase.mp hi).1 (by rw [← h, Equiv.symm_apply_apply])
      rw [Function.update_of_ne hne]
    -- Way 2: expand by columns (j = col index) -> det(c_0, ..., c_{k-1}, c_{k+1})
    have hway2 : A.det.coeff 1 =
        (Matrix.of fun i j : Fin (k + 1) =>
          if j.val = k then (fallPoly (k + 1)).eval (x i)
          else (fallPoly j.val).eval (x i)).det := by
      rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
      have hterm : ∀ σ : Equiv.Perm (Fin (k + 1)),
          (Equiv.Perm.sign σ • ∏ j : Fin (k + 1), A (σ j) j).coeff 1 =
          ∑ col : Fin (k + 1), Equiv.Perm.sign σ •
            ((fallPoly (col.val + 1)).eval (x (σ col)) *
              ∏ j ∈ Finset.univ.erase col, (fallPoly j.val).eval (x (σ j))) := by
        intro σ
        rw [Units.smul_def, Polynomial.coeff_smul, ← Units.smul_def, ← Finset.smul_sum]
        congr 1
        exact hcoeff1_prod Finset.univ
          (fun j => (fallPoly j.val).eval (x (σ j)))
          (fun j => (fallPoly (j.val + 1)).eval (x (σ j)))
      simp_rw [hterm]
      rw [Finset.sum_comm]
      -- For col < Fin.last k, column col and column (col + 1) are EQUAL, so determinant is 0!
      rw [Finset.sum_eq_single (Fin.last k)]
      · rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last k))]
        simp only [Matrix.of_apply, Fin.val_last, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        rw [if_neg hne]
      · intro col _ hne
        have hlt : col.val < k := by have := col.isLt; have : col.val ≠ k := fun h => hne (Fin.ext h); omega
        let col' : Fin (k + 1) := ⟨col.val + 1, by omega⟩
        have hcol_ne : col ≠ col' := fun h => by have := congrArg Fin.val h; dsimp [col'] at this; omega
        let Mcol : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
          Matrix.of fun i j => if j = col then (fallPoly (col.val + 1)).eval (x i)
            else (fallPoly j.val).eval (x i)
        have hMdet : Mcol.det = ∑ σ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign σ •
            ((fallPoly (col.val + 1)).eval (x (σ col)) *
              ∏ j ∈ Finset.univ.erase col, (fallPoly j.val).eval (x (σ j))) := by
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          congr 1
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ col)]
          simp only [Mcol, Matrix.of_apply, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [if_neg (Finset.mem_erase.mp hj).1]
        rw [← hMdet]
        apply Matrix.det_zero_of_column_eq hcol_ne
        intro i
        simp [Mcol, col', hcol_ne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Evaluate det(c_0, ..., c_{k-1}, c_{k+1}) = (∑ x_r - C(k+1, 2)) * det(c_0, ..., c_k)!
    -- Since prod_{r=0}^k (T - x_r) = T^{k+1} - (∑ x_r) T^k + lower, and fallPoly (k+1) = T^{k+1} - C(k+1,2) T^k + lower,
    -- the polynomial R(T) := fallPoly (k+1) (T) - prod_{r=0}^k (T - x_r) has degree <= k,
    -- coeff of T^k is (∑ x_r - C(k+1, 2)), and R(x_i) = (fallPoly (k+1)).eval (x_i) for all i!
    let prodPoly : Polynomial ℝ := ∏ r : Fin (k + 1), (Polynomial.X - Polynomial.C (x r))
    have hprod_monic : prodPoly.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (x r)
    have hprod_deg : prodPoly.natDegree = k + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C (x r))]
      simp
    have hprod_coeff_k : prodPoly.coeff k = -∑ r : Fin (k + 1), x r := by
      have hgen : ∀ (s : Finset (Fin (k + 1))),
          (∏ r ∈ s, (Polynomial.X - Polynomial.C (x r))).coeff (s.card - 1) =
            if s.card = 0 then 1 else -∑ r ∈ s, x r := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases hs : s.card = 0
          · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hs
            subst hs_emp; simp
          · simp only [hs, ↓reduceIte] at ih
            have hm : (∏ r ∈ s, (Polynomial.X - Polynomial.C (x r))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (x r)
            have hd : (∏ r ∈ s, (Polynomial.X - Polynomial.C (x r))).natDegree = s.card := by
              rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C (x r))]
              simp
            have hlead : (∏ r ∈ s, (Polynomial.X - Polynomial.C (x r))).coeff s.card = 1 := by
              rw [← hd]; exact hm.coeff_natDegree
            have hX : (Polynomial.X * ∏ r ∈ s, (Polynomial.X - Polynomial.C (x r))).coeff s.card =
                (∏ r ∈ s, (Polynomial.X - Polynomial.C (x r))).coeff (s.card - 1) := by
              have hs_eq : s.card = (s.card - 1) + 1 := by omega
              conv_lhs => rw [hs_eq]
              exact Polynomial.coeff_X_mul _ _
            rw [hX, ih, hlead, mul_one, Finset.sum_insert ha]
            ring
      simpa using hgen Finset.univ
    let R : Polynomial ℝ := fallPoly (k + 1) - prodPoly
    have hR_eval : ∀ i : Fin (k + 1), R.eval (x i) = (fallPoly (k + 1)).eval (x i) := by
      intro i
      dsimp [R, prodPoly]
      rw [Polynomial.eval_sub, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
      · ring
      · simp
    have hR_coeff_gt : ∀ m : ℕ, k < m → R.coeff m = 0 := by
      intro m hm
      dsimp [R]
      rw [Polynomial.coeff_sub]
      by_cases hm1 : m = k + 1
      · subst hm1
        have h1 : (fallPoly (k + 1)).coeff (k + 1) = 1 := by
          have h := (fallPoly_monic (k + 1)).coeff_natDegree
          rwa [fallPoly_natDegree] at h
        have h2 : prodPoly.coeff (k + 1) = 1 := by
          have h := hprod_monic.coeff_natDegree
          rwa [hprod_deg] at h
        rw [h1, h2, sub_self]
      · have hgt : k + 1 < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallPoly_natDegree]; exact hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hprod_deg]; exact hgt), sub_self]
    have hR_coeff_k : R.coeff k = ∑ r : Fin (k + 1), x r - (((k + 1) * k / 2 : ℕ) : ℝ) := by
      dsimp [R]
      rw [Polynomial.coeff_sub, hprod_coeff_k]
      have hf := fallPoly_coeff_sub_one (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hf
      rw [hf]
      ring
    -- Express the Way 2 matrix as vandermonde x * U2 where U2 is upper triangular!
    let P2 : Fin (k + 1) → Polynomial ℝ := fun j => if j.val = k then R else fallPoly j.val
    let U2 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun r j => (P2 j).coeff r.val
    have hmul2 : (Matrix.of fun i j : Fin (k + 1) =>
        if j.val = k then (fallPoly (k + 1)).eval (x i) else (fallPoly j.val).eval (x i)) =
        Matrix.vandermonde x * U2 := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U2]
      have hP2_eval : (if j.val = k then (fallPoly (k + 1)).eval (x i) else (fallPoly j.val).eval (x i)) =
          (P2 j).eval (x i) := by
        dsimp [P2]; split_ifs with h
        · exact (hR_eval i).symm
        · rfl
      rw [hP2_eval]
      have hP2_deg : (P2 j).natDegree < k + 1 := by
        dsimp [P2]; split_ifs with h
        · by_cases hR0 : R = 0
          · simp [hR0]
          · by_contra hge
            have hgt : k < R.natDegree := by omega
            exact (Polynomial.leadingCoeff_ne_zero.mpr hR0) (hR_coeff_gt R.natDegree hgt)
        · rw [fallPoly_natDegree]; exact j.isLt
      rw [Polynomial.eval_eq_sum_range' hP2_deg, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hU2_tri : U2.BlockTriangular id := by
      intro r j hlt
      dsimp [U2, P2]
      split_ifs with hj
      · have hlt' : j.val < r.val := hlt
        have hgt : k < r.val := by omega
        exact hR_coeff_gt r.val hgt
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [fallPoly_natDegree]; exact hlt
    have hU2_det : U2.det = ∑ r : Fin (k + 1), x r - (((k + 1) * k / 2 : ℕ) : ℝ) := by
      rw [Matrix.det_of_isUpperTriangular hU2_tri]
      rw [Finset.prod_eq_single (Fin.last k)]
      · dsimp [U2, P2]; simp [hR_coeff_k]
      · intro j _ hne
        have hjk : j.val ≠ k := fun h => hne (Fin.ext h)
        dsimp [U2, P2]; rw [if_neg hjk]
        have hm := (fallPoly_monic j.val).coeff_natDegree
        rwa [fallPoly_natDegree] at hm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hway1, hway2, hmul2, Matrix.det_mul, ← ascVandermonde_eq_det_vandermonde, hU2_det, mul_comm]

-- Now define ballot words and prove the exact dimension formula!
private def IsBallot {n k : ℕ} (w : Fin n → Fin k) : Prop :=
  ∀ m ≤ n, ∀ i j : Fin k, i ≤ j →
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card

private def letterCount {n k : ℕ} (w : Fin n → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => w t = i)).card

private def validShapes (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
    (fun lam => (∑ i : Fin k, lam i = n) ∧ Antitone lam)

private noncomputable def ballotCount (n k : ℕ) (lam : Fin k → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin k => IsBallot w ∧ letterCount w = lam)).card

private lemma A_eq_sum_ballotCount (n k : ℕ) :
    A n k = ∑ lam ∈ validShapes n k, ballotCount n k lam := by
  classical
  dsimp [A, ballotCount]
  rw [show {w : Fin n → Fin k | ∀ m ≤ n, ∀ i j : Fin k, i ≤ j →
        (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
        (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card} =
      ↑(Finset.univ.filter (fun w : Fin n → Fin k => IsBallot w)) by
    ext w; change IsBallot w ↔ w ∈ Finset.univ.filter (fun w => IsBallot w); simp]
  rw [Set.ncard_coe_finset]
  have hmaps : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin k => IsBallot w),
      letterCount w ∈ validShapes n k := by
    intro w hw
    have hbw : IsBallot w := (Finset.mem_filter.mp hw).2
    rw [validShapes, Finset.mem_filter]
    have hsum : ∑ i : Fin k, letterCount w i = n := by
      dsimp [letterCount]
      have := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa using this.symm
    refine ⟨?_, hsum, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hle : letterCount w i ≤ ∑ j : Fin k, letterCount w j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro i j hij
      have h := hbw n (le_refl n) i j hij
      simpa [letterCount, Fin.isLt] using h
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun lam _ => ?_
  apply congrArg Finset.card
  ext w
  simp [and_comm]

private lemma shifted_descVandermonde_zero (k : ℕ) :
    descVandermonde (fun i : Fin k => ((k - 1 - i.val : ℕ) : ℝ)) =
      ∏ i : Fin k, (((k - 1 - i.val).factorial : ℕ) : ℝ) := by
  dsimp [descVandermonde]
  refine Finset.prod_congr rfl fun i _ => ?_
  have heq : ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      (((k - 1 - i.val : ℕ) : ℝ) - ((k - 1 - j.val : ℕ) : ℝ)) =
      ∏ m ∈ Finset.Icc 1 (k - 1 - i.val), (m : ℝ) := by
    refine Finset.prod_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_Icc]; have := j.isLt; omega
    · intro j1 hj1 j2 hj2 h
      have h1 : i < j1 := (Finset.mem_filter.mp hj1).2
      have h2 : i < j2 := (Finset.mem_filter.mp hj2).2
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨⟨i.val + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show i.val < i.val + m; omega⟩, ?_⟩
      simp
    · intro j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hjlt := j.isLt
      have hnat : (k - 1 - i.val) - (k - 1 - j.val) = j.val - i.val := by omega
      rw [← Nat.cast_sub (by omega), hnat]
  rw [heq]
  have hfac : ∀ m : ℕ, ∏ r ∈ Finset.Icc 1 m, (r : ℝ) = (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  exact hfac (k - 1 - i.val)

private lemma ballotCount_formula (n k : ℕ) (lam : Fin k → ℕ) (hlam : lam ∈ validShapes n k) :
    (ballotCount n k lam : ℝ) =
      (n.factorial : ℝ) * descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
        ∏ i : Fin k, (((lam i + (k - 1 - i.val)).factorial : ℕ) : ℝ) := by
  induction n generalizing lam with
  | zero =>
    have hlam0 : lam = 0 := by
      have hsum : ∑ i : Fin k, lam i = 0 := (Finset.mem_filter.mp hlam).2.1
      ext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum)
    subst hlam0
    have hbc : ballotCount 0 k 0 = 1 := by
      classical
      dsimp [ballotCount]
      have hfilt : Finset.univ.filter (fun w : Fin 0 → Fin k => IsBallot w ∧ letterCount w = 0) =
          {Fin.elim0} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext t; exact t.elim0
        · rintro rfl; refine ⟨fun m hm i j _ => by simp, ?_⟩; ext i; simp [letterCount]
      rw [hfilt, Finset.card_singleton]
    rw [hbc, Nat.cast_one, Nat.factorial_zero, Nat.cast_one, one_mul]
    simp only [Pi.zero_apply, zero_add]
    rw [shifted_descVandermonde_zero, div_self]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  | succ n ih =>
    have hsum_lam : ∑ i : Fin k, lam i = n + 1 := (Finset.mem_filter.mp hlam).2.1
    have hanti_lam : Antitone lam := (Finset.mem_filter.mp hlam).2.2
    -- Recurrence: partition ballot words of length n+1 by their last letter r = w (Fin.last n)
    let goodLast (r : Fin k) : Prop := 0 < lam r ∧ ∀ j : Fin k, r < j → lam j < lam r
    have hrec_nat : ballotCount (n + 1) k lam =
        ∑ r : Fin k, if goodLast r then ballotCount n k (Function.update lam r (lam r - 1)) else 0 := by
      classical
      dsimp [ballotCount]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (n + 1) → Fin k => w (Fin.last n))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hgr : goodLast r
      · rw [if_pos hgr]
        -- Bijection: w ↦ w ∘ Fin.castSucc
        refine Finset.card_bij (fun w _ => fun t : Fin n => w t.castSucc) ?_ ?_ ?_
        · intro w hw
          have hw' := Finset.mem_filter.mp hw
          have ⟨hbw, hcw⟩ := (Finset.mem_filter.mp hw'.1).2
          have hlast : w (Fin.last n) = r := hw'.2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro m hm i j hij
            have h := hbw m (by omega) i j hij
            have hfilt_eq : ∀ c : Fin k,
                (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t.castSucc = c)).card =
                (Finset.univ.filter (fun t : Fin (n + 1) => t.val < m ∧ w t = c)).card := by
              intro c
              refine Finset.card_bij (fun t _ => t.castSucc) ?_ ?_ ?_
              · intro t ht; simpa using ht
              · intro a _ b _ h; exact Fin.castSucc_injective n h
              · intro t ht
                have ht' := (Finset.mem_filter.mp ht).2
                have hlt : t.val < n := by omega
                exact ⟨⟨t.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, Fin.ext rfl⟩
            rw [hfilt_eq j, hfilt_eq i]
            exact h
          · ext c
            have hcnt_all : letterCount w c = lam c := congrFun hcw c
            dsimp [letterCount] at hcnt_all ⊢
            have hsplit : (Finset.univ.filter (fun t : Fin (n + 1) => w t = c)).card =
                (Finset.univ.filter (fun t : Fin n => w t.castSucc = c)).card +
                (if r = c then 1 else 0) := by
              have hcard := Fin.sum_univ_castSucc (fun t : Fin (n + 1) => if w t = c then 1 else 0)
              rw [hlast, ← Finset.card_filter, ← Finset.card_filter] at hcard
              exact hcard
            rw [hcnt_all] at hsplit
            by_cases hcr : c = r
            · subst hcr; simp only [↓reduceIte, Function.update_self] at hsplit ⊢; omega
            · simp only [Ne.symm hcr, ↓reduceIte, add_zero, Function.update_of_ne hcr] at hsplit ⊢; omega
        · intro w1 hw1 w2 hw2 heq
          have hlast1 : w1 (Fin.last n) = r := (Finset.mem_filter.mp hw1).2
          have hlast2 : w2 (Fin.last n) = r := (Finset.mem_filter.mp hw2).2
          funext t
          refine Fin.lastCases ?_ ?_ t
          · rw [hlast1, hlast2]
          · intro t'; exact congrFun heq t'
        · intro w' hw'
          have ⟨hbw', hcw'⟩ := (Finset.mem_filter.mp hw').2
          let ws : Fin (n + 1) → Fin k := Fin.snoc (α := fun _ => Fin k) w' r
          refine ⟨ws, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, by simp [ws]⟩
            · intro m hm i j hij
              by_cases hmn : m ≤ n
              · have h := hbw' m hmn i j hij
                have hfilt_eq : ∀ c : Fin k,
                    (Finset.univ.filter (fun t : Fin (n + 1) => t.val < m ∧ ws t = c)).card =
                    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w' t = c)).card := by
                  intro c
                  refine Finset.card_bij (fun t ht => ⟨t.val, by have := (Finset.mem_filter.mp ht).2.1; omega⟩) ?_ ?_ ?_
                  · intro t ht
                    have ht' := (Finset.mem_filter.mp ht).2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.1, ?_⟩
                    have hlt : t.val < n := by omega
                    have hteq : t = Fin.castSucc ⟨t.val, hlt⟩ := Fin.ext rfl
                    have ht2 : ws (Fin.castSucc ⟨t.val, hlt⟩) = c := hteq ▸ ht'.2
                    dsimp only [ws] at ht2
                    rwa [Fin.snoc_castSucc] at ht2
                  · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
                  · intro t ht
                    have ht' := (Finset.mem_filter.mp ht).2
                    exact ⟨t.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.1, by simpa [ws] using ht'.2⟩, Fin.ext rfl⟩
                rw [hfilt_eq j, hfilt_eq i]
                exact h
              · have hmeq : m = n + 1 := by omega
                subst hmeq
                have hfull : ∀ c : Fin k,
                    (Finset.univ.filter (fun t : Fin (n + 1) => t.val < n + 1 ∧ ws t = c)).card = lam c := by
                  intro c
                  have hsplit : (Finset.univ.filter (fun t : Fin (n + 1) => ws t = c)).card =
                      (Finset.univ.filter (fun t : Fin n => w' t = c)).card + (if r = c then 1 else 0) := by
                    have hcard := Fin.sum_univ_castSucc (fun t : Fin (n + 1) => if ws t = c then 1 else 0)
                    simp only [ws, Fin.snoc_castSucc, Fin.snoc_last] at hcard
                    rw [← Finset.card_filter, ← Finset.card_filter] at hcard
                    exact hcard
                  have hc' : (Finset.univ.filter (fun t : Fin n => w' t = c)).card =
                      Function.update lam r (lam r - 1) c := congrFun hcw' c
                  simp only [Fin.isLt, true_and, hsplit, hc']
                  by_cases hcr : c = r
                  · subst hcr; simp only [Function.update_self, ↓reduceIte]; have := hgr.1; omega
                  · simp [Function.update_of_ne hcr, Ne.symm hcr]
                rw [hfull j, hfull i]
                exact hanti_lam hij
            · ext c
              dsimp [letterCount]
              have hsplit : (Finset.univ.filter (fun t : Fin (n + 1) => ws t = c)).card =
                  (Finset.univ.filter (fun t : Fin n => w' t = c)).card + (if r = c then 1 else 0) := by
                have hcard := Fin.sum_univ_castSucc (fun t : Fin (n + 1) => if ws t = c then 1 else 0)
                simp only [ws, Fin.snoc_castSucc, Fin.snoc_last] at hcard
                rw [← Finset.card_filter, ← Finset.card_filter] at hcard
                exact hcard
              have hc' : (Finset.univ.filter (fun t : Fin n => w' t = c)).card =
                  Function.update lam r (lam r - 1) c := congrFun hcw' c
              rw [hsplit, hc']
              by_cases hcr : c = r
              · subst hcr; simp only [Function.update_self, ↓reduceIte]; have := hgr.1; omega
              · simp [Function.update_of_ne hcr, Ne.symm hcr]
          · funext t; simp [ws]
      · rw [if_neg hgr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hlast
        have ⟨hbw, hcw⟩ := (Finset.mem_filter.mp hw).2
        apply hgr
        have hpos : 0 < lam r := by
          rw [← congrFun hcw r]
          dsimp [letterCount]
          exact Finset.card_pos.mpr ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
        refine ⟨hpos, fun j hrj => ?_⟩
        -- Look at prefix of length n: count of j <= count of r, while count of r increased at last step!
        have hpref := hbw n (by omega) r j (le_of_lt hrj)
        have hsplit_r : (Finset.univ.filter (fun t : Fin (n + 1) => t.val < n ∧ w t = r)).card + 1 = lam r := by
          have hc := congrFun hcw r
          dsimp [letterCount] at hc
          rw [← hc]
          have hcard := Fin.sum_univ_castSucc (fun t : Fin (n + 1) => if w t = r then 1 else 0)
          rw [hlast, if_pos rfl] at hcard
          have hfilt : (Finset.univ.filter (fun t : Fin (n + 1) => t.val < n ∧ w t = r)).card =
              ∑ t : Fin n, if w t.castSucc = r then 1 else 0 := by
            rw [← Finset.card_filter]
            refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2.1⟩) ?_ ?_ ?_
            · intro t ht; simpa using (Finset.mem_filter.mp ht).2.2
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
            · intro t ht; exact ⟨t.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt, (Finset.mem_filter.mp ht).2⟩, Fin.ext rfl⟩
          rw [hfilt, ← hcard, Finset.card_filter]
        have hsplit_j : (Finset.univ.filter (fun t : Fin (n + 1) => t.val < n ∧ w t = j)).card = lam j := by
          have hc := congrFun hcw j
          dsimp [letterCount] at hc
          rw [← hc]
          have hne : r ≠ j := ne_of_lt hrj
          have hcard := Fin.sum_univ_castSucc (fun t : Fin (n + 1) => if w t = j then 1 else 0)
          rw [hlast, if_neg hne, add_zero] at hcard
          have hfilt : (Finset.univ.filter (fun t : Fin (n + 1) => t.val < n ∧ w t = j)).card =
              ∑ t : Fin n, if w t.castSucc = j then 1 else 0 := by
            rw [← Finset.card_filter]
            refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2.1⟩) ?_ ?_ ?_
            · intro t ht; simpa using (Finset.mem_filter.mp ht).2.2
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
            · intro t ht; exact ⟨t.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt, (Finset.mem_filter.mp ht).2⟩, Fin.ext rfl⟩
          rw [hfilt, ← hcard, Finset.card_filter]
        omega
    -- Now cast hrec_nat to ℝ and apply IH + sum_mul_descVandermonde_sub_single!
    let x : Fin k → ℝ := fun i => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)
    have hterm : ∀ r : Fin k,
        (if goodLast r then (ballotCount n k (Function.update lam r (lam r - 1)) : ℝ) else 0) =
        (n.factorial : ℝ) / (∏ i : Fin k, (((lam i + (k - 1 - i.val)).factorial : ℕ) : ℝ)) *
          (x r * descVandermonde (Function.update x r (x r - 1))) := by
      intro r
      by_cases hgr : goodLast r
      · rw [if_pos hgr]
        let lam' := Function.update lam r (lam r - 1)
        have hlam'_mem : lam' ∈ validShapes n k := by
          rw [validShapes, Finset.mem_filter]
          have hsum' : ∑ i : Fin k, lam' i = n := by
            have h1 := Finset.add_sum_erase (s := Finset.univ) (f := lam') (Finset.mem_univ r)
            have h2 := Finset.add_sum_erase (s := Finset.univ) (f := lam) (Finset.mem_univ r)
            have heq : ∑ i ∈ Finset.univ.erase r, lam' i = ∑ i ∈ Finset.univ.erase r, lam i :=
              Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
            have hpos := hgr.1
            have hr_eq : lam' r = lam r - 1 := Function.update_self r _ lam
            rw [hr_eq, heq] at h1
            omega
          refine ⟨?_, hsum', ?_⟩
          · rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
            have hle : lam' i ≤ ∑ j : Fin k, lam' j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          · intro i j hij
            dsimp [lam']
            by_cases hir : i = r <;> by_cases hjr : j = r
            · subst hir hjr; simp
            · subst hir
              rw [Function.update_self, Function.update_of_ne hjr]
              have hlt := hgr.2 j (lt_of_le_of_ne hij (Ne.symm hjr))
              omega
            · subst hjr
              rw [Function.update_of_ne hir, Function.update_self]
              have := hanti_lam hij; omega
            · rw [Function.update_of_ne hir, Function.update_of_ne hjr]
              exact hanti_lam hij
        rw [ih lam' hlam'_mem]
        have hx'_eq : (fun i : Fin k => ((lam' i + (k - 1 - i.val) : ℕ) : ℝ)) =
            Function.update x r (x r - 1) := by
          ext i
          by_cases hir : i = r
          · subst hir
            simp only [lam', x, Function.update_self]
            have hpos := hgr.1
            have : lam i - 1 + (k - 1 - i.val) = (lam i + (k - 1 - i.val)) - 1 := by omega
            rw [this, Nat.cast_sub (by omega), Nat.cast_one]
          · simp [lam', x, Function.update_of_ne hir]
        rw [hx'_eq]
        have hprod_eq : (∏ i : Fin k, (((lam i + (k - 1 - i.val)).factorial : ℕ) : ℝ)) =
            x r * (∏ i : Fin k, (((lam' i + (k - 1 - i.val)).factorial : ℕ) : ℝ)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ r), ← mul_assoc]
          congr 1
          · have hpos := hgr.1
            have hsucc : lam r + (k - 1 - r.val) = (lam' r + (k - 1 - r.val)) + 1 := by
              simp only [lam', Function.update_self]; omega
            conv_lhs => rw [hsucc, Nat.factorial_succ, Nat.cast_mul, ← hsucc]
          · refine Finset.prod_congr rfl fun i hi => ?_
            simp [lam', Function.update_of_ne (Finset.mem_erase.mp hi).1]
        have hden_ne : (∏ i : Fin k, (((lam' i + (k - 1 - i.val)).factorial : ℕ) : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hxr_ne : x r ≠ 0 := by
          dsimp [x]; have := hgr.1; positivity
        rw [hprod_eq]
        field_simp
      · rw [if_neg hgr]
        suffices hzero : x r * descVandermonde (Function.update x r (x r - 1)) = 0 by
          rw [hzero, mul_zero]
        by_cases hpos : 0 < lam r
        · -- Then ∃ j > r with lam j = lam r, hence r.val + 1 < k and lam (r + 1) = lam r
          have hex : ∃ j : Fin k, r < j ∧ ¬ (lam j < lam r) := by
            by_contra hall; push Not at hall; exact hgr ⟨hpos, hall⟩
          obtain ⟨j, hrj, hjge⟩ := hex
          have hr1_lt : r.val + 1 < k := by have := j.isLt; have : r.val < j.val := hrj; omega
          let r1 : Fin k := ⟨r.val + 1, hr1_lt⟩
          have hr1_eq : lam r1 = lam r := by
            have h1 : lam r1 ≤ lam r := hanti_lam (show r ≤ r1 by show r.val ≤ r.val + 1; omega)
            have h2 : lam j ≤ lam r1 := hanti_lam (show r1 ≤ j by show r.val + 1 ≤ j.val; exact hrj)
            omega
          have hdv0 : descVandermonde (Function.update x r (x r - 1)) = 0 := by
            dsimp [descVandermonde]
            refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
            refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ r1, by show r.val < r.val + 1; omega⟩) ?_
            have hne : r1 ≠ r := fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega
            rw [Function.update_self, Function.update_of_ne hne]
            dsimp [x, r1]
            rw [hr1_eq]
            have hsub : k - 1 - r.val = (k - 1 - (r.val + 1)) + 1 := by omega
            rw [hsub]; push_cast; ring
          rw [hdv0, mul_zero]
        · have hlam_r0 : lam r = 0 := by omega
          by_cases hr1_lt : r.val + 1 < k
          · let r1 : Fin k := ⟨r.val + 1, hr1_lt⟩
            have hr1_eq : lam r1 = 0 :=
              Nat.eq_zero_of_le_zero ((hanti_lam (show r ≤ r1 by show r.val ≤ r.val + 1; omega)).trans_eq hlam_r0)
            have hdv0 : descVandermonde (Function.update x r (x r - 1)) = 0 := by
              dsimp [descVandermonde]
              refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
              refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ r1, by show r.val < r.val + 1; omega⟩) ?_
              have hne : r1 ≠ r := fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega
              rw [Function.update_self, Function.update_of_ne hne]
              dsimp [x, r1]
              rw [hlam_r0, hr1_eq]
              have hsub : k - 1 - r.val = (k - 1 - (r.val + 1)) + 1 := by omega
              rw [hsub]; push_cast; ring
            rw [hdv0, mul_zero]
          · -- r is the last index, so k - 1 - r.val = 0 and lam r = 0, hence x r = 0!
            have hxr0 : x r = 0 := by
              dsimp [x]; rw [hlam_r0, show k - 1 - r.val = 0 by omega]; simp
            rw [hxr0, zero_mul]
    have hrec_real : (ballotCount (n + 1) k lam : ℝ) =
        ∑ r : Fin k, if goodLast r then (ballotCount n k (Function.update lam r (lam r - 1)) : ℝ) else 0 := by
      rw [hrec_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [hrec_real]
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_mul_descVandermonde_sub_single x]
    -- Compute ∑ r, x r = (n + 1) + k*(k-1)/2
    have hsum_x : ∑ r : Fin k, x r = (n + 1 : ℝ) + ((k * (k - 1) / 2 : ℕ) : ℝ) := by
      dsimp [x]
      simp only [Nat.cast_add]
      rw [Finset.sum_add_distrib, ← Nat.cast_sum, hsum_lam, ← Nat.cast_sum]
      congr 1
      · push_cast; rfl
      · congr 1
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [Fin.sum_univ_eq_sum_range (fun m => k - m)]
          have := Finset.sum_range_reflect (fun m => m) (k + 1)
          simpa [Finset.sum_range_id] using this
    rw [hsum_x, add_sub_cancel_right, Nat.factorial_succ, Nat.cast_mul]
    dsimp [x]; push_cast; ring

-- Immediate cases k = 0 and k = 1!
private lemma main_k_zero :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (A n 0 : ℝ))
      (fun n : ℕ => (0 : ℝ) ^ n / Real.pi ^ ((0 : ℝ) / 2) *
        (((0 : ℝ) / (n : ℝ)) ^ ((0 : ℝ) * ((0 : ℝ) - 1) / 4)) *
        ∏ j ∈ Finset.Icc (1 : ℕ) 0, Real.Gamma ((j : ℝ) / 2)) := by
  refine Filter.EventuallyEq.isEquivalent ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hA0 : A n 0 = 0 := by
    dsimp [A]
    have hemp : {w : Fin n → Fin 0 | ∀ m ≤ n, ∀ i j : Fin 0, i ≤ j →
        (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
        (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card} = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun _ => (w ⟨0, by omega⟩).elim0
    rw [hemp, Set.ncard_empty]
  rw [hA0, Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_div, zero_mul, zero_mul]

private lemma main_k_one :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (A n 1 : ℝ))
      (fun n : ℕ => (1 : ℝ) ^ n / Real.pi ^ ((1 : ℝ) / 2) *
        (((1 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) * ((1 : ℝ) - 1) / 4)) *
        ∏ j ∈ Finset.Icc (1 : ℕ) 1, Real.Gamma ((j : ℝ) / 2)) := by
  refine Filter.EventuallyEq.isEquivalent ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hA1 : A n 1 = 1 := by
    dsimp [A]
    have hsing : {w : Fin n → Fin 1 | ∀ m ≤ n, ∀ i j : Fin 1, i ≤ j →
        (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
        (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card} = {fun _ => 0} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro _; funext t; exact Subsingleton.elim _ _
      · rintro rfl m _ i j _; rw [Subsingleton.elim j i]
    rw [hsing, Set.ncard_singleton]
  rw [hA1, Nat.cast_one, one_pow, sub_self, mul_zero, zero_div, Real.rpow_zero, mul_one]
  simp only [Finset.Icc_self, Finset.prod_singleton, Nat.cast_one]
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

end SYTFormula

-- ============================================================================
-- Section 2: Beta = 1 Mehta integral via Hermite polynomials & de Bruijn
-- ============================================================================

section MehtaIntegral

-- 2.1: Monic physicist Hermite polynomials Htilde_n(x) = 2^{-n} H_n(x)
private noncomputable def hermP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * hermP (n + 1) - Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) * hermP n

private lemma hermP_monic_and_deg : ∀ n : ℕ, (hermP n).Monic ∧ (hermP n).natDegree = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | 1 => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | n + 2 =>
      obtain ⟨hm1, hd1⟩ := ih (n + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih n (by omega)
      have hterm1_m : (Polynomial.X * hermP (n + 1)).Monic := Polynomial.monic_X.mul hm1
      have hterm1_d : (Polynomial.X * hermP (n + 1)).natDegree = n + 2 := by
        rw [Polynomial.monic_X.natDegree_mul hm1, Polynomial.natDegree_X, hd1]; omega
      have hterm2_lt : (Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) * hermP n).degree <
          (Polynomial.X * hermP (n + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hterm1_m.ne_zero, hterm1_d]
        calc (Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) * hermP n).degree
            ≤ (Polynomial.C (((n + 1 : ℕ) : ℝ) / 2)).degree + (hermP n).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (n : WithBot ℕ) := by
              gcongr
              · exact Polynomial.degree_C_le
              · rw [Polynomial.degree_eq_natDegree hm0.ne_zero, hd0]
          _ < ((n + 2 : ℕ) : WithBot ℕ) := by rw [zero_add]; exact_mod_cast (by omega : n < n + 2)
      rw [hermP]
      have hm : (Polynomial.X * hermP (n + 1) - Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) * hermP n).Monic :=
        hterm1_m.sub_of_left hterm2_lt
      have hd : (Polynomial.X * hermP (n + 1) - Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) * hermP n).natDegree = n + 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact hterm1_d
        · rw [hterm1_d]
          calc (Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) * hermP n).natDegree
              ≤ (Polynomial.C (((n + 1 : ℕ) : ℝ) / 2)).natDegree + (hermP n).natDegree := Polynomial.natDegree_mul_le
            _ = n := by simp [hd0]
            _ < n + 2 := by omega
      exact ⟨hm, hd⟩

private lemma hermP_monic (n : ℕ) : (hermP n).Monic := (hermP_monic_and_deg n).1
private lemma hermP_natDegree (n : ℕ) : (hermP n).natDegree = n := (hermP_monic_and_deg n).2

private lemma hermP_eval_neg (n : ℕ) (x : ℝ) :
    (hermP n).eval (-x) = (-1 : ℝ) ^ n * (hermP n).eval x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hermP]
    | 1 => simp [hermP]
    | n + 2 =>
      simp only [hermP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      ring

private lemma hermP_derivative (n : ℕ) :
    (hermP (n + 1)).derivative = Polynomial.C ((n + 1 : ℕ) : ℝ) * hermP n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hermP]
    | 1 =>
      simp only [hermP, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, Polynomial.derivative_C, zero_mul, zero_add, sub_zero, Polynomial.derivative_one,
        mul_zero]
      rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    | n + 2 =>
      change (Polynomial.X * hermP (n + 2) -
        Polynomial.C (((n + 2 : ℕ) : ℝ) / 2) * hermP (n + 1)).derivative =
        Polynomial.C ((n + 3 : ℕ) : ℝ) * hermP (n + 2)
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, Polynomial.derivative_C, zero_mul, zero_add,
        ih (n + 1) (by omega), ih n (by omega)]
      have hrec : hermP (n + 2) = Polynomial.X * hermP (n + 1) -
          Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) * hermP n := rfl
      have hmul : Polynomial.X * (Polynomial.C ((n + 2 : ℕ) : ℝ) * hermP (n + 1)) -
          Polynomial.C (((n + 2 : ℕ) : ℝ) / 2) * (Polynomial.C ((n + 1 : ℕ) : ℝ) * hermP n) =
          Polynomial.C ((n + 2 : ℕ) : ℝ) * hermP (n + 2) := by
        rw [hrec, mul_sub]
        congr 1
        · ring
        · rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
          congr 2; ring
      rw [add_sub_assoc, hmul]
      have h3 : Polynomial.C ((n + 3 : ℕ) : ℝ) = 1 + Polynomial.C ((n + 2 : ℕ) : ℝ) := by
        rw [← Polynomial.C_1, ← Polynomial.C_add]; congr 1; push_cast; ring
      rw [h3, add_mul, one_mul]

private lemma hermP_recurrence (n : ℕ) (x : ℝ) :
    (hermP (n + 1)).eval x = x * (hermP n).eval x - ((n : ℝ) / 2) * (hermP (n - 1)).eval x := by
  cases n with
  | zero => simp [hermP]
  | succ n =>
    simp [hermP]

-- 2.2: Integrability and decay of poly(x) * exp(-a * x^2)
private lemma tendsto_poly_mul_exp_atTop (P : Polynomial ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => P.eval x * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add, add_mul] using hp.add hq
  | monomial n c =>
    have hpow : Tendsto (fun x : ℝ => x ^ n * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
      have h1 := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha (n : ℝ)
      have h2 := h1.tendsto_div_nhds_zero
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
      have h3 : Tendsto (fun x : ℝ => (x ^ (n : ℝ) * Real.exp (-a * x ^ 2)) / Real.exp (-(1 / 2 : ℝ) * x) *
          Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 (0 * 0)) := h2.mul hexp0
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_mul_cancel₀ _ (Real.exp_ne_zero _), Real.rpow_natCast]
    have hc := hpow.const_mul c
    rw [mul_zero] at hc
    simpa [Polynomial.eval_monomial, mul_assoc] using hc

private lemma tendsto_poly_mul_exp_atBot (P : Polynomial ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => P.eval x * Real.exp (-a * x ^ 2)) atBot (𝓝 0) := by
  let Q : Polynomial ℝ := P.comp (-Polynomial.X)
  have htop := tendsto_poly_mul_exp_atTop Q ha
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun x => ?_
  simp [Q, Polynomial.eval_comp]

private lemma integrable_abs_pow_mul_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) := by
  have hs : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-a * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq ha hs
  have hm : Integrable (fun x : ℝ => (-x) ^ (n : ℝ) * Real.exp (-a * x ^ 2)) := by
    have hcomp := hp.comp_neg
    simpa [neg_sq] using hcomp
  refine (hp.norm.add hm.norm).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · have h1 : |x| ^ n * Real.exp (-a * x ^ 2) = ‖x ^ (n : ℝ) * Real.exp (-a * x ^ 2)‖ := by
      rw [abs_of_nonneg hx, Real.norm_eq_abs, abs_mul, Real.rpow_natCast,
        abs_of_nonneg (pow_nonneg hx n), abs_of_pos (Real.exp_pos _)]
    rw [h1]
    linarith [norm_nonneg ((-x) ^ (n : ℝ) * Real.exp (-a * x ^ 2))]
  · have hnx : 0 ≤ -x := by linarith
    have h1 : |x| ^ n * Real.exp (-a * x ^ 2) = ‖(-x) ^ (n : ℝ) * Real.exp (-a * x ^ 2)‖ := by
      rw [abs_of_nonpos hx, Real.norm_eq_abs, abs_mul, Real.rpow_natCast,
        abs_of_nonneg (pow_nonneg hnx n), abs_of_pos (Real.exp_pos _)]
    rw [h1]
    linarith [norm_nonneg (x ^ (n : ℝ) * Real.exp (-a * x ^ 2))]

private lemma integrable_poly_mul_exp (P : Polynomial ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => P.eval x * Real.exp (-a * x ^ 2)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ => (p + q).eval x * Real.exp (-a * x ^ 2)) =
        fun x => p.eval x * Real.exp (-a * x ^ 2) + q.eval x * Real.exp (-a * x ^ 2) := by
      funext x; simp [Polynomial.eval_add, add_mul]
    rw [heq]
    exact hp.add hq
  | monomial n c =>
    have hpow : Integrable (fun x : ℝ => x ^ n * Real.exp (-a * x ^ 2)) := by
      refine (integrable_abs_pow_mul_exp n ha).mono' (by fun_prop) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have heq : (fun x : ℝ => (Polynomial.monomial n c).eval x * Real.exp (-a * x ^ 2)) =
        fun x => c * (x ^ n * Real.exp (-a * x ^ 2)) := by
      funext x; simp [Polynomial.eval_monomial, mul_assoc]
    rw [heq]
    exact hpow.const_mul c

-- 1D integration by parts for poly * exp(-a * x^2) over ℝ
private lemma integral_deriv_poly_mul_exp_eq_zero (P : Polynomial ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, (P.derivative.eval x - 2 * a * x * P.eval x) * Real.exp (-a * x ^ 2) = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => P.eval t * Real.exp (-a * t ^ 2))
      ((P.derivative.eval x - 2 * a * x * P.eval x) * Real.exp (-a * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => P.eval t) (P.derivative.eval x) x := P.hasDerivAt x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        (Real.exp (-a * x ^ 2) * (-a * (2 * x))) x := by
      have hsq : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-a * (2 * x)) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul (-a)
      exact hsq.exp
    have h12 := h1.mul h2
    have hval : P.derivative.eval x * Real.exp (-a * x ^ 2) +
        P.eval x * (Real.exp (-a * x ^ 2) * (-a * (2 * x))) =
        (P.derivative.eval x - 2 * a * x * P.eval x) * Real.exp (-a * x ^ 2) := by ring
    rwa [hval] at h12
  have hint : Integrable (fun x : ℝ => (P.derivative.eval x - 2 * a * x * P.eval x) * Real.exp (-a * x ^ 2)) := by
    let R : Polynomial ℝ := P.derivative - Polynomial.C (2 * a) * Polynomial.X * P
    have heq : (fun x : ℝ => (P.derivative.eval x - 2 * a * x * P.eval x) * Real.exp (-a * x ^ 2)) =
        (fun x : ℝ => R.eval x * Real.exp (-a * x ^ 2)) := by
      ext x; simp [R]
    rw [heq]
    exact integrable_poly_mul_exp R ha
  have hlim := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint
    (tendsto_poly_mul_exp_atBot P ha) (tendsto_poly_mul_exp_atTop P ha)
  simpa using hlim

-- Hermite orthogonality and L^2 norm w.r.t. exp(-x^2)!
private lemma integral_hermP_mul_poly_exp (r : ℕ) (Q : Polynomial ℝ) :
    ∫ x : ℝ, (hermP r).eval x * Q.eval x * Real.exp (-x ^ 2) =
      (1 / 2 : ℝ) ^ r * ∫ x : ℝ, (Polynomial.derivative^[r] Q).eval x * Real.exp (-x ^ 2) := by
  induction r generalizing Q with
  | zero => simp [hermP]
  | succ r ih =>
    have hibp := integral_deriv_poly_mul_exp_eq_zero (hermP r * Q) (a := 1) zero_lt_one
    have hstep : ∀ x : ℝ,
        ((hermP r * Q).derivative.eval x - 2 * 1 * x * (hermP r * Q).eval x) * Real.exp (-1 * x ^ 2) =
        (-2) * ((hermP (r + 1)).eval x * Q.eval x * Real.exp (-x ^ 2)) +
        ((hermP r).eval x * Q.derivative.eval x * Real.exp (-x ^ 2)) := by
      intro x
      rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_mul]
      have hhd : (hermP r).derivative.eval x - 2 * x * (hermP r).eval x = -2 * (hermP (r + 1)).eval x := by
        cases r with
        | zero => simp [hermP]
        | succ r =>
          have hrec := hermP_recurrence (r + 1) x
          simp only [Nat.add_sub_cancel] at hrec
          rw [hermP_derivative, Polynomial.eval_mul, Polynomial.eval_C, hrec]
          push_cast
          ring
      have : ((hermP r).derivative.eval x * Q.eval x + (hermP r).eval x * Q.derivative.eval x -
          2 * 1 * x * ((hermP r).eval x * Q.eval x)) =
          ((hermP r).derivative.eval x - 2 * x * (hermP r).eval x) * Q.eval x +
          (hermP r).eval x * Q.derivative.eval x := by ring
      rw [this, hhd]
      simp only [neg_mul, one_mul]
      ring
    simp_rw [hstep] at hibp
    have hint1 : Integrable (fun x : ℝ => (-2) * ((hermP (r + 1)).eval x * Q.eval x * Real.exp (-x ^ 2))) := by
      have := integrable_poly_mul_exp (hermP (r + 1) * Q) (a := 1) zero_lt_one
      simpa [Polynomial.eval_mul] using this.const_mul (-2)
    have hint2 : Integrable (fun x : ℝ => (hermP r).eval x * Q.derivative.eval x * Real.exp (-x ^ 2)) := by
      have := integrable_poly_mul_exp (hermP r * Q.derivative) (a := 1) zero_lt_one
      simpa [Polynomial.eval_mul] using this
    rw [integral_add hint1 hint2, integral_const_mul] at hibp
    have heq : ∫ x : ℝ, (hermP (r + 1)).eval x * Q.eval x * Real.exp (-x ^ 2) =
        (1 / 2 : ℝ) * ∫ x : ℝ, (hermP r).eval x * Q.derivative.eval x * Real.exp (-x ^ 2) := by
      linarith
    rw [heq, ih Q.derivative, ← mul_assoc, ← pow_succ', Function.iterate_succ_apply]

private lemma derivative_iter_hermP (r : ℕ) :
    Polynomial.derivative^[r] (hermP r) = Polynomial.C (r.factorial : ℝ) := by
  have hcmul : ∀ (k : ℕ) (c : ℝ) (P : Polynomial ℝ),
      Polynomial.derivative^[k] (Polynomial.C c * P) = Polynomial.C c * Polynomial.derivative^[k] P := by
    intro k c P
    induction k generalizing P with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Polynomial.derivative_C_mul, ih]
      rfl
  induction r with
  | zero => simp [hermP]
  | succ r ih =>
    rw [Function.iterate_succ_apply, hermP_derivative, hcmul, ih, ← Polynomial.C_mul,
      Nat.factorial_succ, Nat.cast_mul]

private lemma integral_hermP_mul_hermP_exp (r s : ℕ) :
    ∫ x : ℝ, (hermP r).eval x * (hermP s).eval x * Real.exp (-x ^ 2) =
      if r = s then Real.sqrt Real.pi * (r.factorial : ℝ) / (2 : ℝ) ^ r else 0 := by
  have hiter_zero : ∀ (m : ℕ) (P : Polynomial ℝ), P.natDegree < m → Polynomial.derivative^[m] P = 0 := by
    intro m
    induction m with
    | zero => intro P h; omega
    | succ m ih =>
      intro P h
      rw [Function.iterate_succ_apply]
      by_cases hd : P.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C]
        clear ih hd h P
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihm]
      · apply ih
        have := Polynomial.natDegree_derivative_lt hd
        omega
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl, integral_hermP_mul_poly_exp, derivative_iter_hermP]
    simp only [Polynomial.eval_C, integral_const_mul]
    have hg : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg, one_div_pow]
    ring
  · rw [if_neg hrs]
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have hcomm : (fun x : ℝ => (hermP r).eval x * (hermP s).eval x * Real.exp (-x ^ 2)) =
          (fun x : ℝ => (hermP s).eval x * (hermP r).eval x * Real.exp (-x ^ 2)) := by
        ext x; ring
      rw [hcomm, integral_hermP_mul_poly_exp, hiter_zero s (hermP r) (by rw [hermP_natDegree]; exact hlt)]
      simp
    · rw [integral_hermP_mul_poly_exp, hiter_zero r (hermP s) (by rw [hermP_natDegree]; exact hgt)]
      simp

-- Odd integral: c_{2m} = ∫ hermP (2*m) x * exp (-x^2 / 2) = √2 * Γ(m + 1/2)
private lemma integral_hermP_even_half_exp (m : ℕ) :
    ∫ x : ℝ, (hermP (2 * m)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      Real.sqrt 2 * Real.Gamma ((m : ℝ) + 1 / 2) := by
  induction m with
  | zero =>
    simp only [mul_zero, hermP, Polynomial.eval_one, one_mul, Nat.cast_zero, zero_add]
    rw [integral_gaussian (1 / 2 : ℝ), Real.Gamma_one_half_eq]
    have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  | succ m ih =>
    -- Use IBP with a = 1/2 on P = hermP (2*m + 1):
    -- ∫ (hermP (2*m + 1)' - x * hermP (2*m + 1)) * exp(-x^2/2) = 0
    have hibp := integral_deriv_poly_mul_exp_eq_zero (hermP (2 * m + 1)) (a := 1 / 2) (by norm_num)
    have hstep : ∀ x : ℝ,
        ((hermP (2 * m + 1)).derivative.eval x - 2 * (1 / 2 : ℝ) * x * (hermP (2 * m + 1)).eval x) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
        (((m : ℝ) + 1 / 2) * ((hermP (2 * m)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) -
        ((hermP (2 * m + 2)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      intro x
      have hrec := hermP_recurrence (2 * m + 1) x
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub] at hrec
      rw [hermP_derivative, Polynomial.eval_mul, Polynomial.eval_C,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, hrec]
      push_cast; ring
    simp_rw [hstep] at hibp
    have hint1 : Integrable (fun x : ℝ => ((m : ℝ) + 1 / 2) *
        ((hermP (2 * m)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) :=
      (integrable_poly_mul_exp (hermP (2 * m)) (a := 1 / 2) (by norm_num)).const_mul _
    have hint2 : Integrable (fun x : ℝ => (hermP (2 * m + 2)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      integrable_poly_mul_exp (hermP (2 * m + 2)) (a := 1 / 2) (by norm_num)
    rw [integral_sub hint1 hint2, integral_const_mul] at hibp
    have heq : ∫ x : ℝ, (hermP (2 * (m + 1))).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
        ((m : ℝ) + 1 / 2) * ∫ x : ℝ, (hermP (2 * m)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this]; linarith
    rw [heq, ih, Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    ring

-- 2.3: Monic basis polynomials basisPoly j and functions fFun j, FFun j
private noncomputable def basisPoly (j : ℕ) : Polynomial ℝ :=
  if j % 2 = 0 then hermP j
  else Polynomial.X * hermP (j - 1) - (hermP (j - 1)).derivative

private lemma basisPoly_monic_and_deg (j : ℕ) :
    (basisPoly j).Monic ∧ (basisPoly j).natDegree = j := by
  dsimp [basisPoly]
  split_ifs with hev
  · exact hermP_monic_and_deg j
  · have hj1 : 1 ≤ j := by omega
    have hterm1_m : (Polynomial.X * hermP (j - 1)).Monic := Polynomial.monic_X.mul (hermP_monic (j - 1))
    have hterm1_d : (Polynomial.X * hermP (j - 1)).natDegree = j := by
      rw [Polynomial.monic_X.natDegree_mul (hermP_monic (j - 1)), Polynomial.natDegree_X,
        hermP_natDegree]; omega
    have hder_lt : (hermP (j - 1)).derivative.natDegree < j := by
      calc (hermP (j - 1)).derivative.natDegree
          ≤ (hermP (j - 1)).natDegree - 1 := Polynomial.natDegree_derivative_le _
        _ = (j - 1) - 1 := by rw [hermP_natDegree]
        _ < j := by omega
    have hder_deg_lt : (hermP (j - 1)).derivative.degree < (Polynomial.X * hermP (j - 1)).degree := by
      rw [Polynomial.degree_eq_natDegree hterm1_m.ne_zero, hterm1_d]
      by_cases h0 : (hermP (j - 1)).derivative = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe j
      · rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast hder_lt
    exact ⟨hterm1_m.sub_of_left hder_deg_lt,
      by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hterm1_d]; exact hder_lt), hterm1_d]⟩

private noncomputable def fFun (j : ℕ) (x : ℝ) : ℝ :=
  (basisPoly j).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)

private noncomputable def FFun (j : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, fFun j t

private lemma integrable_fFun (j : ℕ) : Integrable (fFun j) :=
  integrable_poly_mul_exp (basisPoly j) (a := 1 / 2) (by norm_num)

private lemma fFun_even_eval_neg (s : ℕ) (x : ℝ) : fFun (2 * s) (-x) = fFun (2 * s) x := by
  dsimp [fFun, basisPoly]
  simp only [Nat.mul_mod_right, ↓reduceIte, hermP_eval_neg, pow_mul, neg_one_sq, one_pow, one_mul,
    neg_sq]

private lemma fFun_odd_eval_neg (s : ℕ) (x : ℝ) : fFun (2 * s + 1) (-x) = -fFun (2 * s + 1) x := by
  dsimp [fFun, basisPoly]
  have hmod : (2 * s + 1) % 2 ≠ 0 := by omega
  simp only [if_neg hmod, Nat.add_sub_cancel, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, neg_sq]
  have h1 : (hermP (2 * s)).eval (-x) = (hermP (2 * s)).eval x := by
    rw [hermP_eval_neg, pow_mul]; norm_num
  have h2 : (hermP (2 * s)).derivative.eval (-x) = -(hermP (2 * s)).derivative.eval x := by
    cases s with
    | zero => simp [hermP]
    | succ s =>
      have heq : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [heq, hermP_derivative, Polynomial.eval_mul, Polynomial.eval_C, hermP_eval_neg, pow_succ,
        pow_mul]
      norm_num
  rw [h1, h2]; ring

private lemma hasDerivAt_neg_fFun_even (s : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -fFun (2 * s) t) (fFun (2 * s + 1) x) x := by
  dsimp [fFun, basisPoly]
  have hmod : (2 * s + 1) % 2 ≠ 0 := by omega
  simp only [Nat.mul_mod_right, ↓reduceIte, if_neg hmod, Nat.add_sub_cancel]
  have h1 : HasDerivAt (fun t : ℝ => (hermP (2 * s)).eval t) ((hermP (2 * s)).derivative.eval x) x :=
    (hermP (2 * s)).hasDerivAt x
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (-(1 / 2 : ℝ) * (2 * x))) x := by
    have hsq : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-(1 / 2 : ℝ) * (2 * x)) x := by
      simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
    exact hsq.exp
  have h12 := (h1.mul h2).neg
  have hval : -((hermP (2 * s)).derivative.eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) +
      (hermP (2 * s)).eval x * (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (-(1 / 2 : ℝ) * (2 * x)))) =
      (Polynomial.X * hermP (2 * s) - (hermP (2 * s)).derivative).eval x *
        Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  rwa [hval] at h12

private lemma FFun_odd_eq (s : ℕ) (x : ℝ) : FFun (2 * s + 1) x = -fFun (2 * s) x := by
  dsimp [FFun]
  have hlim := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun t _ => hasDerivAt_neg_fFun_even s t) (integrable_fFun (2 * s + 1)).integrableOn
    (by
      have hbot := tendsto_poly_mul_exp_atBot (basisPoly (2 * s)) (a := 1 / 2) (by norm_num)
      simpa [fFun] using hbot.neg)
  simpa using hlim

private lemma integral_fFun_odd (s : ℕ) : ∫ x : ℝ, fFun (2 * s + 1) x = 0 := by
  have hlim := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun t => hasDerivAt_neg_fFun_even s t) (integrable_fFun (2 * s + 1))
    (by
      have hbot := tendsto_poly_mul_exp_atBot (basisPoly (2 * s)) (a := 1 / 2) (by norm_num)
      simpa [fFun] using hbot.neg)
    (by
      have htop := tendsto_poly_mul_exp_atTop (basisPoly (2 * s)) (a := 1 / 2) (by norm_num)
      simpa [fFun] using htop.neg)
  simpa using hlim

private lemma FFun_bounded (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |FFun j x| ≤ C := by
  refine ⟨∫ t : ℝ, ‖fFun j t‖, integral_nonneg (fun _ => norm_nonneg _), fun x => ?_⟩
  dsimp [FFun]
  calc |∫ t in Set.Iic x, fFun j t|
      = ‖∫ t in Set.Iic x, fFun j t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Iic x, ‖fFun j t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ‖fFun j t‖ :=
        setIntegral_le_integral (integrable_fFun j).norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)

private lemma integrable_FFun_mul_fFun (a b : ℕ) : Integrable (fun y : ℝ => FFun a y * fFun b y) := by
  obtain ⟨C, _, hC⟩ := FFun_bounded a
  refine ((integrable_fFun b).norm.const_mul C).mono' ?_ ?_
  · have hmeas_F : Continuous (FFun a) := by
      have hcont : ∀ x : ℝ, ContinuousAt (FFun a) x := by
        intro x
        have hdiff : ∀ y : ℝ, FFun a y - FFun a x = ∫ t in x..y, fFun a t := fun y =>
          intervalIntegral.integral_Iic_sub_Iic (integrable_fFun a).integrableOn
            (integrable_fFun a).integrableOn
        have hlim : Tendsto (fun y => ∫ t in x..y, fFun a t) (𝓝 x) (𝓝 0) := by
          have hc := intervalIntegral.continuous_primitive (fun u v => (integrable_fFun a).intervalIntegrable) x
          simpa [intervalIntegral.integral_same] using (hc.continuousAt (x := x)).tendsto
        have hlim' : Tendsto (fun y => FFun a x + ∫ t in x..y, fFun a t) (𝓝 x) (𝓝 (FFun a x + 0)) :=
          tendsto_const_nhds.add hlim
        rw [add_zero] at hlim'
        exact hlim'.congr fun y => by linarith [hdiff y]
      exact continuous_iff_continuousAt.mpr hcont
    exact (hmeas_F.mul (by change Continuous fun y => (basisPoly b).eval y * Real.exp (-(1 / 2 : ℝ) * y ^ 2); fun_prop)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (fFun b y)]
    exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

-- Skew-symmetric pairing A_mat a b = ∫ (FFun a * fFun b - FFun b * fFun a)
private noncomputable def skewPair (a b : ℕ) : ℝ :=
  ∫ y : ℝ, (FFun a y * fFun b y - FFun b y * fFun a y)

private lemma skewPair_antisymm (a b : ℕ) : skewPair a b = -skewPair b a := by
  dsimp [skewPair]
  rw [← integral_neg]
  congr 1; ext y; ring

private lemma skewPair_even_even (r s : ℕ) : skewPair (2 * r) (2 * s) = 0 := by
  have hhalf : ∀ p q : ℕ,
      ∫ y : ℝ, FFun (2 * p) y * fFun (2 * q) y =
        (1 / 2 : ℝ) * (∫ t : ℝ, fFun (2 * p) t) * (∫ t : ℝ, fFun (2 * q) t) := by
    intro p q
    have hF_sym : ∀ y : ℝ, FFun (2 * p) (-y) = (∫ t : ℝ, fFun (2 * p) t) - FFun (2 * p) y := by
      intro y
      dsimp [FFun]
      have hcomp : ∫ t in Set.Iic (-y), fFun (2 * p) t = ∫ t in Set.Ici y, fFun (2 * p) t := by
        have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := Measure.measurePreserving_neg volume
        have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Iic (-y) = Set.Ici y := by
          ext t; simp [MeasurableEquiv.neg]
        have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding (fFun (2 * p)) (Set.Iic (-y))
        rw [hpre] at h1
        rw [← h1]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
        exact fFun_even_eval_neg p t
      rw [hcomp, MeasureTheory.integral_Ici_eq_integral_Ioi]
      have hadd := intervalIntegral.integral_Iic_add_Ioi
        (integrable_fFun (2 * p)).integrableOn (integrable_fFun (2 * p)).integrableOn (b := y)
      linarith
    have hneg : ∫ y : ℝ, FFun (2 * p) y * fFun (2 * q) y =
        ∫ y : ℝ, FFun (2 * p) (-y) * fFun (2 * q) (-y) := by
      have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := Measure.measurePreserving_neg volume
      exact (hmp.integral_comp' (g := fun y => FFun (2 * p) y * fFun (2 * q) y)).symm
    have heq2 : ∫ y : ℝ, FFun (2 * p) (-y) * fFun (2 * q) (-y) =
        (∫ t : ℝ, fFun (2 * p) t) * (∫ t : ℝ, fFun (2 * q) t) -
        ∫ y : ℝ, FFun (2 * p) y * fFun (2 * q) y := by
      simp_rw [hF_sym, fFun_even_eval_neg, sub_mul]
      rw [integral_sub ((integrable_fFun (2 * q)).const_mul _) (integrable_FFun_mul_fFun _ _),
        integral_const_mul]
    linarith
  dsimp [skewPair]
  rw [integral_sub (integrable_FFun_mul_fFun _ _) (integrable_FFun_mul_fFun _ _), hhalf r s, hhalf s r]
  ring

private lemma skewPair_odd_odd (r s : ℕ) : skewPair (2 * r + 1) (2 * s + 1) = 0 := by
  have hodd : ∀ p q : ℕ, ∫ y : ℝ, FFun (2 * p + 1) y * fFun (2 * q + 1) y = 0 := by
    intro p q
    have hneg : ∫ y : ℝ, FFun (2 * p + 1) y * fFun (2 * q + 1) y =
        ∫ y : ℝ, FFun (2 * p + 1) (-y) * fFun (2 * q + 1) (-y) := by
      have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := Measure.measurePreserving_neg volume
      exact (hmp.integral_comp' (g := fun y => FFun (2 * p + 1) y * fFun (2 * q + 1) y)).symm
    have hstep : ∀ y : ℝ, FFun (2 * p + 1) (-y) * fFun (2 * q + 1) (-y) =
        -(FFun (2 * p + 1) y * fFun (2 * q + 1) y) := by
      intro y
      rw [FFun_odd_eq, FFun_odd_eq, fFun_even_eval_neg, fFun_odd_eval_neg]
      ring
    simp_rw [hstep] at hneg
    rw [integral_neg] at hneg
    linarith
  dsimp [skewPair]
  rw [integral_sub (integrable_FFun_mul_fFun _ _) (integrable_FFun_mul_fFun _ _), hodd r s, hodd s r,
    sub_self]

private lemma skewPair_even_odd (r s : ℕ) :
    skewPair (2 * r) (2 * s + 1) =
      if r = s then 2 * Real.sqrt Real.pi * ((2 * s).factorial : ℝ) / (2 : ℝ) ^ (2 * s) else 0 := by
  have hderiv_F : ∀ j x, HasDerivAt (FFun j) (fFun j x) x := by
    intro j x
    have hcont : Continuous (fFun j) := by
      change Continuous fun y => (basisPoly j).eval y * Real.exp (-(1 / 2 : ℝ) * y ^ 2); fun_prop
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((integrable_fFun j).intervalIntegrable (a := (0 : ℝ)) (b := x))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
    have hdiff : ∀ y : ℝ, FFun j y = FFun j 0 + ∫ t in (0 : ℝ)..y, fFun j t := fun y => by
      have hsub := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y)
        (integrable_fFun j).integrableOn (integrable_fFun j).integrableOn
      dsimp [FFun]; linarith
    have h0 := hftc.const_add (FFun j 0)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall hdiff)
  have hprod_deriv : ∀ y : ℝ, HasDerivAt (fun t => FFun (2 * r) t * FFun (2 * s + 1) t)
      (fFun (2 * r) y * FFun (2 * s + 1) y + FFun (2 * r) y * fFun (2 * s + 1) y) y :=
    fun y => (hderiv_F (2 * r) y).mul (hderiv_F (2 * s + 1) y)
  have htend_top : Tendsto (fun t => FFun (2 * r) t * FFun (2 * s + 1) t) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := FFun_bounded (2 * r)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by
      have ht := (tendsto_poly_mul_exp_atTop (basisPoly (2 * s)) (a := 1 / 2) (by norm_num)).norm.const_mul C
      simpa [fFun] using ht)
    rw [FFun_odd_eq, Real.norm_eq_abs, abs_mul, abs_neg]
    have hf_abs : |fFun (2 * s) t| = |(basisPoly (2 * s)).eval t| * Real.exp (-(2⁻¹ * t ^ 2)) := by
      dsimp [fFun]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring_nf
    rw [← hf_abs]
    exact mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _)
  have htend_bot : Tendsto (fun t => FFun (2 * r) t * FFun (2 * s + 1) t) atBot (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := FFun_bounded (2 * r)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by
      have ht := (tendsto_poly_mul_exp_atBot (basisPoly (2 * s)) (a := 1 / 2) (by norm_num)).norm.const_mul C
      simpa [fFun] using ht)
    rw [FFun_odd_eq, Real.norm_eq_abs, abs_mul, abs_neg]
    have hf_abs : |fFun (2 * s) t| = |(basisPoly (2 * s)).eval t| * Real.exp (-(2⁻¹ * t ^ 2)) := by
      dsimp [fFun]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring_nf
    rw [← hf_abs]
    exact mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _)
  have hint_sum : Integrable (fun y => fFun (2 * r) y * FFun (2 * s + 1) y + FFun (2 * r) y * fFun (2 * s + 1) y) := by
    have h1 : Integrable (fun y => fFun (2 * r) y * FFun (2 * s + 1) y) := by
      convert integrable_FFun_mul_fFun (2 * s + 1) (2 * r) using 1
      ext y; ring
    exact h1.add (integrable_FFun_mul_fFun (2 * r) (2 * s + 1))
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hprod_deriv hint_sum htend_bot htend_top
  rw [sub_self, integral_add (by convert integrable_FFun_mul_fFun (2 * s + 1) (2 * r) using 1; ext y; ring)
    (integrable_FFun_mul_fFun (2 * r) (2 * s + 1))] at hibp
  have h1 : ∫ y, FFun (2 * r) y * fFun (2 * s + 1) y = -∫ y, FFun (2 * s + 1) y * fFun (2 * r) y := by
    have hcomm : ∫ y, fFun (2 * r) y * FFun (2 * s + 1) y = ∫ y, FFun (2 * s + 1) y * fFun (2 * r) y := by
      congr 1; ext y; ring
    linarith
  dsimp [skewPair]
  rw [integral_sub (integrable_FFun_mul_fFun _ _) (integrable_FFun_mul_fFun _ _), h1]
  have heq : (-∫ y, FFun (2 * s + 1) y * fFun (2 * r) y) - ∫ y, FFun (2 * s + 1) y * fFun (2 * r) y =
      2 * ∫ y, (hermP (2 * r)).eval y * (hermP (2 * s)).eval y * Real.exp (-y ^ 2) := by
    have hstep : ∀ y : ℝ, FFun (2 * s + 1) y * fFun (2 * r) y =
        -((hermP (2 * r)).eval y * (hermP (2 * s)).eval y * Real.exp (-y ^ 2)) := by
      intro y
      rw [FFun_odd_eq]
      dsimp [fFun, basisPoly]
      simp only [Nat.mul_mod_right, ↓reduceIte]
      have hexp : Real.exp (-(1 / 2 : ℝ) * y ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) = Real.exp (-y ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc -((hermP (2 * s)).eval y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) *
            ((hermP (2 * r)).eval y * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
          = -((hermP (2 * r)).eval y * (hermP (2 * s)).eval y *
              (Real.exp (-(1 / 2 : ℝ) * y ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) := by ring
        _ = -((hermP (2 * r)).eval y * (hermP (2 * s)).eval y * Real.exp (-y ^ 2)) := by rw [hexp]
    simp_rw [hstep, integral_neg]; ring
  rw [heq, integral_hermP_mul_hermP_exp]
  by_cases hrs : r = s
  · subst hrs; rw [if_pos rfl, if_pos rfl]; ring
  · have hne : 2 * r ≠ 2 * s := by omega
    rw [if_neg hne, if_neg hrs, mul_zero]

private lemma skewPair_eq (a b : ℕ) :
    skewPair a b =
      if a % 2 = 0 ∧ b = a + 1 then
        2 * Real.sqrt Real.pi * (a.factorial : ℝ) / (2 : ℝ) ^ a
      else if b % 2 = 0 ∧ a = b + 1 then
        -(2 * Real.sqrt Real.pi * (b.factorial : ℝ) / (2 : ℝ) ^ b)
      else 0 := by
  rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
  rcases Nat.even_or_odd b with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have h1 : ¬ ((r + r) % 2 = 0 ∧ s + s = r + r + 1) := by omega
    have h2 : ¬ ((s + s) % 2 = 0 ∧ r + r = s + s + 1) := by omega
    rw [if_neg h1, if_neg h2, show r + r = 2 * r by omega, show s + s = 2 * s by omega]
    exact skewPair_even_even r s
  · have h1 : ((r + r) % 2 = 0 ∧ 2 * s + 1 = r + r + 1) ↔ r = s := by omega
    have h2 : ¬ ((2 * s + 1) % 2 = 0 ∧ r + r = 2 * s + 1 + 1) := by omega
    rw [show r + r = 2 * r by omega] at h1 ⊢
    rw [skewPair_even_odd r s, if_neg (by omega : ¬ ((2 * s + 1) % 2 = 0 ∧ 2 * r = 2 * s + 1 + 1))]
    by_cases hrs : r = s
    · subst hrs; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg hrs, if_neg (by omega)]
  · rw [skewPair_antisymm, show s + s = 2 * s by omega, skewPair_even_odd s r]
    rw [if_neg (by omega : ¬ ((2 * r + 1) % 2 = 0 ∧ 2 * s = 2 * r + 1 + 1))]
    by_cases hrs : s = r
    · subst hrs; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg hrs, if_neg (by omega), neg_zero]
  · rw [if_neg (by omega), if_neg (by omega)]
    exact skewPair_odd_odd r s

-- 2.4: Combinatorial pairing lemma for the Leibniz sum over S_{2m} and S_{2m+1}!
private def pairEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m × Fin 2 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv i := Fin.ext (by simp; omega)
  right_inv p := Prod.ext
    (Fin.ext (by simp; have := p.2.isLt; omega))
    (Fin.ext (by simp; have := p.2.isLt; omega))

private def blockProdPerm (m : ℕ) (τ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) :
    Equiv.Perm (Fin m × Fin 2) where
  toFun p := (τ p.1, if ε p.1 then ⟨1 - p.2.val, by omega⟩ else p.2)
  invFun q := (τ⁻¹ q.1, if ε (τ⁻¹ q.1) then ⟨1 - q.2.val, by omega⟩ else q.2)
  left_inv := fun ⟨r, b⟩ => by
    apply Prod.ext
    · simp
    · simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      by_cases hε : ε r = true
      · simp only [hε, ↓reduceIte]; apply Fin.ext; simp; have := b.isLt; omega
      · simp [hε]
  right_inv := fun ⟨t, b⟩ => by
    apply Prod.ext
    · simp
    · by_cases hε : ε (τ⁻¹ t) = true
      · simp only [hε, ↓reduceIte]; apply Fin.ext; simp; have := b.isLt; omega
      · have hε' : ¬ ε (Equiv.symm τ t) = true := hε
        simp [hε']

private def blockPerm (m : ℕ) (τ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) :
    Equiv.Perm (Fin (2 * m)) :=
  ((pairEquiv m).trans (blockProdPerm m τ ε)).trans (pairEquiv m).symm

private lemma blockPerm_apply_even (m : ℕ) (τ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) (r : Fin m) :
    blockPerm m τ ε ⟨2 * r.val, by omega⟩ =
      if ε r then ⟨2 * (τ r).val + 1, by omega⟩ else ⟨2 * (τ r).val, by omega⟩ := by
  apply Fin.ext
  dsimp [blockPerm, blockProdPerm, pairEquiv]
  have h1 : (⟨2 * r.val / 2, by omega⟩ : Fin m) = r := Fin.ext (by simp)
  have h2 : (2 * r.val) % 2 = 0 := by omega
  rw [h1]
  by_cases hε : ε r = true <;> simp [hε, h2]

private lemma blockPerm_apply_odd (m : ℕ) (τ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) (r : Fin m) :
    blockPerm m τ ε ⟨2 * r.val + 1, by omega⟩ =
      if ε r then ⟨2 * (τ r).val, by omega⟩ else ⟨2 * (τ r).val + 1, by omega⟩ := by
  apply Fin.ext
  dsimp [blockPerm, blockProdPerm, pairEquiv]
  have h1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by simp; omega)
  have h2 : (2 * r.val + 1) % 2 = 1 := by omega
  rw [h1]
  by_cases hε : ε r = true <;> simp [hε, h2]

private lemma blockProdPerm_sign (m : ℕ) (τ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) :
    (Equiv.Perm.sign (blockProdPerm m τ ε) : ℝ) = ∏ r : Fin m, if ε r then (-1 : ℝ) else 1 := by
  have hfac : blockProdPerm m τ ε = blockProdPerm m τ (fun _ => false) * blockProdPerm m 1 ε := by
    refine Equiv.ext fun ⟨r, b⟩ => ?_
    simp [blockProdPerm]
  rw [hfac, map_mul, Units.val_mul, Int.cast_mul]
  have hsign_τ : ∀ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign (blockProdPerm m τ (fun _ => false)) : ℝ) = 1 := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on with
    | one =>
      have h1 : blockProdPerm m 1 (fun _ => false) = 1 := by
        refine Equiv.ext fun ⟨r, b⟩ => by simp [blockProdPerm]
      rw [h1, map_one]; simp
    | swap_mul f a b hab ih =>
      have hcomp : blockProdPerm m (Equiv.swap a b * f) (fun _ => false) =
          (Equiv.swap (a, (0 : Fin 2)) (b, (0 : Fin 2)) *
           Equiv.swap (a, (1 : Fin 2)) (b, (1 : Fin 2))) *
          blockProdPerm m f (fun _ => false) := by
        refine Equiv.ext fun ⟨r, c⟩ => ?_
        simp only [Equiv.Perm.mul_apply, blockProdPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
        have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
        have hc : c = 0 ∨ c = 1 := by
          have := c.isLt
          by_cases h0 : c.val = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by omega))
        rcases hc with rfl | rfl
        · have hsw1 : ∀ z : Fin m, Equiv.swap (a, (1 : Fin 2)) (b, (1 : Fin 2)) (z, (0 : Fin 2)) = (z, (0 : Fin 2)) :=
            fun z => Equiv.swap_apply_of_ne_of_ne (fun h => h01 (congrArg Prod.snd h))
              (fun h => h01 (congrArg Prod.snd h))
          rw [hsw1]
          by_cases hfa : f r = a
          · rw [hfa, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hfb : f r = b
            · rw [hfb, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hfa hfb,
                Equiv.swap_apply_of_ne_of_ne (fun h => hfa (congrArg Prod.fst h))
                  (fun h => hfb (congrArg Prod.fst h))]
        · have hsw0 : ∀ z : Fin m, Equiv.swap (a, (0 : Fin 2)) (b, (0 : Fin 2)) (z, (1 : Fin 2)) = (z, (1 : Fin 2)) :=
            fun z => Equiv.swap_apply_of_ne_of_ne (fun h => h01.symm (congrArg Prod.snd h))
              (fun h => h01.symm (congrArg Prod.snd h))
          by_cases hfa : f r = a
          · rw [hfa, Equiv.swap_apply_left, Equiv.swap_apply_left, hsw0]
          · by_cases hfb : f r = b
            · rw [hfb, Equiv.swap_apply_right, Equiv.swap_apply_right, hsw0]
            · rw [Equiv.swap_apply_of_ne_of_ne hfa hfb]
              have hsw1 : Equiv.swap (a, (1 : Fin 2)) (b, (1 : Fin 2)) (f r, (1 : Fin 2)) = (f r, (1 : Fin 2)) :=
                Equiv.swap_apply_of_ne_of_ne (fun h => hfa (congrArg Prod.fst h))
                  (fun h => hfb (congrArg Prod.fst h))
              rw [hsw1, hsw0]
      rw [hcomp, map_mul, map_mul,
        Equiv.Perm.sign_swap (by intro h; exact hab (congrArg Prod.fst h)),
        Equiv.Perm.sign_swap (by intro h; exact hab (congrArg Prod.fst h))]
      simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, ih]
      ring
  have hsign_τ' := hsign_τ τ
  have hsign_ε : (Equiv.Perm.sign (blockProdPerm m 1 ε) : ℝ) =
      ∏ r : Fin m, if ε r then (-1 : ℝ) else 1 := by
    have hgen : ∀ (s : Finset (Fin m)) (ε : Fin m → Bool), (∀ r ∉ s, ε r = false) →
        (Equiv.Perm.sign (blockProdPerm m 1 ε) : ℝ) = ∏ r ∈ s, if ε r then (-1 : ℝ) else 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro ε hε
        have heq : ε = fun _ => false := funext fun r => hε r (Finset.notMem_empty r)
        subst heq
        have h1 : blockProdPerm m 1 (fun _ => false) = 1 :=
          Equiv.ext fun ⟨r, b⟩ => by simp [blockProdPerm]
        rw [h1, map_one]; simp
      | insert a s ha ih =>
        intro ε hε
        rw [Finset.prod_insert ha]
        let ε' := Function.update ε a false
        have hε' : ∀ r ∉ s, ε' r = false := by
          intro r hr
          by_cases hra : r = a
          · subst hra; simp [ε']
          · dsimp [ε']; rw [Function.update_of_ne hra]; exact hε r (by simp [hra, hr])
        by_cases hεa : ε a = true
        · rw [if_pos hεa]
          have hsw : blockProdPerm m 1 ε =
              Equiv.swap (a, (0 : Fin 2)) (a, (1 : Fin 2)) * blockProdPerm m 1 ε' := by
            refine Equiv.ext fun ⟨r, c⟩ => ?_
            simp only [Equiv.Perm.mul_apply, blockProdPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
            by_cases hra : r = a
            · subst hra
              simp only [hεa, ε', Function.update_self, Bool.false_eq_true, ↓reduceIte]
              fin_cases c <;> simp
            · simp only [ε', Function.update_of_ne hra]
              rw [Equiv.swap_apply_of_ne_of_ne (by intro h; exact hra (congrArg Prod.fst h))
                (by intro h; exact hra (congrArg Prod.fst h))]
          rw [hsw, map_mul, Equiv.Perm.sign_swap (by
            have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
            exact fun h => h01 (congrArg Prod.snd h))]
          simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
            Int.cast_one, ih ε' hε']
          congr 1
          refine Finset.prod_congr rfl fun r hr => ?_
          have hra : r ≠ a := fun h => ha (h ▸ hr)
          simp [ε', Function.update_of_ne hra]
        · have hεaf : ε a = false := Bool.eq_false_iff.mpr hεa
          rw [if_neg hεa, one_mul]
          have heq : ε = ε' := funext fun r => by
            by_cases hra : r = a
            · subst hra; simp [ε', hεaf]
            · simp [ε', Function.update_of_ne hra]
          rw [heq, ih ε' hε']
    exact hgen Finset.univ ε (fun r hr => absurd (Finset.mem_univ r) hr)
  rw [hsign_τ', one_mul, hsign_ε]

private lemma blockPerm_sign (m : ℕ) (τ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) :
    (Equiv.Perm.sign (blockPerm m τ ε) : ℝ) = ∏ r : Fin m, if ε r then (-1 : ℝ) else 1 := by
  have hconj : Equiv.Perm.sign (blockPerm m τ ε) = Equiv.Perm.sign (blockProdPerm m τ ε) := by
    change Equiv.Perm.sign (Equiv.permCongr (pairEquiv m).symm (blockProdPerm m τ ε)) = _
    exact Equiv.Perm.sign_permCongr (pairEquiv m).symm (blockProdPerm m τ ε)
  rw [hconj]
  exact blockProdPerm_sign m τ ε

private lemma sum_perm_skewPair_even (m : ℕ) (d : Fin m → ℝ)
    (A : Fin (2 * m) → Fin (2 * m) → ℝ)
    (hA : ∀ a b : Fin (2 * m), A a b =
      if h : a.val % 2 = 0 ∧ b.val = a.val + 1 then d ⟨a.val / 2, by omega⟩
      else if h' : b.val % 2 = 0 ∧ a.val = b.val + 1 then -d ⟨b.val / 2, by omega⟩
      else 0) :
    ∑ σ : Equiv.Perm (Fin (2 * m)),
      (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
      (m.factorial : ℝ) * (2 : ℝ) ^ m * ∏ s : Fin m, d s := by
  classical
  let mkPerm : Equiv.Perm (Fin m) × (Fin m → Bool) → Equiv.Perm (Fin (2 * m)) :=
    fun ⟨τ, ε⟩ => blockPerm m τ ε
  have hmk_inj : Function.Injective mkPerm := by
    intro ⟨τ1, ε1⟩ ⟨τ2, ε2⟩ heq
    have hτ : τ1 = τ2 := by
      ext r
      have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 * m)) => (σ ⟨2 * r.val, by omega⟩).val / 2) heq
      dsimp only [mkPerm] at h0
      rw [blockPerm_apply_even, blockPerm_apply_even] at h0
      cases h1 : ε1 r <;> cases h2 : ε2 r <;> simp [h1, h2] at h0 <;> omega
    subst hτ
    have hε : ε1 = ε2 := by
      ext r
      have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 * m)) => (σ ⟨2 * r.val, by omega⟩).val % 2) heq
      dsimp only [mkPerm] at h0
      rw [blockPerm_apply_even, blockPerm_apply_even] at h0
      cases h1 : ε1 r <;> cases h2 : ε2 r <;> simp [h1, h2] at h0 ⊢
    rw [hε]
  have hmk_term : ∀ (τ : Equiv.Perm (Fin m)) (ε : Fin m → Bool),
      (Equiv.Perm.sign (mkPerm (τ, ε)) : ℝ) *
        ∏ r : Fin m, A (mkPerm (τ, ε) ⟨2 * r.val, by omega⟩) (mkPerm (τ, ε) ⟨2 * r.val + 1, by omega⟩) =
      ∏ s : Fin m, d s := by
    intro τ ε
    dsimp only [mkPerm]
    rw [blockPerm_sign, ← Finset.prod_mul_distrib]
    have hprod_eq : ∏ r : Fin m, (if ε r then (-1 : ℝ) else 1) *
        A (blockPerm m τ ε ⟨2 * r.val, by omega⟩) (blockPerm m τ ε ⟨2 * r.val + 1, by omega⟩) =
        ∏ r : Fin m, d (τ r) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [blockPerm_apply_even, blockPerm_apply_odd]
      cases hε : ε r
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [hA, dif_pos (by constructor <;> simp)]
        congr 1; ext; simp
      · simp only [↓reduceIte]
        rw [hA, dif_neg (by simp), dif_pos (by constructor <;> simp)]
        have : (⟨2 * (τ r).val / 2, by omega⟩ : Fin m) = τ r := by ext; simp
        rw [this]; ring
    rw [hprod_eq]
    exact Fintype.prod_equiv τ _ _ fun _ => rfl
  have houtside : ∀ σ : Equiv.Perm (Fin (2 * m)),
      (∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) ≠ 0 →
      ∃ p : Equiv.Perm (Fin m) × (Fin m → Bool), mkPerm p = σ := by
    intro σ hne
    have hall : ∀ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) ≠ 0 :=
      fun r => (Finset.prod_ne_zero_iff.mp hne) r (Finset.mem_univ r)
    have hpair : ∀ r : Fin m,
        ((σ ⟨2 * r.val, by omega⟩).val % 2 = 0 ∧ (σ ⟨2 * r.val + 1, by omega⟩).val = (σ ⟨2 * r.val, by omega⟩).val + 1) ∨
        ((σ ⟨2 * r.val + 1, by omega⟩).val % 2 = 0 ∧ (σ ⟨2 * r.val, by omega⟩).val = (σ ⟨2 * r.val + 1, by omega⟩).val + 1) := by
      intro r
      have h := hall r
      rw [hA] at h
      split_ifs at h with h1 h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd rfl h
    let fτ : Fin m → Fin m := fun r => ⟨(σ ⟨2 * r.val, by omega⟩).val / 2, by omega⟩
    have hfτ_inj : Function.Injective fτ := by
      intro r1 r2 heq
      have hdiv : (σ ⟨2 * r1.val, by omega⟩).val / 2 = (σ ⟨2 * r2.val, by omega⟩).val / 2 :=
        congrArg Fin.val heq
      rcases hpair r1 with ⟨h1e, h1s⟩ | ⟨h1e, h1s⟩ <;>
      rcases hpair r2 with ⟨h2e, h2s⟩ | ⟨h2e, h2s⟩
      · have hval : σ ⟨2 * r1.val, by omega⟩ = σ ⟨2 * r2.val, by omega⟩ := Fin.ext (by omega)
        have hinj := congrArg Fin.val (σ.injective hval); simp at hinj; exact Fin.ext (by omega)
      · have hval : σ ⟨2 * r1.val, by omega⟩ = σ ⟨2 * r2.val + 1, by omega⟩ := Fin.ext (by omega)
        have hinj := congrArg Fin.val (σ.injective hval); simp at hinj; omega
      · have hval : σ ⟨2 * r1.val + 1, by omega⟩ = σ ⟨2 * r2.val, by omega⟩ := Fin.ext (by omega)
        have hinj := congrArg Fin.val (σ.injective hval); simp at hinj; omega
      · have hval : σ ⟨2 * r1.val, by omega⟩ = σ ⟨2 * r2.val, by omega⟩ := Fin.ext (by omega)
        have hinj := congrArg Fin.val (σ.injective hval); simp at hinj; exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
    let ε : Fin m → Bool := fun r => decide ((σ ⟨2 * r.val, by omega⟩).val % 2 ≠ 0)
    refine ⟨(τ, ε), ?_⟩
    refine Equiv.ext fun i => ?_
    let r : Fin m := ⟨i.val / 2, by omega⟩
    rcases hpair r with ⟨he, hs⟩ | ⟨he, hs⟩
    · have hε : ε r = false := by simp [ε, he]
      by_cases hmod : i.val % 2 = 0
      · have hi : i = ⟨2 * r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
        rw [hi]; dsimp only [mkPerm]; rw [blockPerm_apply_even, if_neg (by simp [hε])]
        apply Fin.ext; dsimp [τ, fτ]; omega
      · have hi : i = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
        rw [hi]; dsimp only [mkPerm]; rw [blockPerm_apply_odd, if_neg (by simp [hε])]
        apply Fin.ext; dsimp [τ, fτ]; omega
    · have hε : ε r = true := by simp [ε]; omega
      by_cases hmod : i.val % 2 = 0
      · have hi : i = ⟨2 * r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
        rw [hi]; dsimp only [mkPerm]; rw [blockPerm_apply_even, if_pos hε]
        apply Fin.ext; dsimp [τ, fτ]; omega
      · have hi : i = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
        rw [hi]; dsimp only [mkPerm]; rw [blockPerm_apply_odd, if_pos hε]
        apply Fin.ext; dsimp [τ, fτ]; omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkPerm))]
  · rw [Finset.sum_image (fun a _ b _ h => hmk_inj h)]
    have hconst : ∑ p : Equiv.Perm (Fin m) × (Fin m → Bool),
        (Equiv.Perm.sign (mkPerm p) : ℝ) *
          ∏ r : Fin m, A (mkPerm p ⟨2 * r.val, by omega⟩) (mkPerm p ⟨2 * r.val + 1, by omega⟩) =
        ∑ _p : Equiv.Perm (Fin m) × (Fin m → Bool), ∏ s : Fin m, d s :=
      Finset.sum_congr rfl fun ⟨τ, ε⟩ _ => hmk_term τ ε
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · intro σ _ hnot
    by_contra hne
    have hprod_ne : (∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) ≠ 0 :=
      fun h0 => hne (by rw [h0, mul_zero])
    obtain ⟨p, rfl⟩ := houtside σ hprod_ne
    exact hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)

-- Odd version: S_{2m+1} with last entry c_{σ(2m)} reduces directly to S_{2m} with σ(2m) = 2m!
private lemma sum_perm_skewPair_odd (m : ℕ) (d : Fin m → ℝ) (c : Fin (2 * m + 1) → ℝ)
    (A : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
    (hA : ∀ a b : Fin (2 * m + 1), A a b =
      if h : a.val % 2 = 0 ∧ b.val = a.val + 1 ∧ a.val < 2 * m then d ⟨a.val / 2, by omega⟩
      else if h' : b.val % 2 = 0 ∧ a.val = b.val + 1 ∧ b.val < 2 * m then -d ⟨b.val / 2, by omega⟩
      else 0) :
    ∑ σ : Equiv.Perm (Fin (2 * m + 1)),
      (Equiv.Perm.sign σ : ℝ) * c (σ (Fin.last (2 * m))) *
        ∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
      (m.factorial : ℝ) * (2 : ℝ) ^ m * c (Fin.last (2 * m)) * ∏ s : Fin m, d s := by
  classical
  -- Any surviving σ must have σ(2m) = 2m, because A(a, b) = 0 whenever a = 2m or b = 2m!
  have hfix : ∀ σ : Equiv.Perm (Fin (2 * m + 1)),
      (∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) ≠ 0 →
      σ (Fin.last (2 * m)) = Fin.last (2 * m) := by
    intro σ hne
    by_contra hnot
    -- Then Fin.last (2*m) = σ i for some i < 2*m, hence in pair r = i/2, where A is 0!
    let i := σ⁻¹ (Fin.last (2 * m))
    have hi_ne : i ≠ Fin.last (2 * m) := fun h => hnot (by
      have h1 : σ i = σ (Fin.last (2 * m)) := congrArg σ h
      dsimp only [i] at h1
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1.symm)
    have hi_lt : i.val < 2 * m := by have := i.isLt; have : i.val ≠ 2 * m := fun h => hi_ne (Fin.ext h); omega
    let r : Fin m := ⟨i.val / 2, by omega⟩
    have hA_ne := (Finset.prod_ne_zero_iff.mp hne) r (Finset.mem_univ r)
    by_cases hmod : i.val % 2 = 0
    · have hi_eq : (⟨2 * r.val, by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by dsimp [r]; omega)
      rw [hi_eq] at hA_ne
      dsimp only [i] at hA_ne
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hA] at hA_ne
      simp only [Fin.val_last, lt_self_iff_false, and_false, ↓reduceDIte] at hA_ne
      have h2 : ¬ ((σ ⟨2 * r.val + 1, by omega⟩).val % 2 = 0 ∧
          2 * m = (σ ⟨2 * r.val + 1, by omega⟩).val + 1 ∧ (σ ⟨2 * r.val + 1, by omega⟩).val < 2 * m) := by omega
      rw [dif_neg h2] at hA_ne
      exact hA_ne rfl
    · have hi_eq : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by dsimp [r]; omega)
      rw [hi_eq] at hA_ne
      dsimp only [i] at hA_ne
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hA] at hA_ne
      simp only [Fin.val_last] at hA_ne
      have h1 : ¬ ((σ ⟨2 * r.val, by omega⟩).val % 2 = 0 ∧
          2 * m = (σ ⟨2 * r.val, by omega⟩).val + 1 ∧ (σ ⟨2 * r.val, by omega⟩).val < 2 * m) := by omega
      rw [dif_neg h1, dif_neg (by omega)] at hA_ne
      exact hA_ne rfl
  -- Biject surviving permutations with Equiv.Perm (Fin (2*m)) via Equiv.Perm.decomposeFin!
  let emb : Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * m + 1)) := fun τ =>
    { toFun := fun i => if h : i.val < 2 * m then (τ ⟨i.val, h⟩).castSucc else Fin.last (2 * m)
      invFun := fun i => if h : i.val < 2 * m then (τ⁻¹ ⟨i.val, h⟩).castSucc else Fin.last (2 * m)
      left_inv := fun i => by
        dsimp only
        by_cases h : i.val < 2 * m
        · simp [h, (τ ⟨i.val, h⟩).isLt]
        · have hi : i = Fin.last (2 * m) := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
          rw [dif_neg h, dif_neg (by simp), ← hi]
      right_inv := fun i => by
        dsimp only
        by_cases h : i.val < 2 * m
        · simp [h, (τ⁻¹ ⟨i.val, h⟩).isLt]
        · have hi : i = Fin.last (2 * m) := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
          rw [dif_neg h, dif_neg (by simp), ← hi] }
  have hemb_inj : Function.Injective emb := by
    intro τ1 τ2 h
    ext i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (2 * m + 1)) => (σ i.castSucc).val) h
    simpa [emb, i.isLt] using hi
  have hemb_sign : ∀ τ : Equiv.Perm (Fin (2 * m)), Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on with
    | one =>
      have h1 : emb 1 = 1 := by
        ext i; by_cases h : i.val < 2 * m
        · simp [emb, h]
        · simp [emb, h]; have := i.isLt; omega
      rw [h1, map_one, map_one]
    | swap_mul f a b hab ih =>
      have hsw : emb (Equiv.swap a b * f) = Equiv.swap a.castSucc b.castSucc * emb f := by
        ext i
        by_cases h : i.val < 2 * m
        · simp only [Equiv.Perm.mul_apply, emb, Equiv.coe_fn_mk, dif_pos h]
          by_cases hfa : f ⟨i.val, h⟩ = a
          · rw [hfa, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hfb : f ⟨i.val, h⟩ = b
            · rw [hfb, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hfa hfb,
                Equiv.swap_apply_of_ne_of_ne (fun heq => hfa (Fin.castSucc_injective _ heq))
                  (fun heq => hfb (Fin.castSucc_injective _ heq))]
        · simp only [Equiv.Perm.mul_apply, emb, Equiv.coe_fn_mk, dif_neg h]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
      rw [hsw, map_mul, map_mul, Equiv.Perm.sign_swap (Fin.castSucc_injective _ |>.ne hab),
        Equiv.Perm.sign_swap hab, ih]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    have heq : ∑ τ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign (emb τ) : ℝ) * c (emb τ (Fin.last (2 * m))) *
          ∏ r : Fin m, A (emb τ ⟨2 * r.val, by omega⟩) (emb τ ⟨2 * r.val + 1, by omega⟩) =
        c (Fin.last (2 * m)) * ∑ τ : Equiv.Perm (Fin (2 * m)),
          (Equiv.Perm.sign τ : ℝ) *
            ∏ r : Fin m, A (τ ⟨2 * r.val, by omega⟩).castSucc (τ ⟨2 * r.val + 1, by omega⟩).castSucc := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hemb_sign]
      have hlast : emb τ (Fin.last (2 * m)) = Fin.last (2 * m) := by simp [emb]
      rw [hlast]
      have hprod : ∏ r : Fin m, A (emb τ ⟨2 * r.val, by omega⟩) (emb τ ⟨2 * r.val + 1, by omega⟩) =
          ∏ r : Fin m, A (τ ⟨2 * r.val, by omega⟩).castSucc (τ ⟨2 * r.val + 1, by omega⟩).castSucc := by
        refine Finset.prod_congr rfl fun r _ => ?_
        have h1 : 2 * r.val < 2 * m := by omega
        have h2 : 2 * r.val + 1 < 2 * m := by omega
        simp [emb, h1, h2]
      rw [hprod]; ring
    rw [heq]
    have heven := sum_perm_skewPair_even m d (fun a b => A a.castSucc b.castSucc) (fun a b => by
      rw [hA]
      simp only [Fin.coe_castSucc, a.isLt, b.isLt, and_true])
    rw [heven]; ring
  · intro σ _ hnot
    by_contra hne
    have hprod_ne : (∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) ≠ 0 :=
      fun h0 => hne (by rw [h0, mul_zero])
    have hlast := hfix σ hprod_ne
    have hlt : ∀ i : Fin (2 * m), (σ i.castSucc).val < 2 * m := by
      intro i
      have hne' : σ i.castSucc ≠ Fin.last (2 * m) := by
        rw [← hlast]; exact σ.injective.ne (Fin.castSucc_ne_last i)
      have := (σ i.castSucc).isLt
      have : (σ i.castSucc).val ≠ 2 * m := fun h => hne' (Fin.ext h)
      omega
    have hinv_lt : ∀ i : Fin (2 * m), (σ⁻¹ i.castSucc).val < 2 * m := by
      intro i
      have hne' : σ⁻¹ i.castSucc ≠ Fin.last (2 * m) := by
        intro h
        have h1 : σ (σ⁻¹ i.castSucc) = σ (Fin.last (2 * m)) := congrArg σ h
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hlast] at h1
        exact Fin.castSucc_ne_last i h1
      have := (σ⁻¹ i.castSucc).isLt
      have : (σ⁻¹ i.castSucc).val ≠ 2 * m := fun h => hne' (Fin.ext h)
      omega
    let τ : Equiv.Perm (Fin (2 * m)) :=
      { toFun := fun i => ⟨(σ i.castSucc).val, hlt i⟩
        invFun := fun i => ⟨(σ⁻¹ i.castSucc).val, hinv_lt i⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun i => Fin.ext (by simp) }
    apply hnot
    refine Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, ?_⟩
    ext i
    by_cases hi : i.val < 2 * m
    · simp [emb, τ, hi]
    · have : i = Fin.last (2 * m) := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      subst this; simp [emb, hlast]

-- 2.5: Elementary row-telescoping determinant identity + de Bruijn simplex integration!
private lemma det_row_telescope_even (m : ℕ) (F f : Fin (2 * m) → Fin m → ℝ) :
    (Matrix.of fun (i j : Fin (2 * m)) =>
      if h : i.val % 2 = 0 then
        let r : Fin m := ⟨i.val / 2, by omega⟩
        if hr : r.val = 0 then F j r else F j r - F j ⟨r.val - 1, by omega⟩
      else f j ⟨i.val / 2, by omega⟩).det =
    (Matrix.of fun (i j : Fin (2 * m)) =>
      if i.val % 2 = 0 then F j ⟨i.val / 2, by omega⟩ else f j ⟨i.val / 2, by omega⟩).det := by
  -- Express LHS = L * RHS where L is lower-triangular with 1s on diagonal!
  let L : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i i' =>
    if i = i' then 1
    else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ i'.val + 2 = i.val then -1
    else 0
  let R : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j =>
    if i.val % 2 = 0 then F j ⟨i.val / 2, by omega⟩ else f j ⟨i.val / 2, by omega⟩
  have hmul : (Matrix.of fun (i j : Fin (2 * m)) =>
      if h : i.val % 2 = 0 then
        let r : Fin m := ⟨i.val / 2, by omega⟩
        if hr : r.val = 0 then F j r else F j r - F j ⟨r.val - 1, by omega⟩
      else f j ⟨i.val / 2, by omega⟩) = L * R := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, R]
    by_cases hmod : i.val % 2 = 0
    · rw [dif_pos hmod]
      by_cases hi0 : i.val / 2 = 0
      · rw [dif_pos hi0, Finset.sum_eq_single i]
        · simp [hmod]
        · intro i' _ hne
          rw [if_neg hne.symm, if_neg (by omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [dif_neg hi0]
        let i_prev : Fin (2 * m) := ⟨i.val - 2, by omega⟩
        have hne_prev : i ≠ i_prev := fun h => by have := congrArg Fin.val h; dsimp [i_prev] at this; omega
        have hsum : ∑ i' : Fin (2 * m), (if i = i' then (1 : ℝ)
            else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ i'.val + 2 = i.val then -1 else 0) *
            (if i'.val % 2 = 0 then F j ⟨i'.val / 2, by omega⟩ else f j ⟨i'.val / 2, by omega⟩) =
            F j ⟨i.val / 2, by omega⟩ - F j ⟨i.val / 2 - 1, by omega⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev.symm, Finset.mem_univ i_prev⟩)]
          have hrest : ∑ i' ∈ (Finset.univ.erase i).erase i_prev,
              (if i = i' then (1 : ℝ)
                else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ i'.val + 2 = i.val then -1 else 0) *
              (if i'.val % 2 = 0 then F j ⟨i'.val / 2, by omega⟩ else f j ⟨i'.val / 2, by omega⟩) = 0 := by
            refine Finset.sum_eq_zero fun i' hi' => ?_
            have h1 : i' ≠ i_prev := (Finset.mem_erase.mp hi').1
            have h2 : i' ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
            rw [if_neg h2.symm, if_neg (by intro ⟨_, _, h3⟩; exact h1 (Fin.ext (by dsimp [i_prev]; omega))), zero_mul]
          rw [hrest, add_zero]
          have hpm : i_prev.val % 2 = 0 := by simp only [i_prev]; omega
          have hpdiv : i_prev.val / 2 = i.val / 2 - 1 := by simp only [i_prev]; omega
          have hi2 : 2 ≤ i.val := by have := Nat.div_add_mod i.val 2; omega
          have hadd2 : i_prev.val + 2 = i.val := by change (i.val - 2) + 2 = i.val; omega
          simp only [↓reduceIte, hmod, hi2, hadd2, and_self, one_mul, if_neg hne_prev, hpm]
          have hfin : (⟨i_prev.val / 2, by omega⟩ : Fin m) = ⟨i.val / 2 - 1, by omega⟩ := Fin.ext hpdiv
          rw [hfin]; ring
        exact hsum.symm
    · rw [dif_neg hmod, Finset.sum_eq_single i]
      · simp [hmod]
      · intro i' _ hne
        rw [if_neg hne.symm, if_neg (by intro ⟨h1, _⟩; exact hmod h1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hL_tri : L.BlockTriangular (OrderDual.toDual) := by
    intro i i' hlt
    have hlt' : i.val < i'.val := hlt
    dsimp [L]
    rw [if_neg (by intro h; subst h; omega), if_neg (by omega)]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => by simp [L]
  rw [hmul, Matrix.det_mul, hL_det, one_mul]

private lemma det_row_telescope_odd (m : ℕ) (F f : Fin (2 * m + 1) → Fin m → ℝ)
    (c : Fin (2 * m + 1) → ℝ) :
    (Matrix.of fun (i j : Fin (2 * m + 1)) =>
      if h : i.val = 2 * m then
        if hm : m = 0 then c j else c j - F j ⟨m - 1, by omega⟩
      else if hmod : i.val % 2 = 0 then
        let r : Fin m := ⟨i.val / 2, by omega⟩
        if hr : r.val = 0 then F j r else F j r - F j ⟨r.val - 1, by omega⟩
      else f j ⟨i.val / 2, by omega⟩).det =
    (Matrix.of fun (i j : Fin (2 * m + 1)) =>
      if h : i.val = 2 * m then c j
      else if i.val % 2 = 0 then F j ⟨i.val / 2, by omega⟩
      else f j ⟨i.val / 2, by omega⟩).det := by
  let L : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := Matrix.of fun i i' =>
    if i = i' then 1
    else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ i'.val + 2 = i.val then -1
    else 0
  let R : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := Matrix.of fun i j =>
    if h : i.val = 2 * m then c j
    else if i.val % 2 = 0 then F j ⟨i.val / 2, by omega⟩
    else f j ⟨i.val / 2, by omega⟩
  have hmul : (Matrix.of fun (i j : Fin (2 * m + 1)) =>
      if h : i.val = 2 * m then
        if hm : m = 0 then c j else c j - F j ⟨m - 1, by omega⟩
      else if hmod : i.val % 2 = 0 then
        let r : Fin m := ⟨i.val / 2, by omega⟩
        if hr : r.val = 0 then F j r else F j r - F j ⟨r.val - 1, by omega⟩
      else f j ⟨i.val / 2, by omega⟩) = L * R := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, R]
    by_cases hlast : i.val = 2 * m
    · rw [dif_pos hlast]
      by_cases hm0 : m = 0
      · rw [dif_pos hm0, Finset.sum_eq_single i]
        · simp [hlast]
        · intro i' _ hne; rw [if_neg hne.symm, if_neg (by omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [dif_neg hm0]
        let i_prev : Fin (2 * m + 1) := ⟨2 * m - 2, by omega⟩
        have hne_prev : i ≠ i_prev := fun h => by have := congrArg Fin.val h; dsimp [i_prev] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev.symm, Finset.mem_univ i_prev⟩)]
        have hrest : ∑ i' ∈ (Finset.univ.erase i).erase i_prev,
            (if i = i' then (1 : ℝ)
              else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ i'.val + 2 = i.val then -1 else 0) *
            (if h : i'.val = 2 * m then c j
              else if i'.val % 2 = 0 then F j ⟨i'.val / 2, by omega⟩
              else f j ⟨i'.val / 2, by omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun i' hi' => ?_
          have h1 : i' ≠ i_prev := (Finset.mem_erase.mp hi').1
          have h2 : i' ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
          rw [if_neg h2.symm, if_neg (by intro ⟨_, _, h3⟩; exact h1 (Fin.ext (by dsimp [i_prev]; omega))), zero_mul]
        rw [hrest, add_zero]
        have hpm : i_prev.val % 2 = 0 := by dsimp [i_prev]; omega
        have hpne : i_prev.val ≠ 2 * m := by dsimp [i_prev]; omega
        have hpdiv : i_prev.val / 2 = m - 1 := by dsimp [i_prev]; omega
        simp only [↓reduceIte, dif_pos hlast, one_mul, if_neg hne_prev, dif_neg hpne, hpm]
        rw [if_pos ⟨by omega, by omega, by dsimp [i_prev]; omega⟩]
        have hfin : (⟨i_prev.val / 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hpdiv
        rw [hfin]; ring
    · rw [dif_neg hlast]
      by_cases hmod : i.val % 2 = 0
      · rw [dif_pos hmod]
        by_cases hi0 : i.val / 2 = 0
        · rw [dif_pos hi0, Finset.sum_eq_single i]
          · simp [hlast, hmod]
          · intro i' _ hne; rw [if_neg hne.symm, if_neg (by omega), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [dif_neg hi0]
          let i_prev : Fin (2 * m + 1) := ⟨i.val - 2, by omega⟩
          have hne_prev : i ≠ i_prev := fun h => by have := congrArg Fin.val h; dsimp [i_prev] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev.symm, Finset.mem_univ i_prev⟩)]
          have hrest : ∑ i' ∈ (Finset.univ.erase i).erase i_prev,
              (if i = i' then (1 : ℝ)
                else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ i'.val + 2 = i.val then -1 else 0) *
              (if h : i'.val = 2 * m then c j
                else if i'.val % 2 = 0 then F j ⟨i'.val / 2, by omega⟩
                else f j ⟨i'.val / 2, by omega⟩) = 0 := by
            refine Finset.sum_eq_zero fun i' hi' => ?_
            have h1 : i' ≠ i_prev := (Finset.mem_erase.mp hi').1
            have h2 : i' ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
            rw [if_neg h2.symm, if_neg (by intro ⟨_, _, h3⟩; exact h1 (Fin.ext (by dsimp [i_prev]; omega))), zero_mul]
          rw [hrest, add_zero]
          have hpm : i_prev.val % 2 = 0 := by dsimp [i_prev]; omega
          have hpne : i_prev.val ≠ 2 * m := by dsimp [i_prev]; have := i.isLt; omega
          have hpdiv : i_prev.val / 2 = i.val / 2 - 1 := by dsimp [i_prev]; omega
          have hi2 : 2 ≤ i.val := by have := Nat.div_add_mod i.val 2; omega
          have hadd2 : i_prev.val + 2 = i.val := by change (i.val - 2) + 2 = i.val; omega
          simp only [↓reduceIte, dif_neg hlast, hmod, hi2, hadd2, and_self, one_mul, if_neg hne_prev, dif_neg hpne, hpm]
          have hfin : (⟨i_prev.val / 2, by omega⟩ : Fin m) = ⟨i.val / 2 - 1, by omega⟩ := Fin.ext hpdiv
          rw [hfin]; ring
      · rw [dif_neg hmod, Finset.sum_eq_single i]
        · simp [hlast, hmod]
        · intro i' _ hne
          rw [if_neg hne.symm, if_neg (by intro ⟨h1, _⟩; exact hmod h1), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun i j hij => by
      have hij' : i.val < j.val := hij
      dsimp [L]; rw [if_neg (by intro h; subst h; omega), if_neg (by omega)])]
    refine Finset.prod_eq_one fun i _ => by simp [L]
  rw [hmul, Matrix.det_mul, hL_det, one_mul]

-- Helper: symmetric integral over StrictMono simplex = (1/m!) * integral over ℝ^m!
private lemma measure_diagonal_eq_zero {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    (volume : Measure (Fin m → ℝ)) {y : Fin m → ℝ | y a = y b} = 0 := by
  let S : Submodule ℝ (Fin m → ℝ) :=
    { carrier := {y | y a = y b}
      add_mem' := fun {x y} hx hy => by show x a + y a = x b + y b; rw [hx, hy]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx => by show c * x a = c * x b; rw [hx] }
  have hne_top : S ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single a (1 : ℝ) : Fin m → ℝ) ∈ S := by rw [htop]; trivial
    have h1 : (Pi.single a (1 : ℝ) : Fin m → ℝ) a = (Pi.single a (1 : ℝ) : Fin m → ℝ) b := hmem
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm] at h1
  exact Measure.addHaar_submodule volume S hne_top

private lemma integral_strictMono_of_perm_invariant {m : ℕ} (Φ : (Fin m → ℝ) → ℝ)
    (hΦ_int : Integrable Φ)
    (hΦ_sym : ∀ (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), Φ (y ∘ τ) = Φ y) :
    ∫ y in {y : Fin m → ℝ | StrictMono y}, Φ y = (1 / (m.factorial : ℝ)) * ∫ y : Fin m → ℝ, Φ y := by
  classical
  let S : Set (Fin m → ℝ) := {y : Fin m → ℝ | StrictMono y}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin m, ⋂ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        {y : Fin m → ℝ | y i < y j} := by
      ext y; simp only [S, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact isOpen_lt (continuous_apply i) (continuous_apply j) |>.measurableSet
  let piece : Equiv.Perm (Fin m) → Set (Fin m → ℝ) := fun τ => {y | StrictMono (y ∘ τ)}
  have hpiece_pre : ∀ τ : Equiv.Perm (Fin m),
      piece τ = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ.symm) ⁻¹' S := fun τ => by
    ext y
    have he : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ.symm) y = y ∘ τ := by
      ext i; exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) τ.symm y (τ i) |> fun _ => by
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp [piece, S, he]
  have hpiece_meas : ∀ τ, MeasurableSet (piece τ) := fun τ => by
    rw [hpiece_pre τ]
    exact hS_meas.preimage (MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ.symm).measurable
  have hpiece_eq' : ∀ τ : Equiv.Perm (Fin m), ∫ y in piece τ, Φ y = ∫ y in S, Φ y := by
    intro τ
    let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ.symm
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ.symm
    have he_apply : ∀ y : Fin m → ℝ, e y = y ∘ τ := fun y => by
      ext i; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hpre : piece τ = e ⁻¹' S := hpiece_pre τ
    have hcomp : ∫ y in e ⁻¹' S, Φ (e y) = ∫ y in S, Φ y :=
      hmp.setIntegral_preimage_emb e.measurableEmbedding Φ S
    rw [hpre, ← hcomp]
    refine MeasureTheory.setIntegral_congr_fun (hS_meas.preimage e.measurable) fun y _ => ?_
    rw [he_apply, hΦ_sym τ y]
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro τ1 τ2 hne
    change Disjoint (piece τ1) (piece τ2)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    apply hne
    -- Both y ∘ τ1 and y ∘ τ2 are strictly monotone, so y is injective and τ1 = τ2!
    have hy_inj : Function.Injective y := by
      intro a b hab
      have := hy1.injective (show (y ∘ τ1) (τ1⁻¹ a) = (y ∘ τ1) (τ1⁻¹ b) by simpa using hab)
      exact τ1.symm.injective this
    -- By induction/order: strictly monotone sequences with the same range are equal!
    have hord : ∀ i j : Fin m, i < j ↔ (τ1⁻¹ (τ2 i)) < (τ1⁻¹ (τ2 j)) := by
      intro i j
      conv_rhs => rw [← hy1.lt_iff_lt]
      simp only [Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact hy2.lt_iff_lt.symm
    have heq_perm : τ1⁻¹ * τ2 = 1 := by
      have hsm : StrictMono (τ1⁻¹ * τ2 : Equiv.Perm (Fin m)) := fun i j hij => (hord i j).mp hij
      have hsm_inv : StrictMono ((τ1⁻¹ * τ2)⁻¹ : Equiv.Perm (Fin m)) := by
        intro a b hab
        by_contra hle
        push Not at hle
        have hge := hsm.monotone hle
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hge
        exact not_lt_of_ge hge hab
      refine Equiv.ext fun i => le_antisymm ?_ (StrictMono.id_le hsm i)
      have h1 := StrictMono.id_le hsm_inv ((τ1⁻¹ * τ2) i)
      simpa [Equiv.Perm.inv_def] using h1
    exact inv_mul_eq_one.mp heq_perm
  have hdiag_null : (volume : Measure (Fin m → ℝ)) (⋃ τ : Equiv.Perm (Fin m), piece τ)ᶜ = 0 := by
    have hsub : (⋃ τ : Equiv.Perm (Fin m), piece τ)ᶜ ⊆
        ⋃ a : Fin m, ⋃ b : Fin m, ⋃ (_ : a ≠ b), {y : Fin m → ℝ | y a = y b} := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      by_contra hno
      push Not at hno
      -- y is injective, so sorting its values gives a permutation τ with StrictMono (y ∘ τ)!
      have hfin := Finset.orderIsoOfFin (Finset.univ.image y) (by
        rw [Finset.card_image_of_injective _ (fun a b hab => by by_contra hne; exact hno a b hne hab),
          Finset.card_univ, Fintype.card_fin])
      have hex_pre : ∀ i : Fin m, ∃ j : Fin m, y j = (hfin i).1 := by
        intro i
        have hmem := (hfin i).2
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      choose fτ hfτ using hex_pre
      have hfτ_inj : Function.Injective fτ := by
        intro i1 i2 heq
        apply hfin.injective
        exact Subtype.ext (by rw [← hfτ i1, ← hfτ i2, heq])
      let τ : Equiv.Perm (Fin m) := Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
      apply hy τ
      intro i1 i2 hlt
      change y (fτ i1) < y (fτ i2)
      rw [hfτ i1, hfτ i2]
      exact hfin.strictMono hlt
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab => ?_
    exact measure_diagonal_eq_zero a b hab
  have htot : ∫ y : Fin m → ℝ, Φ y = ∫ y in (⋃ τ : Equiv.Perm (Fin m), piece τ), Φ y := by
    rw [← MeasureTheory.setIntegral_univ]
    refine (MeasureTheory.setIntegral_congr_set ?_).symm
    rw [MeasureTheory.ae_eq_univ]
    exact hdiag_null
  rw [htot, MeasureTheory.integral_iUnion hpiece_meas hdisj hΦ_int.integrableOn,
    tsum_fintype]
  simp_rw [hpiece_eq']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  dsimp [S]
  field_simp

-- 2.6: Main evaluation of the β = 1 Mehta integral M_k!
private noncomputable def mehtaIntegral (k : ℕ) : ℝ :=
  ∫ u in {u : Fin k → ℝ | StrictMono u},
    ascVandermonde u * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (u i) ^ 2)

private lemma integrand_eq_det_fFun (k : ℕ) (u : Fin k → ℝ) :
    ascVandermonde u * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (u i) ^ 2) =
      (Matrix.of fun i j : Fin k => fFun j.val (u i)).det := by
  have hprod_exp : Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (u i) ^ 2) =
      ∏ i : Fin k, Real.exp (-(1 / 2 : ℝ) * (u i) ^ 2) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [ascVandermonde_eq_det_vandermonde,
    ← det_eq_det_vandermonde_of_monic_polys (fun j => basisPoly j.val)
      (fun j => (basisPoly_monic_and_deg j.val).2) (fun j => (basisPoly_monic_and_deg j.val).1) u,
    hprod_exp]
  -- Factor out exp(-u_i^2 / 2) from each row i of the determinant!
  have hmat : (Matrix.of fun i j : Fin k => fFun j.val (u i)) =
      Matrix.diagonal (fun i : Fin k => Real.exp (-(1 / 2 : ℝ) * (u i) ^ 2)) *
      (Matrix.of fun i j : Fin k => (basisPoly j.val).eval (u i)) := by
    ext i j; simp [Matrix.diagonal_mul, fFun]; ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

private lemma integrable_det_fFun (k : ℕ) :
    Integrable (fun u : Fin k → ℝ => (Matrix.of fun i j : Fin k => fFun j.val (u i)).det) := by
  have heq : (fun u : Fin k → ℝ => (Matrix.of fun i j : Fin k => fFun j.val (u i)).det) =
      fun u => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, fFun i.val (u (σ i)) := by
    ext u; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by
      simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine integrable_finset_sum _ fun σ _ => ?_
  apply Integrable.const_mul
  have hprod : Integrable (fun u : Fin k → ℝ => ∏ i : Fin k, fFun (σ⁻¹ i).val (u i)) :=
    MeasureTheory.Integrable.fintype_prod (fun i => integrable_fFun (σ⁻¹ i).val)
  convert hprod using 1
  ext u
  exact Fintype.prod_equiv σ _ _ fun i => by simp

private lemma gamma_pair_product (s : ℕ) :
    2 * Real.Gamma ((s : ℝ) + 1 / 2) * Real.Gamma ((s : ℝ) + 1) =
      2 * Real.sqrt Real.pi * ((2 * s).factorial : ℝ) / (2 : ℝ) ^ (2 * s) := by
  induction s with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, mul_one, mul_zero, Nat.factorial_zero,
      Nat.cast_one, pow_zero, div_one]
    rw [Real.Gamma_one_half_eq]
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, show (s : ℝ) + 1 + 1 / 2 = ((s : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
    have hfac : (2 * (s + 1)).factorial = (2 * s + 2) * (2 * s + 1) * (2 * s).factorial := by
      rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hpow : (2 : ℝ) ^ (2 * (s + 1)) = 4 * (2 : ℝ) ^ (2 * s) := by
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring
    rw [hfac, Nat.cast_mul, Nat.cast_mul, hpow]
    have hstep : 2 * (((s : ℝ) + 1 / 2) * Real.Gamma ((s : ℝ) + 1 / 2)) *
        (((s : ℝ) + 1) * Real.Gamma ((s : ℝ) + 1)) =
        ((s : ℝ) + 1 / 2) * ((s : ℝ) + 1) *
        (2 * Real.Gamma ((s : ℝ) + 1 / 2) * Real.Gamma ((s : ℝ) + 1)) := by ring
    rw [hstep, ih]
    push_cast
    have hne : (2 : ℝ) ^ (2 * s) ≠ 0 := by positivity
    field_simp
    ring

private lemma det_apply_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => by
    simp [Units.smul_def, zsmul_eq_mul]

private lemma setIntegral_univ_pi_volume {ι : Type*} [Fintype ι]
    (s : ι → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) (f : ι → ℝ → ℝ) :
    ∫ x in Set.univ.pi s, ∏ i : ι, f i (x i) = ∏ i : ι, ∫ t in s i, f i t := by
  rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (fun x : ι → ℝ => Set.indicator (Set.univ.pi s) (fun x => ∏ i : ι, f i (x i)) x) =
      fun x : ι → ℝ => ∏ i : ι, Set.indicator (s i) (f i) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => MeasureTheory.integral_indicator (hs i)

private def embFinSucc (n : ℕ) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then (τ ⟨i.val, h⟩).castSucc else Fin.last n
  invFun i := if h : i.val < n then (τ⁻¹ ⟨i.val, h⟩).castSucc else Fin.last n
  left_inv i := by
    dsimp only
    by_cases h : i.val < n
    · simp [h, (τ ⟨i.val, h⟩).isLt]
    · have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      rw [dif_neg h, dif_neg (by simp), ← hi]
  right_inv i := by
    dsimp only
    by_cases h : i.val < n
    · simp [h, (τ⁻¹ ⟨i.val, h⟩).isLt]
    · have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      rw [dif_neg h, dif_neg (by simp), ← hi]

private lemma embFinSucc_sign (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (embFinSucc n τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : embFinSucc n 1 = 1 := by
      refine Equiv.ext fun i => ?_
      simp only [embFinSucc, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      by_cases h : i.val < n
      · rw [dif_pos h]; exact Fin.ext rfl
      · rw [dif_neg h]; exact Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    rw [h1, map_one, map_one]
  | swap_mul f a b hab ih =>
    have hsw : embFinSucc n (Equiv.swap a b * f) = Equiv.swap a.castSucc b.castSucc * embFinSucc n f := by
      refine Equiv.ext fun i => ?_
      by_cases h : i.val < n
      · simp only [Equiv.Perm.mul_apply, embFinSucc, Equiv.coe_fn_mk, dif_pos h]
        by_cases hfa : f ⟨i.val, h⟩ = a
        · rw [hfa, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hfb : f ⟨i.val, h⟩ = b
          · rw [hfb, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hfa hfb,
              Equiv.swap_apply_of_ne_of_ne (fun heq => hfa (Fin.castSucc_injective _ heq))
                (fun heq => hfb (Fin.castSucc_injective _ heq))]
      · simp only [Equiv.Perm.mul_apply, embFinSucc, Equiv.coe_fn_mk, dif_neg h]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
    rw [hsw, map_mul, map_mul, Equiv.Perm.sign_swap (Fin.castSucc_injective _ |>.ne hab),
      Equiv.Perm.sign_swap hab, ih]

set_option maxHeartbeats 800000 in
private lemma mehtaIntegral_even (m : ℕ) :
    mehtaIntegral (2 * m) = (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) *
      ∏ j ∈ Finset.Icc 1 (2 * m), Real.Gamma ((j : ℝ) / 2) := by
  classical
  dsimp [mehtaIntegral]
  simp_rw [integrand_eq_det_fFun]
  -- Split Fin (2*m) ≃ Fin m ⊕ Fin m (even indices x : Fin m → ℝ, odd indices y : Fin m → ℝ)
  let eIdx : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
    { toFun := fun i => if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      invFun := Sum.elim (fun r => ⟨2 * r.val, by omega⟩) (fun r => ⟨2 * r.val + 1, by omega⟩)
      left_inv := fun i => by
        by_cases h : i.val % 2 = 0 <;> simp [h] <;> ext <;> simp <;> omega
      right_inv := fun x => by
        rcases x with r | r
        · simp
        · have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * r.val + 1) / 2 = r.val := by omega
          simp [h1, h2] }
  let fEven : {i : Fin (2 * m) // i.val % 2 = 0} ≃ Fin m :=
    { toFun := fun i => ⟨i.1.val / 2, by omega⟩
      invFun := fun r => ⟨⟨2 * r.val, by omega⟩, by simp⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun r => Fin.ext (by simp) }
  let fOdd : {i : Fin (2 * m) // ¬ i.val % 2 = 0} ≃ Fin m :=
    { toFun := fun i => ⟨i.1.val / 2, by omega⟩
      invFun := fun r => ⟨⟨2 * r.val + 1, by omega⟩, by simp⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun r => Fin.ext (by simp; omega) }
  let eMeas : (Fin (2 * m) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin m → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * m) => ℝ) (fun i => i.val % 2 = 0)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) fEven).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) fOdd))
  have hmp : MeasurePreserving eMeas volume (volume.prod volume) := by
    have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (2 * m) => ℝ)
      (fun i => i.val % 2 = 0)
    have h2 := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) fEven).prod
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) fOdd)
    exact h2.comp (by rwa [Measure.volume_eq_prod] at h1)
  let merge : (Fin m → ℝ) × (Fin m → ℝ) → (Fin (2 * m) → ℝ) := fun ⟨x, y⟩ i =>
    if h : i.val % 2 = 0 then x ⟨i.val / 2, by omega⟩ else y ⟨i.val / 2, by omega⟩
  have heMeas_symm : ∀ p : (Fin m → ℝ) × (Fin m → ℝ), eMeas.symm p = merge p := by
    rintro ⟨x, y⟩
    rw [MeasurableEquiv.symm_apply_eq]
    apply Prod.ext <;> funext r
    · change x r = (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) fEven) (fun a => merge (x, y) a.1) r
      conv_rhs => rw [← fEven.apply_symm_apply r]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp [fEven, merge]
    · change y r = (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) fOdd) (fun a => merge (x, y) a.1) r
      conv_rhs => rw [← fOdd.apply_symm_apply r]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * r.val + 1) / 2 = r.val := by omega
      simp [fOdd, merge, h1, h2]
  -- Translate integral over {u | StrictMono u} to (x, y) via hmp.symm!
  have hS_eq : eMeas.symm ⁻¹' {u : Fin (2 * m) → ℝ | StrictMono u} =
      {p : (Fin m → ℝ) × (Fin m → ℝ) | StrictMono p.2 ∧
        ∀ r : Fin m, (if hr : r.val = 0 then p.1 r < p.2 r
          else p.2 ⟨r.val - 1, by omega⟩ < p.1 r ∧ p.1 r < p.2 r)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, heMeas_symm]
    constructor
    · intro hsm
      refine ⟨fun r1 r2 hlt => ?_, fun r => ?_⟩
      · have h := hsm (show (⟨2 * r1.val + 1, by omega⟩ : Fin (2 * m)) < ⟨2 * r2.val + 1, by omega⟩ by
          show 2 * r1.val + 1 < 2 * r2.val + 1; omega)
        have h1 : (2 * r1.val + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * r2.val + 1) % 2 ≠ 0 := by omega
        simpa [merge, h1, h2, show (2 * r1.val + 1) / 2 = r1.val by omega,
          show (2 * r2.val + 1) / 2 = r2.val by omega] using h
      · by_cases hr0 : r.val = 0
        · rw [dif_pos hr0]
          have h := hsm (show (⟨2 * r.val, by omega⟩ : Fin (2 * m)) < ⟨2 * r.val + 1, by omega⟩ by
            show 2 * r.val < 2 * r.val + 1; omega)
          have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          simpa [merge, h1, show (2 * r.val + 1) / 2 = r.val by omega] using h
        · rw [dif_neg hr0]
          have hlt1 := hsm (show (⟨2 * (r.val - 1) + 1, by omega⟩ : Fin (2 * m)) < ⟨2 * r.val, by omega⟩ by
            show 2 * (r.val - 1) + 1 < 2 * r.val; omega)
          have hlt2 := hsm (show (⟨2 * r.val, by omega⟩ : Fin (2 * m)) < ⟨2 * r.val + 1, by omega⟩ by
            show 2 * r.val < 2 * r.val + 1; omega)
          have h1 : (2 * (r.val - 1) + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          exact ⟨by simpa [merge, h1, show (2 * (r.val - 1) + 1) / 2 = r.val - 1 by omega] using hlt1,
            by simpa [merge, h2, show (2 * r.val + 1) / 2 = r.val by omega] using hlt2⟩
    · rintro ⟨hy, hx⟩ i j hij
      -- Any consecutive step i < i + 1 is strictly increasing, hence StrictMono!
      suffices hstep : ∀ a : ℕ, (ha : a + 1 < 2 * m) →
          merge (x, y) ⟨a, by omega⟩ < merge (x, y) ⟨a + 1, ha⟩ by
        have hchain : ∀ d : ℕ, ∀ a : ℕ, (h : a + d < 2 * m) → 0 < d →
            merge (x, y) ⟨a, by omega⟩ < merge (x, y) ⟨a + d, h⟩ := by
          intro d
          induction d with
          | zero => intro _ _ hd; omega
          | succ d ih =>
            intro a ha _
            cases d with
            | zero => exact hstep a ha
            | succ d =>
              exact lt_trans (ih a (by omega) (by omega)) (hstep (a + (d + 1)) ha)
        have := hchain (j.val - i.val) i.val (by have := j.isLt; omega) (by omega)
        have hj_eq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin (2 * m)) = j :=
          Fin.ext (by simp; omega)
        rwa [hj_eq] at this
      intro a ha
      by_cases ham : a % 2 = 0
      · have ha1 : (a + 1) % 2 ≠ 0 := by omega
        have hd1 : (a + 1) / 2 = a / 2 := by omega
        simp only [merge, dif_pos ham, dif_neg ha1, hd1]
        have hr := hx ⟨a / 2, by omega⟩
        by_cases h0 : a / 2 = 0
        · simpa [h0] using hr
        · rw [dif_neg h0] at hr
          exact hr.2
      · have ha1 : (a + 1) % 2 = 0 := by omega
        have hd1 : (a + 1) / 2 = a / 2 + 1 := by omega
        simp only [merge, dif_neg ham, dif_pos ha1, hd1]
        have hr := hx ⟨a / 2 + 1, by omega⟩
        have h0 : a / 2 + 1 ≠ 0 := by omega
        rw [dif_neg h0] at hr
        simpa using hr.1
  -- Rewrite integral using hmp.symm and Fubini (integral_prod_symm)!
  have hrew1 : ∫ u in {u : Fin (2 * m) → ℝ | StrictMono u},
      (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det =
      ∫ p : (Fin m → ℝ) × (Fin m → ℝ),
        (Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det)) (merge p)
        ∂(volume.prod volume) := by
    rw [← MeasureTheory.integral_indicator (by
      have heq : {u : Fin (2 * m) → ℝ | StrictMono u} =
          ⋂ i : Fin (2 * m), ⋂ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => i < j),
            {u : Fin (2 * m) → ℝ | u i < u j} := by
        ext u; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet)]
    rw [← (hmp.symm).integral_comp' (g := Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
      (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det))]
    simp_rw [heMeas_symm]
  rw [hrew1]
  have hint_p : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      (Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
        (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det)) (merge p))
      (volume.prod volume) := by
    have hmeasS : MeasurableSet {u : Fin (2 * m) → ℝ | StrictMono u} := by
      have heq : {u : Fin (2 * m) → ℝ | StrictMono u} =
          ⋂ i : Fin (2 * m), ⋂ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => i < j),
            {u : Fin (2 * m) → ℝ | u i < u j} := by
        ext u; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
    have hint_ind := (integrable_det_fFun (2 * m)).indicator hmeasS
    have hcomp := ((hmp.symm).integrable_comp_emb eMeas.symm.measurableEmbedding).mpr hint_ind
    have heq : (fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
        (Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det)) (merge p)) =
        (Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det)) ∘ eMeas.symm :=
      funext fun p => by simp [heMeas_symm]
    rw [heq]
    exact hcomp
  rw [MeasureTheory.integral_prod_symm _ hint_p]
  -- For each fixed y, compute the inner integral over x!
  have hinner : ∀ y : Fin m → ℝ,
      ∫ x : Fin m → ℝ,
        (Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det)) (merge (x, y)) =
      Set.indicator {y : Fin m → ℝ | StrictMono y}
        (fun y => (Matrix.of fun i j : Fin (2 * m) =>
          if i.val % 2 = 0 then FFun j.val (y ⟨i.val / 2, by omega⟩)
          else fFun j.val (y ⟨i.val / 2, by omega⟩)).det) y := by
    intro y
    by_cases hy : StrictMono y
    · rw [Set.indicator_of_mem hy]
      let box : Set (Fin m → ℝ) := Set.univ.pi fun r : Fin m =>
        if hr : r.val = 0 then Set.Iio (y r) else Set.Ioo (y ⟨r.val - 1, by omega⟩) (y r)
      have hbox_eq : ∀ x : Fin m → ℝ,
          (Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
            (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det)) (merge (x, y)) =
          Set.indicator box (fun x => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (merge (x, y) i)).det) x := by
        intro x
        have hiff : StrictMono (merge (x, y)) ↔ x ∈ box := by
          have hmem := congrArg (fun S => (x, y) ∈ S) hS_eq
          simp only [Set.mem_preimage, Set.mem_setOf_eq, heMeas_symm, hy, true_and] at hmem
          rw [hmem]
          simp only [box, Set.mem_univ_pi]
          refine forall_congr' fun r => ?_
          split_ifs <;> simp
        by_cases hx : x ∈ box
        · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
      simp_rw [hbox_eq]
      have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun r => by
        split_ifs
        · exact measurableSet_Iio
        · exact measurableSet_Ioo
      rw [MeasureTheory.integral_indicator hbox_meas]
      -- Expand determinant by Leibniz, integrate each product over the Cartesian box, reassemble!
      have hleib : ∀ x : Fin m → ℝ,
          (Matrix.of fun i j : Fin (2 * m) => fFun j.val (merge (x, y) i)).det =
          ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val, by omega⟩).val (x r)) := by
        intro x
        rw [det_apply_row]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_assoc]
        congr 1
        simp only [Matrix.of_apply]
        have hsplit_prod : ∏ i : Fin (2 * m), fFun (σ i).val (merge (x, y) i) =
            (∏ r : Fin m, fFun (σ ⟨2 * r.val, by omega⟩).val (x r)) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) := by
          rw [Fintype.prod_equiv eIdx (fun i => fFun (σ i).val (merge (x, y) i))
            (fun z : Fin m ⊕ Fin m => match z with
              | Sum.inl r => fFun (σ ⟨2 * r.val, by omega⟩).val (x r)
              | Sum.inr r => fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))]
          · rw [Fintype.prod_sum_type]
          · intro i
            by_cases hmod : i.val % 2 = 0
            · simp only [eIdx, Equiv.coe_fn_mk, dif_pos hmod, merge]
              have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp; omega)
              rw [hi]
            · simp only [eIdx, Equiv.coe_fn_mk, dif_neg hmod, merge]
              have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp; omega)
              rw [hi]
        rw [hsplit_prod, mul_comm]
      simp_rw [hleib]
      have hint_term : ∀ σ : Equiv.Perm (Fin (2 * m)),
          IntegrableOn (fun x : Fin m → ℝ =>
            (Equiv.Perm.sign σ : ℝ) *
              (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
              (∏ r : Fin m, fFun (σ ⟨2 * r.val, by omega⟩).val (x r))) box volume := fun σ => by
        have h1 : Integrable (fun x : Fin m → ℝ =>
            ∏ r : Fin m, fFun (σ ⟨2 * r.val, by omega⟩).val (x r)) volume :=
          MeasureTheory.Integrable.fintype_prod (μ := fun _ => volume)
            fun r => integrable_fFun (σ ⟨2 * r.val, by omega⟩).val
        exact (h1.const_mul _).integrableOn
      rw [MeasureTheory.integral_finset_sum _ (fun σ _ => hint_term σ)]
      have hbox_term : ∀ σ : Equiv.Perm (Fin (2 * m)),
          ∫ x in box, (Equiv.Perm.sign σ : ℝ) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val, by omega⟩).val (x r)) =
          (Equiv.Perm.sign σ : ℝ) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
            (∏ r : Fin m, if hr : r.val = 0 then FFun (σ ⟨2 * r.val, by omega⟩).val (y r)
              else FFun (σ ⟨2 * r.val, by omega⟩).val (y r) -
                FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨r.val - 1, by omega⟩)) := by
        intro σ
        rw [MeasureTheory.integral_const_mul]
        congr 1
        dsimp only [box]
        rw [setIntegral_univ_pi_volume _ (fun r => by
          split_ifs
          · exact measurableSet_Iio
          · exact measurableSet_Ioo)]
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr0 : r.val = 0
        · rw [dif_pos hr0, dif_pos hr0, FFun, MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
        · rw [dif_neg hr0, dif_neg hr0]
          have hlt : y ⟨r.val - 1, by omega⟩ ≤ y r := le_of_lt (hy (show (⟨r.val - 1, by omega⟩ : Fin m) < r by
            show r.val - 1 < r.val; omega))
          rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le hlt]
          dsimp [FFun]
          have hadd := intervalIntegral.integral_Iic_sub_Iic
            (a := y ⟨r.val - 1, by omega⟩) (b := y r)
            (integrable_fFun (σ ⟨2 * r.val, by omega⟩).val).integrableOn
            (integrable_fFun (σ ⟨2 * r.val, by omega⟩).val).integrableOn
          linarith
      simp_rw [hbox_term]
      -- Reassemble into determinant and telescope rows!
      rw [← det_row_telescope_even m (fun j r => FFun j.val (y r)) (fun j r => fFun j.val (y r))]
      rw [det_apply_row]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_assoc]
      congr 1
      symm
      rw [Fintype.prod_equiv eIdx _ (fun z : Fin m ⊕ Fin m => match z with
        | Sum.inl r => if hr : r.val = 0 then FFun (σ ⟨2 * r.val, by omega⟩).val (y r)
            else FFun (σ ⟨2 * r.val, by omega⟩).val (y r) -
              FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨r.val - 1, by omega⟩)
        | Sum.inr r => fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))]
      · rw [Fintype.prod_sum_type, mul_comm]
      · intro i
        by_cases hmod : i.val % 2 = 0
        · simp only [eIdx, Equiv.coe_fn_mk, dif_pos hmod, Matrix.of_apply]
          have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp; omega)
          by_cases hi0 : i.val / 2 = 0
          · have hfin : (⟨i.val / 2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hi0
            simp only [dif_pos hi0, hi, hfin]
          · simp only [dif_neg hi0, hi]
        · simp only [eIdx, Equiv.coe_fn_mk, dif_neg hmod, Matrix.of_apply]
          have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp; omega)
          rw [hi]
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ x : Fin m → ℝ,
          (Set.indicator {u : Fin (2 * m) → ℝ | StrictMono u}
            (fun u => (Matrix.of fun i j : Fin (2 * m) => fFun j.val (u i)).det)) (merge (x, y)) = 0 := by
        intro x
        refine Set.indicator_of_notMem ?_ _
        intro hsm
        have hmem := congrArg (fun S => (x, y) ∈ S) hS_eq
        simp only [Set.mem_preimage, Set.mem_setOf_eq, heMeas_symm] at hmem
        exact hy (hmem.mp hsm).1
      simp [hzero]
  simp_rw [hinner]
  have hSm_meas : MeasurableSet {y : Fin m → ℝ | StrictMono y} := by
    have heq : {y : Fin m → ℝ | StrictMono y} =
        ⋂ i : Fin m, ⋂ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          {y : Fin m → ℝ | y i < y j} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  rw [MeasureTheory.integral_indicator hSm_meas]
  -- The determinant Φ(y) is symmetric in y : Fin m → ℝ and integrable!
  let Φ : (Fin m → ℝ) → ℝ := fun y =>
    (Matrix.of fun i j : Fin (2 * m) =>
      if i.val % 2 = 0 then FFun j.val (y ⟨i.val / 2, by omega⟩)
      else fFun j.val (y ⟨i.val / 2, by omega⟩)).det
  have hΦ_leib : ∀ y : Fin m → ℝ, Φ y = ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
      ∏ r : Fin m, (FFun (σ ⟨2 * r.val, by omega⟩).val (y r) * fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) := by
    intro y
    dsimp [Φ]
    rw [det_apply_row]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [Matrix.of_apply]
    rw [Fintype.prod_equiv eIdx _ (fun z : Fin m ⊕ Fin m => match z with
      | Sum.inl r => FFun (σ ⟨2 * r.val, by omega⟩).val (y r)
      | Sum.inr r => fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))]
    · rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
    · intro i
      by_cases hmod : i.val % 2 = 0
      · simp only [eIdx, Equiv.coe_fn_mk, dif_pos hmod, if_pos hmod]
        have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp; omega)
        rw [hi]
      · simp only [eIdx, Equiv.coe_fn_mk, dif_neg hmod, if_neg hmod]
        have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by simp; omega)
        rw [hi]
  have hΦ_int : Integrable Φ := by
    change Integrable (fun y => Φ y)
    simp_rw [hΦ_leib]
    refine integrable_finset_sum _ fun σ _ => (MeasureTheory.Integrable.fintype_prod fun r =>
      integrable_FFun_mul_fFun _ _).const_mul _
  have hΦ_sym : ∀ (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), Φ (y ∘ τ) = Φ y := by
    intro τ y
    let στ : Equiv.Perm (Fin (2 * m)) := blockPerm m τ (fun _ => false)
    have hsign1 : Equiv.Perm.sign στ = 1 := by
      have h := blockPerm_sign m τ (fun _ => false)
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one] at h
      have hz : ((Equiv.Perm.sign στ : ℤˣ) : ℤ) = 1 := by exact_mod_cast h
      exact Units.ext hz
    have hsub : (Matrix.of fun i j : Fin (2 * m) =>
        if i.val % 2 = 0 then FFun j.val ((y ∘ τ) ⟨i.val / 2, by omega⟩)
        else fFun j.val ((y ∘ τ) ⟨i.val / 2, by omega⟩)) =
        (Matrix.of fun i j : Fin (2 * m) =>
          if i.val % 2 = 0 then FFun j.val (y ⟨i.val / 2, by omega⟩)
          else fFun j.val (y ⟨i.val / 2, by omega⟩)).submatrix στ id := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      let r : Fin m := ⟨i.val / 2, by omega⟩
      by_cases hmod : i.val % 2 = 0
      · have hi : i = ⟨2 * r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
        rw [if_pos hmod, hi]
        dsimp only [στ]
        rw [blockPerm_apply_even]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_mod_right,
          Nat.mul_div_right _ (by omega : 0 < 2)]
      · have hi : i = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
        rw [if_neg hmod, hi]
        dsimp only [στ]
        rw [blockPerm_apply_odd]
        have h1 : (2 * (τ r).val + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * (τ r).val + 1) / 2 = (τ r).val := by omega
        have hfin : (⟨(2 * (τ r).val + 1) / 2, by omega⟩ : Fin m) = τ r := Fin.ext h2
        have hfin_lhs : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by simp; omega)
        simp only [Bool.false_eq_true, ↓reduceIte, if_neg h1, hfin, hfin_lhs]
    dsimp only [Φ]
    rw [hsub, Matrix.det_permute, hsign1, Units.val_one, Int.cast_one, one_mul]
  change ∫ y in {y : Fin m → ℝ | StrictMono y}, Φ y = _
  rw [integral_strictMono_of_perm_invariant Φ hΦ_int hΦ_sym]
  -- Compute ∫ y, Φ y via Leibniz + Fubini + pairing σ ↔ σ ∘ (2r, 2r+1)!
  have hint_Φ : ∫ y : Fin m → ℝ, Φ y =
      (1 / (2 : ℝ) ^ m) * ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
        ∏ r : Fin m, skewPair (σ ⟨2 * r.val, by omega⟩).val (σ ⟨2 * r.val + 1, by omega⟩).val := by
    simp_rw [hΦ_leib]
    have hint_σ : ∀ σ : Equiv.Perm (Fin (2 * m)),
        Integrable (fun y : Fin m → ℝ => (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (FFun (σ ⟨2 * r.val, by omega⟩).val (y r) *
            fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))) volume := fun σ =>
      (MeasureTheory.Integrable.fintype_prod fun r => integrable_FFun_mul_fFun _ _).const_mul _
    rw [MeasureTheory.integral_finset_sum _ fun σ _ => hint_σ σ]
    have hterm_int : ∀ σ : Equiv.Perm (Fin (2 * m)),
        ∫ y : Fin m → ℝ, (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (FFun (σ ⟨2 * r.val, by omega⟩).val (y r) *
            fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) =
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, ∫ t : ℝ, FFun (σ ⟨2 * r.val, by omega⟩).val t *
            fFun (σ ⟨2 * r.val + 1, by omega⟩).val t := fun σ => by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (r : Fin m) (t : ℝ) => FFun (σ ⟨2 * r.val, by omega⟩).val t * fFun (σ ⟨2 * r.val + 1, by omega⟩).val t)
    simp_rw [hterm_int]
    -- Average over ε : Fin m → Bool (swapping pair (2r, 2r+1) when ε r = true)!
    let B : Fin (2 * m) → Fin (2 * m) → ℝ := fun a b => ∫ t : ℝ, FFun a.val t * fFun b.val t
    have hskew : ∀ a b, skewPair a.val b.val = B a b - B b a := fun a b => by
      dsimp [skewPair, B]
      exact integral_sub (integrable_FFun_mul_fFun _ _) (integrable_FFun_mul_fFun _ _)
    have havg : (2 : ℝ) ^ m * ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
        ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) -
            B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)) := by
      -- Expand ∏ r, (B_r - B'_r) = ∑ ε : Fin m → Bool, ∏ r, if ε r then -B'_r else B_r
      have hexp : ∀ σ : Equiv.Perm (Fin (2 * m)),
          (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m, (B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) -
              B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)) =
          ∑ ε : Fin m → Bool, (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m, if ε r then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
              else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
        intro σ
        rw [← Finset.mul_sum]
        congr 1
        have h1 : (∏ r : Fin m, (B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) -
              B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩))) =
            ∏ r : Fin m, ∑ b : Bool, (if b then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
              else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) :=
          Finset.prod_congr rfl fun r _ => by simp [sub_eq_add_neg, add_comm]
        rw [h1, Fintype.prod_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hconst_ε : ∀ ε : Fin m → Bool,
          ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m, (if ε r then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
              else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) =
          ∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
        intro ε
        let sw : Equiv.Perm (Fin (2 * m)) := blockPerm m 1 ε
        have hsw_sign : (Equiv.Perm.sign sw : ℝ) = ∏ r : Fin m, if ε r then (-1 : ℝ) else 1 :=
          blockPerm_sign m 1 ε
        refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ => ?_
        simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul, hsw_sign, Equiv.Perm.mul_apply]
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [sw]
        rw [blockPerm_apply_even, blockPerm_apply_odd]
        cases hε : ε r <;> simp [hε]
      simp_rw [hconst_ε]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hskew]
    rw [← havg]
    dsimp only [B]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [hint_Φ]
  have hsum := sum_perm_skewPair_even m
    (fun s => 2 * Real.sqrt Real.pi * ((2 * s.val).factorial : ℝ) / (2 : ℝ) ^ (2 * s.val))
    (fun a b => skewPair a.val b.val)
    (fun a b => by
      rw [skewPair_eq]
      split_ifs with h1 h2
      · have : 2 * (a.val / 2) = a.val := by omega
        simp [this]
      · have : 2 * (b.val / 2) = b.val := by omega
        simp [this]
      · rfl)
  rw [hsum]
  have hcancel : (1 / (m.factorial : ℝ)) * ((1 / (2 : ℝ) ^ m) *
      ((m.factorial : ℝ) * (2 : ℝ) ^ m *
        ∏ s : Fin m, (2 * Real.sqrt Real.pi * ((2 * s.val).factorial : ℝ) / (2 : ℝ) ^ (2 * s.val)))) =
      ∏ s : Fin m, (2 * Real.sqrt Real.pi * ((2 * s.val).factorial : ℝ) / (2 : ℝ) ^ (2 * s.val)) := by
    have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [hcancel]
  rw [Finset.prod_congr rfl fun s _ => (gamma_pair_product s.val).symm]
  -- Match ∏ s : Fin m, 2 * Γ(s + 1/2) * Γ(s + 1) = 2^m * ∏ j ∈ Icc 1 (2*m), Γ(j/2)
  have hpow : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_natCast]
  rw [hpow]
  clear hpow hcancel hsum hint_Φ hΦ_sym hΦ_int hΦ_leib Φ hSm_meas hinner hint_p hrew1 hS_eq heMeas_symm merge hmp eMeas fOdd fEven eIdx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show 2 * (m + 1) = 2 * m + 2 by omega,
      Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), pow_succ]
    have h1 : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    have h2 : ((2 * m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 := by push_cast; ring
    rw [h1, h2]
    ring

set_option maxHeartbeats 800000 in
private lemma mehtaIntegral_odd (m : ℕ) :
    mehtaIntegral (2 * m + 1) = (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) *
      ∏ j ∈ Finset.Icc 1 (2 * m + 1), Real.Gamma ((j : ℝ) / 2) := by
  classical
  dsimp [mehtaIntegral]
  simp_rw [integrand_eq_det_fFun]
  -- Split Fin (2*m + 1) ≃ Fin (m + 1) ⊕ Fin m (m+1 even indices x, m odd indices y)
  let eIdx : Fin (2 * m + 1) ≃ Fin (m + 1) ⊕ Fin m :=
    { toFun := fun i => if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      invFun := Sum.elim (fun r => ⟨2 * r.val, by omega⟩) (fun r => ⟨2 * r.val + 1, by omega⟩)
      left_inv := fun i => by by_cases h : i.val % 2 = 0 <;> simp [h] <;> ext <;> simp <;> omega
      right_inv := fun x => by
        rcases x with r | r
        · simp
        · have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * r.val + 1) / 2 = r.val := by omega
          simp [h1, h2] }
  let fEven : {i : Fin (2 * m + 1) // i.val % 2 = 0} ≃ Fin (m + 1) :=
    { toFun := fun i => ⟨i.1.val / 2, by omega⟩
      invFun := fun r => ⟨⟨2 * r.val, by omega⟩, by simp⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun r => Fin.ext (by simp) }
  let fOdd : {i : Fin (2 * m + 1) // ¬ i.val % 2 = 0} ≃ Fin m :=
    { toFun := fun i => ⟨i.1.val / 2, by omega⟩
      invFun := fun r => ⟨⟨2 * r.val + 1, by omega⟩, by simp⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun r => Fin.ext (by simp; omega) }
  let eMeas : (Fin (2 * m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) × (Fin m → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * m + 1) => ℝ) (fun i => i.val % 2 = 0)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) fEven).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) fOdd))
  have hmp : MeasurePreserving eMeas volume (volume.prod volume) := by
    have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (2 * m + 1) => ℝ)
      (fun i => i.val % 2 = 0)
    have h2 := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) fEven).prod
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) fOdd)
    exact h2.comp (by rwa [Measure.volume_eq_prod] at h1)
  let merge : (Fin (m + 1) → ℝ) × (Fin m → ℝ) → (Fin (2 * m + 1) → ℝ) := fun ⟨x, y⟩ i =>
    if h : i.val % 2 = 0 then x ⟨i.val / 2, by omega⟩ else y ⟨i.val / 2, by omega⟩
  have heMeas_symm : ∀ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ), eMeas.symm p = merge p := by
    rintro ⟨x, y⟩
    rw [MeasurableEquiv.symm_apply_eq]
    apply Prod.ext <;> funext r
    · change x r = (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) fEven) (fun a => merge (x, y) a.1) r
      conv_rhs => rw [← fEven.apply_symm_apply r]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp [fEven, merge]
    · change y r = (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) fOdd) (fun a => merge (x, y) a.1) r
      conv_rhs => rw [← fOdd.apply_symm_apply r]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * r.val + 1) / 2 = r.val := by omega
      simp [fOdd, merge, h1, h2]
  have hS_eq : eMeas.symm ⁻¹' {u : Fin (2 * m + 1) → ℝ | StrictMono u} =
      {p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) | StrictMono p.2 ∧
        ∀ r : Fin (m + 1),
          if hlast : r.val = m then
            if hm0 : m = 0 then True else p.2 ⟨m - 1, by omega⟩ < p.1 r
          else if hr0 : r.val = 0 then p.1 r < p.2 ⟨0, by omega⟩
          else p.2 ⟨r.val - 1, by omega⟩ < p.1 r ∧ p.1 r < p.2 ⟨r.val, by omega⟩} := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, heMeas_symm]
    constructor
    · intro hsm
      refine ⟨fun r1 r2 hlt => ?_, fun r => ?_⟩
      · have h := hsm (show (⟨2 * r1.val + 1, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * r2.val + 1, by omega⟩ by
          show 2 * r1.val + 1 < 2 * r2.val + 1; omega)
        have h1 : (2 * r1.val + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * r2.val + 1) % 2 ≠ 0 := by omega
        simpa [merge, h1, h2, show (2 * r1.val + 1) / 2 = r1.val by omega,
          show (2 * r2.val + 1) / 2 = r2.val by omega] using h
      · by_cases hlast : r.val = m
        · rw [dif_pos hlast]
          by_cases hm0 : m = 0
          · rw [dif_pos hm0]; trivial
          · rw [dif_neg hm0]
            have h := hsm (show (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * m, by omega⟩ by
              show 2 * (m - 1) + 1 < 2 * m; omega)
            have h1 : (2 * (m - 1) + 1) % 2 ≠ 0 := by omega
            have hr_eq : (⟨m, by omega⟩ : Fin (m + 1)) = r := Fin.ext hlast.symm
            simpa [merge, h1, show (2 * (m - 1) + 1) / 2 = m - 1 by omega, hr_eq] using h
        · rw [dif_neg hlast]
          by_cases hr0 : r.val = 0
          · rw [dif_pos hr0]
            have h := hsm (show (⟨0, by omega⟩ : Fin (2 * m + 1)) < ⟨1, by omega⟩ by show 0 < 1; omega)
            have hr_eq : (⟨0, by omega⟩ : Fin (m + 1)) = r := Fin.ext hr0.symm
            simpa [merge, hr_eq] using h
          · rw [dif_neg hr0]
            have hlt1 := hsm (show (⟨2 * (r.val - 1) + 1, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * r.val, by omega⟩ by
              show 2 * (r.val - 1) + 1 < 2 * r.val; omega)
            have hlt2 := hsm (show (⟨2 * r.val, by omega⟩ : Fin (2 * m + 1)) < ⟨2 * r.val + 1, by omega⟩ by
              show 2 * r.val < 2 * r.val + 1; omega)
            have h1 : (2 * (r.val - 1) + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * r.val + 1) % 2 ≠ 0 := by omega
            exact ⟨by simpa [merge, h1, show (2 * (r.val - 1) + 1) / 2 = r.val - 1 by omega] using hlt1,
              by simpa [merge, h2, show (2 * r.val + 1) / 2 = r.val by omega] using hlt2⟩
    · rintro ⟨hy, hx⟩ i j hij
      suffices hstep : ∀ a : ℕ, (ha : a + 1 < 2 * m + 1) →
          merge (x, y) ⟨a, by omega⟩ < merge (x, y) ⟨a + 1, ha⟩ by
        have hchain : ∀ d : ℕ, ∀ a : ℕ, (h : a + d < 2 * m + 1) → 0 < d →
            merge (x, y) ⟨a, by omega⟩ < merge (x, y) ⟨a + d, h⟩ := by
          intro d; induction d with
          | zero => intro _ _ hd; omega
          | succ d ih =>
            intro a ha _
            cases d with
            | zero => exact hstep a ha
            | succ d => exact lt_trans (ih a (by omega) (by omega)) (hstep (a + (d + 1)) ha)
        have := hchain (j.val - i.val) i.val (by have := j.isLt; omega) (by omega)
        have hj_eq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin (2 * m + 1)) = j :=
          Fin.ext (by simp; omega)
        rwa [hj_eq] at this
      intro a ha
      by_cases ham : a % 2 = 0
      · have ha1 : (a + 1) % 2 ≠ 0 := by omega
        have hd1 : (a + 1) / 2 = a / 2 := by omega
        simp only [merge, dif_pos ham, dif_neg ha1, hd1]
        have hne_m : a / 2 ≠ m := by omega
        have hr := hx ⟨a / 2, by omega⟩
        rw [dif_neg hne_m] at hr
        by_cases h0 : a / 2 = 0
        · have hfin : (⟨a / 2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext h0
          rw [hfin]; simpa [h0] using hr
        · rw [dif_neg h0] at hr
          exact hr.2
      · have ha1 : (a + 1) % 2 = 0 := by omega
        have hd1 : (a + 1) / 2 = a / 2 + 1 := by omega
        simp only [merge, dif_neg ham, dif_pos ha1, hd1]
        have hr := hx ⟨a / 2 + 1, by omega⟩
        by_cases hlast : a / 2 + 1 = m
        · rw [dif_pos hlast, dif_neg (by omega : m ≠ 0)] at hr
          have hfin : (⟨a / 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hfin]; exact hr
        · rw [dif_neg hlast, dif_neg (by omega : a / 2 + 1 ≠ 0)] at hr
          simpa using hr.1
  -- Rewrite via hmp.symm and Fubini
  have hS_meas : MeasurableSet {u : Fin (2 * m + 1) → ℝ | StrictMono u} := by
    have heq : {u : Fin (2 * m + 1) → ℝ | StrictMono u} =
        ⋂ i : Fin (2 * m + 1), ⋂ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => i < j),
          {u : Fin (2 * m + 1) → ℝ | u i < u j} := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  have hrew1 : ∫ u in {u : Fin (2 * m + 1) → ℝ | StrictMono u},
      (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det =
      ∫ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (Set.indicator {u : Fin (2 * m + 1) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det)) (merge p)
        ∂(volume.prod volume) := by
    rw [← MeasureTheory.integral_indicator hS_meas, ← (hmp.symm).integral_comp']
    simp_rw [heMeas_symm]
  rw [hrew1]
  have hint_p : Integrable (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) =>
      (Set.indicator {u : Fin (2 * m + 1) → ℝ | StrictMono u}
        (fun u => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det)) (merge p))
      (volume.prod volume) := by
    have hint_ind := (integrable_det_fFun (2 * m + 1)).indicator hS_meas
    have hcomp := ((hmp.symm).integrable_comp_emb eMeas.symm.measurableEmbedding).mpr hint_ind
    have heq : (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) =>
        (Set.indicator {u : Fin (2 * m + 1) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det)) (merge p)) =
        (Set.indicator {u : Fin (2 * m + 1) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det)) ∘ eMeas.symm :=
      funext fun p => by simp [heMeas_symm]
    rw [heq]
    exact hcomp
  rw [MeasureTheory.integral_prod_symm _ hint_p]
  let cVec : Fin (2 * m + 1) → ℝ := fun j => ∫ t : ℝ, fFun j.val t
  -- Integrate out x : Fin (m + 1) → ℝ for each fixed y : Fin m → ℝ!
  have hinner : ∀ y : Fin m → ℝ,
      ∫ x : Fin (m + 1) → ℝ,
        (Set.indicator {u : Fin (2 * m + 1) → ℝ | StrictMono u}
          (fun u => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det)) (merge (x, y)) =
      Set.indicator {y : Fin m → ℝ | StrictMono y}
        (fun y => (Matrix.of fun i j : Fin (2 * m + 1) =>
          if h : i.val = 2 * m then cVec j
          else if i.val % 2 = 0 then FFun j.val (y ⟨i.val / 2, by omega⟩)
          else fFun j.val (y ⟨i.val / 2, by omega⟩)).det) y := by
    intro y
    by_cases hy : StrictMono y
    · rw [Set.indicator_of_mem hy]
      let box : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun r : Fin (m + 1) =>
        if hlast : r.val = m then
          if hm0 : m = 0 then Set.univ else Set.Ioi (y ⟨m - 1, by omega⟩)
        else if hr0 : r.val = 0 then Set.Iio (y ⟨0, by omega⟩)
        else Set.Ioo (y ⟨r.val - 1, by omega⟩) (y ⟨r.val, by omega⟩)
      have hbox_eq : ∀ x : Fin (m + 1) → ℝ,
          (Set.indicator {u : Fin (2 * m + 1) → ℝ | StrictMono u}
            (fun u => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det)) (merge (x, y)) =
          Set.indicator box (fun x => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (merge (x, y) i)).det) x := by
        intro x
        have hiff : StrictMono (merge (x, y)) ↔ x ∈ box := by
          have hmem := congrArg (fun S => (x, y) ∈ S) hS_eq
          simp only [Set.mem_preimage, Set.mem_setOf_eq, heMeas_symm, hy, true_and] at hmem
          rw [hmem]
          simp only [box, Set.mem_univ_pi]
          refine forall_congr' fun r => ?_
          split_ifs <;> simp
        by_cases hx : x ∈ box
        · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
      simp_rw [hbox_eq]
      have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun r => by
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_Ioi
        · exact measurableSet_Iio
        · exact measurableSet_Ioo
      rw [MeasureTheory.integral_indicator hbox_meas]
      have hleib : ∀ x : Fin (m + 1) → ℝ,
          (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (merge (x, y) i)).det =
          ∑ σ : Equiv.Perm (Fin (2 * m + 1)), (Equiv.Perm.sign σ : ℝ) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
            (∏ r : Fin (m + 1), fFun (σ ⟨2 * r.val, by omega⟩).val (x r)) := by
        intro x
        rw [det_apply_row]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_assoc]
        congr 1
        simp only [Matrix.of_apply]
        rw [Fintype.prod_equiv eIdx (fun i => fFun (σ i).val (merge (x, y) i))
          (fun z : Fin (m + 1) ⊕ Fin m => match z with
            | Sum.inl r => fFun (σ ⟨2 * r.val, by omega⟩).val (x r)
            | Sum.inr r => fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))]
        · rw [Fintype.prod_sum_type, mul_comm]
        · intro i
          by_cases hmod : i.val % 2 = 0
          · simp only [eIdx, Equiv.coe_fn_mk, dif_pos hmod, merge]
            have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by simp; omega)
            rw [hi]
          · simp only [eIdx, Equiv.coe_fn_mk, dif_neg hmod, merge]
            have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by simp; omega)
            rw [hi]
      simp_rw [hleib]
      have hint_term : ∀ σ : Equiv.Perm (Fin (2 * m + 1)),
          IntegrableOn (fun x : Fin (m + 1) → ℝ =>
            (Equiv.Perm.sign σ : ℝ) *
              (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
              (∏ r : Fin (m + 1), fFun (σ ⟨2 * r.val, by omega⟩).val (x r))) box volume := fun σ => by
        have h1 : Integrable (fun x : Fin (m + 1) → ℝ =>
            ∏ r : Fin (m + 1), fFun (σ ⟨2 * r.val, by omega⟩).val (x r)) volume :=
          MeasureTheory.Integrable.fintype_prod (μ := fun _ => volume)
            fun r => integrable_fFun (σ ⟨2 * r.val, by omega⟩).val
        exact (h1.const_mul _).integrableOn
      rw [MeasureTheory.integral_finset_sum _ (fun σ _ => hint_term σ)]
      have hbox_term : ∀ σ : Equiv.Perm (Fin (2 * m + 1)),
          ∫ x in box, (Equiv.Perm.sign σ : ℝ) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
            (∏ r : Fin (m + 1), fFun (σ ⟨2 * r.val, by omega⟩).val (x r)) =
          (Equiv.Perm.sign σ : ℝ) *
            (∏ r : Fin m, fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) *
            (∏ r : Fin (m + 1),
              if hlast : r.val = m then
                if hm0 : m = 0 then cVec (σ ⟨2 * r.val, by omega⟩)
                else cVec (σ ⟨2 * r.val, by omega⟩) - FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨m - 1, by omega⟩)
              else if hr0 : r.val = 0 then FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨0, by omega⟩)
              else FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨r.val, by omega⟩) -
                FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨r.val - 1, by omega⟩)) := by
        intro σ
        rw [MeasureTheory.integral_const_mul]
        congr 1
        dsimp only [box]
        rw [setIntegral_univ_pi_volume _ (fun r => by
          split_ifs
          · exact MeasurableSet.univ
          · exact measurableSet_Ioi
          · exact measurableSet_Iio
          · exact measurableSet_Ioo)]
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hlast : r.val = m
        · rw [dif_pos hlast, dif_pos hlast]
          by_cases hm0 : m = 0
          · rw [dif_pos hm0, dif_pos hm0, MeasureTheory.setIntegral_univ]
          · rw [dif_neg hm0, dif_neg hm0]
            dsimp [cVec, FFun]
            have hadd := intervalIntegral.integral_Iic_add_Ioi (b := y ⟨m - 1, by omega⟩)
              (integrable_fFun (σ ⟨2 * r.val, by omega⟩).val).integrableOn
              (integrable_fFun (σ ⟨2 * r.val, by omega⟩).val).integrableOn
            linarith
        · rw [dif_neg hlast, dif_neg hlast]
          by_cases hr0 : r.val = 0
          · rw [dif_pos hr0, dif_pos hr0, FFun, MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
          · rw [dif_neg hr0, dif_neg hr0]
            have hlt : y ⟨r.val - 1, by omega⟩ ≤ y ⟨r.val, by omega⟩ :=
              le_of_lt (hy (show (⟨r.val - 1, by omega⟩ : Fin m) < ⟨r.val, by omega⟩ by
                show r.val - 1 < r.val; omega))
            rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlt]
            dsimp [FFun]
            have hadd := intervalIntegral.integral_Iic_sub_Iic
              (a := y ⟨r.val - 1, by omega⟩) (b := y ⟨r.val, by omega⟩)
              (integrable_fFun (σ ⟨2 * r.val, by omega⟩).val).integrableOn
              (integrable_fFun (σ ⟨2 * r.val, by omega⟩).val).integrableOn
            linarith
      simp_rw [hbox_term]
      rw [← det_row_telescope_odd m (fun j r => FFun j.val (y r)) (fun j r => fFun j.val (y r)) cVec]
      rw [det_apply_row]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_assoc]
      congr 1
      symm
      rw [Fintype.prod_equiv eIdx _ (fun z : Fin (m + 1) ⊕ Fin m => match z with
        | Sum.inl r =>
          if hlast : r.val = m then
            if hm0 : m = 0 then cVec (σ ⟨2 * r.val, by omega⟩)
            else cVec (σ ⟨2 * r.val, by omega⟩) - FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨m - 1, by omega⟩)
          else if hr0 : r.val = 0 then FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨0, by omega⟩)
          else FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨r.val, by omega⟩) -
            FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨r.val - 1, by omega⟩)
        | Sum.inr r => fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))]
      · rw [Fintype.prod_sum_type, mul_comm]
      · intro i
        by_cases hmod : i.val % 2 = 0
        · simp only [eIdx, Equiv.coe_fn_mk, dif_pos hmod, Matrix.of_apply]
          have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by simp; omega)
          rw [hi]
          by_cases hlast : i.val = 2 * m
          · have hlast' : i.val / 2 = m := by omega
            simp only [dif_pos hlast, dif_pos hlast']
            by_cases hm0 : m = 0 <;> simp [hm0, hi]
          · have hlast' : i.val / 2 ≠ m := by omega
            simp only [dif_neg hlast, dif_neg hlast', dif_pos hmod]
            by_cases hi0 : i.val / 2 = 0
            · have hfin : (⟨i.val / 2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hi0
              simp only [dif_pos hi0, hi, hfin]
            · simp only [dif_neg hi0, hi]
        · simp only [eIdx, Equiv.coe_fn_mk, dif_neg hmod, Matrix.of_apply]
          have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by simp; omega)
          have hne : i.val ≠ 2 * m := by omega
          simp [hi, dif_neg hne, if_neg hmod]
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ x : Fin (m + 1) → ℝ,
          (Set.indicator {u : Fin (2 * m + 1) → ℝ | StrictMono u}
            (fun u => (Matrix.of fun i j : Fin (2 * m + 1) => fFun j.val (u i)).det)) (merge (x, y)) = 0 := by
        intro x
        refine Set.indicator_of_notMem ?_ _
        intro hsm
        have hmem := congrArg (fun S => (x, y) ∈ S) hS_eq
        simp only [Set.mem_preimage, Set.mem_setOf_eq, heMeas_symm] at hmem
        exact hy (hmem.mp hsm).1
      simp [hzero]
  simp_rw [hinner]
  have hSm_meas : MeasurableSet {y : Fin m → ℝ | StrictMono y} := by
    have heq : {y : Fin m → ℝ | StrictMono y} =
        ⋂ i : Fin m, ⋂ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          {y : Fin m → ℝ | y i < y j} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  rw [MeasureTheory.integral_indicator hSm_meas]
  let Φ : (Fin m → ℝ) → ℝ := fun y =>
    (Matrix.of fun i j : Fin (2 * m + 1) =>
      if h : i.val = 2 * m then cVec j
      else if i.val % 2 = 0 then FFun j.val (y ⟨i.val / 2, by omega⟩)
      else fFun j.val (y ⟨i.val / 2, by omega⟩)).det
  have hΦ_leib : ∀ y : Fin m → ℝ, Φ y =
      ∑ σ : Equiv.Perm (Fin (2 * m + 1)), (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
        ∏ r : Fin m, (FFun (σ ⟨2 * r.val, by omega⟩).val (y r) *
          fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) := by
    intro y
    dsimp [Φ]
    rw [det_apply_row]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_assoc]
    congr 1
    simp only [Matrix.of_apply]
    rw [Fintype.prod_equiv eIdx _ (fun z : Fin (m + 1) ⊕ Fin m => match z with
      | Sum.inl r => if h : r.val = m then cVec (σ (Fin.last (2 * m)))
          else FFun (σ ⟨2 * r.val, by omega⟩).val (y ⟨r.val, by omega⟩)
      | Sum.inr r => fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))]
    · rw [Fintype.prod_sum_type, Fin.prod_univ_castSucc]
      simp only [Fin.val_last, ↓reduceDIte, Fin.coe_castSucc]
      have hne : ∀ r : Fin m, r.val ≠ m := fun r => ne_of_lt r.isLt
      simp_rw [dif_neg (hne _)]
      rw [mul_comm _ (cVec _), mul_assoc, Finset.prod_mul_distrib]
    · intro i
      by_cases hmod : i.val % 2 = 0
      · simp only [eIdx, Equiv.coe_fn_mk, dif_pos hmod]
        by_cases hlast : i.val = 2 * m
        · have hlast' : i.val / 2 = m := by omega
          simp only [dif_pos hlast, dif_pos hlast']
          have hi : i = Fin.last (2 * m) := Fin.ext hlast
          rw [hi]
        · have hlast' : i.val / 2 ≠ m := by omega
          simp only [dif_neg hlast, dif_neg hlast', if_pos hmod]
          have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by simp; omega)
          rw [hi]
      · simp only [eIdx, Equiv.coe_fn_mk, dif_neg hmod]
        have hne : i.val ≠ 2 * m := by omega
        have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by simp; omega)
        rw [dif_neg hne, if_neg hmod, hi]
  have hΦ_int : Integrable Φ := by
    change Integrable (fun y => Φ y)
    simp_rw [hΦ_leib]
    refine integrable_finset_sum _ fun σ _ => (MeasureTheory.Integrable.fintype_prod fun r =>
      integrable_FFun_mul_fFun _ _).const_mul _
  have hΦ_sym : ∀ (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), Φ (y ∘ τ) = Φ y := by
    intro τ y
    let στ : Equiv.Perm (Fin (2 * m + 1)) := embFinSucc (2 * m) (blockPerm m τ (fun _ => false))
    have hsign1 : Equiv.Perm.sign στ = 1 := by
      dsimp only [στ]
      rw [embFinSucc_sign]
      have h := blockPerm_sign m τ (fun _ => false)
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one] at h
      have hz : ((Equiv.Perm.sign (blockPerm m τ (fun _ => false)) : ℤˣ) : ℤ) = 1 := by exact_mod_cast h
      exact Units.ext hz
    have hsub : (Matrix.of fun i j : Fin (2 * m + 1) =>
        if h : i.val = 2 * m then cVec j
        else if i.val % 2 = 0 then FFun j.val ((y ∘ τ) ⟨i.val / 2, by omega⟩)
        else fFun j.val ((y ∘ τ) ⟨i.val / 2, by omega⟩)) =
        (Matrix.of fun i j : Fin (2 * m + 1) =>
          if h : i.val = 2 * m then cVec j
          else if i.val % 2 = 0 then FFun j.val (y ⟨i.val / 2, by omega⟩)
          else fFun j.val (y ⟨i.val / 2, by omega⟩)).submatrix στ id := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq]
      by_cases hlast : i.val = 2 * m
      · have hστ : στ i = Fin.last (2 * m) := by
          simp only [στ, embFinSucc, Equiv.coe_fn_mk, dif_neg (show ¬ i.val < 2 * m by omega)]
        rw [hστ]
        simp only [Matrix.of_apply, dif_pos hlast, Fin.val_last, ↓reduceDIte]
      · have hlt : i.val < 2 * m := by have := i.isLt; omega
        let r : Fin m := ⟨i.val / 2, by omega⟩
        by_cases hmod : i.val % 2 = 0
        · have hστ : στ i = (⟨2 * (τ r).val, by omega⟩ : Fin (2 * m + 1)) := by
            have hi : (⟨i.val, hlt⟩ : Fin (2 * m)) = ⟨2 * r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
            simp only [στ, embFinSucc, Equiv.coe_fn_mk, dif_pos hlt, hi, blockPerm_apply_even,
              Bool.false_eq_true, ↓reduceIte]
            exact Fin.ext rfl
          rw [hστ]
          have hfin : (⟨(2 * (τ r).val) / 2, by omega⟩ : Fin m) = τ r := Fin.ext (by simp)
          simp only [Matrix.of_apply, Function.comp_apply, dif_neg hlast, if_pos hmod,
            show 2 * (τ r).val ≠ 2 * m by omega, ↓reduceDIte, Nat.mul_mod_right, ↓reduceIte, hfin]
          rfl
        · have hστ : στ i = (⟨2 * (τ r).val + 1, by omega⟩ : Fin (2 * m + 1)) := by
            have hi : (⟨i.val, hlt⟩ : Fin (2 * m)) = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
            simp only [στ, embFinSucc, Equiv.coe_fn_mk, dif_pos hlt, hi, blockPerm_apply_odd,
              Bool.false_eq_true, ↓reduceIte]
            exact Fin.ext rfl
          rw [hστ]
          have h1 : (2 * (τ r).val + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * (τ r).val + 1) / 2 = (τ r).val := by omega
          have hfin : (⟨(2 * (τ r).val + 1) / 2, by omega⟩ : Fin m) = τ r := Fin.ext h2
          simp only [Matrix.of_apply, Function.comp_apply, dif_neg hlast, if_neg hmod,
            show 2 * (τ r).val + 1 ≠ 2 * m by omega, ↓reduceDIte, if_neg h1, hfin]
          rfl
    dsimp only [Φ]
    rw [hsub, Matrix.det_permute, hsign1, Units.val_one, Int.cast_one, one_mul]
  change ∫ y in {y : Fin m → ℝ | StrictMono y}, Φ y = _
  rw [integral_strictMono_of_perm_invariant Φ hΦ_int hΦ_sym]
  -- Compute ∫ y, Φ y via Leibniz + Fubini + pairing σ ↔ σ ∘ (2r, 2r+1) on the first 2m indices!
  have hint_Φ : ∫ y : Fin m → ℝ, Φ y =
      (1 / (2 : ℝ) ^ m) * ∑ σ : Equiv.Perm (Fin (2 * m + 1)),
        (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
          ∏ r : Fin m, skewPair (σ ⟨2 * r.val, by omega⟩).val (σ ⟨2 * r.val + 1, by omega⟩).val := by
    simp_rw [hΦ_leib]
    have hint_σ : ∀ σ : Equiv.Perm (Fin (2 * m + 1)),
        Integrable (fun y : Fin m → ℝ => (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
          ∏ r : Fin m, (FFun (σ ⟨2 * r.val, by omega⟩).val (y r) *
            fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r))) volume := fun σ =>
      (MeasureTheory.Integrable.fintype_prod fun r => integrable_FFun_mul_fFun _ _).const_mul _
    rw [MeasureTheory.integral_finset_sum _ fun σ _ => hint_σ σ]
    have hterm_int : ∀ σ : Equiv.Perm (Fin (2 * m + 1)),
        ∫ y : Fin m → ℝ, (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
          ∏ r : Fin m, (FFun (σ ⟨2 * r.val, by omega⟩).val (y r) *
            fFun (σ ⟨2 * r.val + 1, by omega⟩).val (y r)) =
        (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
          ∏ r : Fin m, ∫ t : ℝ, FFun (σ ⟨2 * r.val, by omega⟩).val t *
            fFun (σ ⟨2 * r.val + 1, by omega⟩).val t := fun σ => by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (r : Fin m) (t : ℝ) => FFun (σ ⟨2 * r.val, by omega⟩).val t * fFun (σ ⟨2 * r.val + 1, by omega⟩).val t)
    simp_rw [hterm_int]
    let B : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ := fun a b => ∫ t : ℝ, FFun a.val t * fFun b.val t
    have hskew : ∀ a b, skewPair a.val b.val = B a b - B b a := fun a b => by
      dsimp [skewPair, B]
      exact integral_sub (integrable_FFun_mul_fFun _ _) (integrable_FFun_mul_fFun _ _)
    have havg : (2 : ℝ) ^ m * ∑ σ : Equiv.Perm (Fin (2 * m + 1)),
          (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
            ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) =
        ∑ σ : Equiv.Perm (Fin (2 * m + 1)),
          (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
            ∏ r : Fin m, (B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) -
              B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)) := by
      have hexp : ∀ σ : Equiv.Perm (Fin (2 * m + 1)),
          (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
            ∏ r : Fin m, (B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) -
              B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)) =
          ∑ ε : Fin m → Bool, (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
            ∏ r : Fin m, if ε r then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
              else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
        intro σ
        rw [← Finset.mul_sum]; congr 1
        have h1 : (∏ r : Fin m, (B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) -
              B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩))) =
            ∏ r : Fin m, ∑ b : Bool, (if b then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
              else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) :=
          Finset.prod_congr rfl fun r _ => by simp [sub_eq_add_neg, add_comm]
        rw [h1, Fintype.prod_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hconst_ε : ∀ ε : Fin m → Bool,
          ∑ σ : Equiv.Perm (Fin (2 * m + 1)), (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
            ∏ r : Fin m, (if ε r then -B (σ ⟨2 * r.val + 1, by omega⟩) (σ ⟨2 * r.val, by omega⟩)
              else B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)) =
          ∑ σ : Equiv.Perm (Fin (2 * m + 1)), (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
            ∏ r : Fin m, B (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
        intro ε
        let sw : Equiv.Perm (Fin (2 * m + 1)) := embFinSucc (2 * m) (blockPerm m 1 ε)
        have hsw_last : sw (Fin.last (2 * m)) = Fin.last (2 * m) := by
          simp [sw, embFinSucc]
        have hsw_sign : (Equiv.Perm.sign sw : ℝ) = ∏ r : Fin m, if ε r then (-1 : ℝ) else 1 := by
          dsimp only [sw]
          rw [embFinSucc_sign]
          exact blockPerm_sign m 1 ε
        refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ => ?_
        simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul, hsw_sign,
          Equiv.Perm.mul_apply, hsw_last]
        have hrearr : (Equiv.Perm.sign σ : ℝ) * (∏ r : Fin m, if ε r then (-1 : ℝ) else 1) *
            cVec (σ (Fin.last (2 * m))) *
            ∏ r : Fin m, B (σ (sw ⟨2 * r.val, by omega⟩)) (σ (sw ⟨2 * r.val + 1, by omega⟩)) =
            (Equiv.Perm.sign σ : ℝ) * cVec (σ (Fin.last (2 * m))) *
            ((∏ r : Fin m, if ε r then (-1 : ℝ) else 1) *
              ∏ r : Fin m, B (σ (sw ⟨2 * r.val, by omega⟩)) (σ (sw ⟨2 * r.val + 1, by omega⟩))) := by ring
        rw [hrearr, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        have hlt1 : 2 * r.val < 2 * m := by omega
        have hlt2 : 2 * r.val + 1 < 2 * m := by omega
        have hsw1 : sw ⟨2 * r.val, by omega⟩ = ((blockPerm m 1 ε) ⟨2 * r.val, hlt1⟩).castSucc := by
          simp only [sw, embFinSucc, Equiv.coe_fn_mk, dif_pos hlt1]
        have hsw2 : sw ⟨2 * r.val + 1, by omega⟩ = ((blockPerm m 1 ε) ⟨2 * r.val + 1, hlt2⟩).castSucc := by
          simp only [sw, embFinSucc, Equiv.coe_fn_mk, dif_pos hlt2]
        rw [hsw1, hsw2, blockPerm_apply_even, blockPerm_apply_odd]
        cases hε : ε r <;> simp [hε]
      simp_rw [hconst_ε]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hskew]
    rw [← havg]
    dsimp only [B]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [hint_Φ]
  have hsum := sum_perm_skewPair_odd m
    (fun s => 2 * Real.sqrt Real.pi * ((2 * s.val).factorial : ℝ) / (2 : ℝ) ^ (2 * s.val))
    cVec
    (fun a b => skewPair a.val b.val)
    (fun a b => by
      rw [skewPair_eq]
      by_cases h1 : a.val % 2 = 0 ∧ b.val = a.val + 1
      · rw [if_pos h1]
        have hlt : a.val < 2 * m := by have := b.isLt; omega
        rw [dif_pos ⟨h1.1, h1.2, hlt⟩]
        have : 2 * (a.val / 2) = a.val := by omega
        simp [this]
      · rw [if_neg h1]
        by_cases h2 : b.val % 2 = 0 ∧ a.val = b.val + 1
        · rw [if_pos h2]
          have hlt : b.val < 2 * m := by have := a.isLt; omega
          rw [dif_neg (by omega), dif_pos ⟨h2.1, h2.2, hlt⟩]
          have : 2 * (b.val / 2) = b.val := by omega
          simp [this]
        · rw [if_neg h2, dif_neg (by omega), dif_neg (by omega)])
  rw [hsum]
  have hc_last : cVec (Fin.last (2 * m)) = Real.sqrt 2 * Real.Gamma ((m : ℝ) + 1 / 2) := by
    dsimp [cVec, fFun, basisPoly]
    simp only [Fin.val_last, Nat.mul_mod_right, ↓reduceIte]
    exact integral_hermP_even_half_exp m
  rw [hc_last]
  have hcancel : (1 / (m.factorial : ℝ)) * ((1 / (2 : ℝ) ^ m) *
      ((m.factorial : ℝ) * (2 : ℝ) ^ m * (Real.sqrt 2 * Real.Gamma ((m : ℝ) + 1 / 2)) *
        ∏ s : Fin m, (2 * Real.sqrt Real.pi * ((2 * s.val).factorial : ℝ) / (2 : ℝ) ^ (2 * s.val)))) =
      Real.sqrt 2 * Real.Gamma ((m : ℝ) + 1 / 2) *
        ∏ s : Fin m, (2 * Real.sqrt Real.pi * ((2 * s.val).factorial : ℝ) / (2 : ℝ) ^ (2 * s.val)) := by
    have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [hcancel]
  rw [Finset.prod_congr rfl fun s _ => (gamma_pair_product s.val).symm]
  have hpow : (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) = Real.sqrt 2 * (2 : ℝ) ^ m := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_div,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_comm]
  rw [hpow, Finset.prod_Icc_succ_top (by omega)]
  have hlast_g : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  rw [hlast_g]
  have heven_prod : ∏ s : Fin m, (2 * Real.Gamma ((s : ℝ) + 1 / 2) * Real.Gamma ((s : ℝ) + 1)) =
      (2 : ℝ) ^ m * ∏ j ∈ Finset.Icc 1 (2 * m), Real.Gamma ((j : ℝ) / 2) := by
    clear hlast_g hpow hcancel hsum hint_Φ hΦ_sym hΦ_int hΦ_leib Φ hSm_meas hinner hint_p hrew1 hS_meas hS_eq heMeas_symm merge hmp eMeas fOdd fEven eIdx cVec hc_last
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, show 2 * (m + 1) = 2 * m + 2 by omega,
        Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), pow_succ]
      have h1 : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
      have h2 : ((2 * m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 := by push_cast; ring
      rw [h1, h2]; ring
  rw [heven_prod]; ring

private lemma mehtaIntegral_eq (k : ℕ) :
    mehtaIntegral k = (2 : ℝ) ^ ((k : ℝ) / 2) * ∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega]
    exact mehtaIntegral_even m
  · exact mehtaIntegral_odd m

-- 2.7: Hyperplane integral I_k and its exact relation M_k = √(2 * π * k) * I_k!
private def extendZero {k : ℕ} (hk : 2 ≤ k) (u : Fin (k - 1) → ℝ) : Fin k → ℝ :=
  fun i => if h : i.val < k - 1 then u ⟨i.val, h⟩ else -∑ j : Fin (k - 1), u j

private lemma sum_extendZero {k : ℕ} (hk : 2 ≤ k) (u : Fin (k - 1) → ℝ) :
    ∑ i : Fin k, extendZero hk u i = 0 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have h1 : ∑ i : Fin k, extendZero hk u i =
      (∑ j : Fin (k - 1), extendZero hk u ⟨j.val, by omega⟩) + extendZero hk u ⟨k - 1, by omega⟩ := by
    let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq.symm
    rw [← Fintype.sum_equiv e (fun i => extendZero hk u (e i)) (extendZero hk u) (fun _ => rfl)]
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [h1]
  simp [extendZero]

private noncomputable def hyperplaneIntegral {k : ℕ} (hk : 2 ≤ k) : ℝ :=
  ∫ u in {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)},
    descVandermonde (extendZero hk u) *
      Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2)

private lemma hyperplaneIntegral_eq {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (2 * Real.pi * (k : ℝ)) * hyperplaneIntegral hk = mehtaIntegral k := by
  -- Step 1: Reverse coordinates in mehtaIntegral k: StrictMono + ascVandermonde = StrictAnti + descVandermonde!
  let revIdx : Equiv.Perm (Fin k) := Fin.revPerm
  let eRev : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) revIdx
  have hmp_rev : MeasurePreserving eRev volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) revIdx
  have hmehta_rev : mehtaIntegral k =
      ∫ v in {v : Fin k → ℝ | StrictAnti v},
        descVandermonde v * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (v i) ^ 2) := by
    dsimp [mehtaIntegral]
    have he : ∀ v : Fin k → ℝ, ∀ i : Fin k, eRev v i = v (Fin.rev i) := fun v i => by
      dsimp [eRev]
      conv_lhs => rw [← revIdx.apply_symm_apply i]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp [revIdx]
    have hpre : {v : Fin k → ℝ | StrictAnti v} = eRev ⁻¹' {u : Fin k → ℝ | StrictMono u} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · intro hv i j hij; rw [he, he]; exact hv (Fin.rev_lt_rev.mpr hij)
      · intro hu i j hij
        have := hu (Fin.rev_lt_rev.mpr hij)
        simpa [he] using this
    rw [hpre, ← hmp_rev.setIntegral_preimage_emb eRev.measurableEmbedding]
    refine MeasureTheory.setIntegral_congr_fun (by
      rw [← hpre]
      have heq : {v : Fin k → ℝ | StrictAnti v} =
          ⋂ i : Fin k, ⋂ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            {v : Fin k → ℝ | v j < v i} := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_apply j) (continuous_apply i)).measurableSet) fun v _ => ?_
    have hsum_eq : ∑ i : Fin k, (eRev v i) ^ 2 = ∑ i : Fin k, (v i) ^ 2 := by
      simp_rw [he]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
    have hvd_eq : ascVandermonde (eRev v) = descVandermonde v := by
      dsimp [ascVandermonde, descVandermonde]
      simp_rw [he]
      -- Biject pairs (i < j) with (rev j < rev i) via (i, j) ↦ (rev j, rev i)
      let P1 : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 < p.2)
      have h1 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            (v (Fin.rev j) - v (Fin.rev i))) =
          ∏ p ∈ P1, (v (Fin.rev p.2) - v (Fin.rev p.1)) := by
        rw [Finset.prod_filter, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_filter]
      have h2 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (v i - v j)) =
          ∏ p ∈ P1, (v p.1 - v p.2) := by
        rw [Finset.prod_filter, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_filter]
      rw [h1, h2]
      refine Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Fin.rev_lt_rev.mpr hp
      · intro p1 _ p2 _ heq
        exact Prod.ext (Fin.rev_injective (congrArg Prod.snd heq))
          (Fin.rev_injective (congrArg Prod.fst heq))
      · intro q hq
        simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(Fin.rev q.2, Fin.rev q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hq⟩, by simp⟩
      · intro p _; rfl
    rw [hsum_eq, hvd_eq]
  -- Step 2: Apply linear map L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) sending (u, t) ↦ extendZero u + t • 1!
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i =>
        if h : i.val < k - 1 then x i + x ⟨k - 1, by omega⟩
        else (-∑ j : Fin (k - 1), x ⟨j.val, by omega⟩) + x ⟨k - 1, by omega⟩
      map_add' := fun x y => by
        ext i; by_cases h : i.val < k - 1 <;> simp [h, Finset.sum_add_distrib] <;> ring
      map_smul' := fun c x => by
        ext i; by_cases h : i.val < k - 1
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos h]; ring
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg h, ← Finset.mul_sum]; ring }
  -- Compute LinearMap.det L = k!
  have hL_det : LinearMap.det L = (k : ℝ) := by
    let M : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix (Pi.basisFun ℝ (Fin k)) (Pi.basisFun ℝ (Fin k)) L
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin k))]
    change M.det = (k : ℝ)
    have hM : ∀ r c : Fin k, M r c =
        if r.val < k - 1 then (if r = c then 1 else 0) + (if c.val = k - 1 then 1 else 0)
        else (if c.val < k - 1 then -1 else 0) + (if c.val = k - 1 then 1 else 0) := by
      intro r c
      have hMc : M r c = L (Pi.single c (1 : ℝ)) r := by
        simp [M, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      rw [hMc]
      dsimp [L]
      by_cases hr : r.val < k - 1
      · rw [dif_pos hr, if_pos hr]
        have h1 : (Pi.single c (1 : ℝ) : Fin k → ℝ) r = if r = c then 1 else 0 := by
          by_cases hrc : r = c
          · subst hrc; simp [Pi.single_eq_same]
          · simp [hrc, Pi.single_eq_of_ne hrc]
        have h2 : (Pi.single c (1 : ℝ) : Fin k → ℝ) ⟨k - 1, by omega⟩ =
            if c.val = k - 1 then 1 else 0 := by
          by_cases hc : c.val = k - 1
          · rw [if_pos hc, show (⟨k - 1, by omega⟩ : Fin k) = c from Fin.ext hc.symm, Pi.single_eq_same]
          · rw [if_neg hc, Pi.single_eq_of_ne (fun h => hc (congrArg Fin.val h).symm)]
        rw [h1, h2]
      · rw [dif_neg hr, if_neg hr]
        have hsum : ∑ t : Fin (k - 1), (Pi.single c (1 : ℝ) : Fin k → ℝ) ⟨t.val, by omega⟩ =
            if c.val < k - 1 then 1 else 0 := by
          by_cases hc : c.val < k - 1
          · rw [if_pos hc, Finset.sum_eq_single ⟨c.val, hc⟩]
            · rw [show (⟨c.val, by omega⟩ : Fin k) = c from Fin.ext rfl, Pi.single_eq_same]
            · intro t _ hne
              have hne' : (⟨t.val, by omega⟩ : Fin k) ≠ c := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
              exact Pi.single_eq_of_ne hne' 1
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hc]
            refine Finset.sum_eq_zero fun t _ => ?_
            have hne' : (⟨t.val, by omega⟩ : Fin k) ≠ c := fun h => hc (by have := congrArg Fin.val h; simp at this; omega)
            exact Pi.single_eq_of_ne hne' 1
        rw [hsum]
        have h2 : (Pi.single c (1 : ℝ) : Fin k → ℝ) ⟨k - 1, by omega⟩ =
            if c.val = k - 1 then 1 else 0 := by
          by_cases hc : c.val = k - 1
          · rw [if_pos hc, show (⟨k - 1, by omega⟩ : Fin k) = c from Fin.ext hc.symm, Pi.single_eq_same]
          · rw [if_neg hc, Pi.single_eq_of_ne (fun h => hc (congrArg Fin.val h).symm)]
        rw [h2]; split_ifs <;> ring
    -- Multiply on left by unit lower-triangular E adding rows 0..k-2 to row k-1!
    let E : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i r =>
      if i = r then 1 else if i.val = k - 1 ∧ r.val < k - 1 then 1 else 0
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular E (fun i j hij => by
        have hij' : i.val < j.val := hij
        dsimp [E]; rw [if_neg (by intro h; subst h; omega), if_neg (by intro ⟨h1, _⟩; have := j.isLt; omega)])]
      exact Finset.prod_eq_one fun i _ => by simp [E]
    have hEM_tri : (E * M).BlockTriangular id := by
      intro i j hlt
      simp only [Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hi : i.val = k - 1
      · have hlt' : j.val < i.val := hlt
        have hj : j.val < k - 1 := by omega
        have hsum : ∑ r : Fin k, (if i = r then (1 : ℝ) else if i.val = k - 1 ∧ r.val < k - 1 then 1 else 0) * M r j =
            ∑ r : Fin k, M r j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hir : i = r
          · rw [if_pos hir, one_mul]
          · have hr : r.val < k - 1 := by have := r.isLt; have : r.val ≠ k - 1 := fun h => hir (Fin.ext (by omega)); omega
            rw [if_neg hir, if_pos ⟨hi, hr⟩, one_mul]
        rw [hsum]
        simp_rw [hM _ j]
        have hjne : j.val ≠ k - 1 := by omega
        simp only [hj, hjne, ↓reduceIte, add_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
        simp only [lt_self_iff_false, ↓reduceIte]
        have hrest : ∑ r ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k),
            (if r.val < k - 1 then if r = j then (1 : ℝ) else 0 else -1) = 1 := by
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro r hr hne
            have hrlt : r.val < k - 1 := by
              have hne' := (Finset.mem_erase.mp hr).1
              have := r.isLt
              have : r.val ≠ k - 1 := fun h => hne' (Fin.ext h)
              omega
            simp [hrlt, hne]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨fun heq => hjne (congrArg Fin.val heq), Finset.mem_univ j⟩) h
        rw [hrest]; ring
      · have hilt : i.val < k - 1 := by have := i.isLt; omega
        have hsum : ∑ r : Fin k, (if i = r then (1 : ℝ) else if i.val = k - 1 ∧ r.val < k - 1 then 1 else 0) * M r j =
            M i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro r _ hne; rw [if_neg hne.symm, if_neg (by intro ⟨h1, _⟩; exact hi h1), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hlt' : j.val < i.val := hlt
        rw [hsum, hM i j, if_pos hilt, if_neg (by intro h; subst h; omega), if_neg (by omega), add_zero]
    have hEM_diag : ∀ i : Fin k, (E * M) i i = if i.val = k - 1 then (k : ℝ) else 1 := by
      intro i
      simp only [Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hi : i.val = k - 1
      · rw [if_pos hi]
        have hsum : ∑ r : Fin k, (if i = r then (1 : ℝ) else if i.val = k - 1 ∧ r.val < k - 1 then 1 else 0) * M r i =
            ∑ r : Fin k, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hir : i = r
          · rw [if_pos hir, one_mul, hM r i, ← hir, if_neg (by omega), if_neg (by omega), if_pos hi, zero_add]
          · have hr : r.val < k - 1 := by have := r.isLt; have : r.val ≠ k - 1 := fun h => hir (Fin.ext (by omega)); omega
            rw [if_neg hir, if_pos ⟨hi, hr⟩, one_mul, hM r i, if_pos hr, if_neg (Ne.symm hir), if_pos hi, zero_add]
        rw [hsum]; simp
      · rw [if_neg hi]
        have hilt : i.val < k - 1 := by have := i.isLt; omega
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, one_mul, hM i i, if_pos hilt, if_pos rfl, if_neg hi, add_zero]
        · intro r _ hne; rw [if_neg hne.symm, if_neg (by intro ⟨h1, _⟩; exact hi h1), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
    have hdet_EM : (E * M).det = (k : ℝ) := by
      rw [Matrix.det_of_isUpperTriangular hEM_tri]
      simp_rw [hEM_diag]
      rw [Finset.prod_eq_single (⟨k - 1, by omega⟩ : Fin k)]
      · simp
      · intro i _ hne; rw [if_neg (fun h => hne (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.det_mul, hE_det, one_mul] at hdet_EM
    exact hdet_EM
  -- Change of variables v = L x via map_linearMap_addHaar_eq_smul_addHaar!
  have hL_det_ne : LinearMap.det L ≠ 0 := by rw [hL_det]; positivity
  let Φ : (Fin k → ℝ) → ℝ := Set.indicator {v : Fin k → ℝ | StrictAnti v}
    (fun v => descVandermonde v * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (v i) ^ 2))
  have hmeas_SA : MeasurableSet {v : Fin k → ℝ | StrictAnti v} := by
    have heq : {v : Fin k → ℝ | StrictAnti v} =
        ⋂ i : Fin k, ⋂ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          {v : Fin k → ℝ | v j < v i} := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_lt (continuous_apply j) (continuous_apply i)).measurableSet
  have hΦ_meas : AEStronglyMeasurable Φ (Measure.map L volume) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL_det_ne]
    refine AEStronglyMeasurable.smul_measure ?_ _
    refine (Continuous.aestronglyMeasurable ?_).indicator hmeas_SA
    have hvd : Continuous (descVandermonde (k := k)) := by
      unfold descVandermonde; fun_prop
    exact hvd.mul (by fun_prop)
  have hchg : ∫ v : Fin k → ℝ, Φ v = (k : ℝ) * ∫ x : Fin k → ℝ, Φ (L x) := by
    have h1 := MeasureTheory.integral_map L.continuous_of_finiteDimensional.measurable.aemeasurable hΦ_meas
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL_det_ne,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      hL_det, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < k), smul_eq_mul] at h1
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp at h1 ⊢
    linarith
  rw [hmehta_rev, ← MeasureTheory.integral_indicator hmeas_SA]
  change _ = ∫ v : Fin k → ℝ, Φ v
  rw [hchg]
  -- Split x : Fin k → ℝ into (u : Fin (k - 1) → ℝ, t : ℝ) via finCongr + piFinSuccAbove!
  have hk_eq : (k - 1) + 1 = k := by omega
  let eSplit : (Fin k → ℝ) ≃ᵐ (Fin (k - 1) → ℝ) × ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hk_eq).symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((k - 1) + 1) => ℝ) (Fin.last (k - 1))).trans
        (MeasurableEquiv.prodComm))
  have hmp_split : MeasurePreserving eSplit volume (volume.prod volume) := by
    have h1 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finCongr hk_eq).symm
    have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin ((k - 1) + 1) => ℝ) (Fin.last (k - 1))
    have h3 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := Fin (k - 1) → ℝ))
        (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
    have h2' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((k - 1) + 1) => ℝ) (Fin.last (k - 1)))
        volume (volume.prod volume) := by
      rwa [Measure.volume_eq_prod] at h2
    exact h3.comp (h2'.comp h1)
  have hsplit_L : ∀ (u : Fin (k - 1) → ℝ) (t : ℝ),
      L (eSplit.symm (u, t)) = fun i : Fin k => extendZero hk u i + t := by
    intro u t; ext i
    let w : Fin k → ℝ := fun j => if h : j.val < k - 1 then u ⟨j.val, h⟩ else t
    have hw : eSplit.symm (u, t) = w := by
      rw [MeasurableEquiv.symm_apply_eq]
      have hpi : ∀ y : Fin ((k - 1) + 1),
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hk_eq).symm w) y = w (finCongr hk_eq y) := fun y => by
        conv_lhs => rw [← (finCongr hk_eq).symm_apply_apply y]
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
      apply Prod.ext
      · ext j
        change u j = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hk_eq).symm w) ((Fin.last (k - 1)).succAbove j)
        rw [Fin.succAbove_last, hpi]
        simp [w, j.isLt]
      · change t = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hk_eq).symm w) (Fin.last (k - 1))
        rw [hpi]
        simp [w]
    have hval : ∀ j : Fin k, eSplit.symm (u, t) j =
        if h : j.val < k - 1 then u ⟨j.val, h⟩ else t := fun j => congrFun hw j
    dsimp [L, extendZero]
    simp_rw [hval]
    have hlast : ¬ (k - 1 < k - 1) := lt_irrefl _
    simp only [hlast, ↓reduceDIte]
    split_ifs with hi
    · rfl
    · congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  have hΦ_factor : ∀ (u : Fin (k - 1) → ℝ) (t : ℝ),
      Φ (L (eSplit.symm (u, t))) =
      (Set.indicator {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)}
        (fun u => descVandermonde (extendZero hk u) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2)) u) *
      Real.exp (-((k : ℝ) / 2) * t ^ 2) := by
    intro u t
    rw [hsplit_L]
    dsimp [Φ]
    have hiff : StrictAnti (fun i : Fin k => extendZero hk u i + t) ↔ StrictAnti (extendZero hk u) := by
      constructor
      · intro h i j hij; have := h hij; linarith
      · intro h i j hij; have := h hij; linarith
    have hvd : descVandermonde (fun i : Fin k => extendZero hk u i + t) =
        descVandermonde (extendZero hk u) := by
      dsimp [descVandermonde]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
    have hsq : ∑ i : Fin k, (extendZero hk u i + t) ^ 2 =
        (∑ i : Fin k, (extendZero hk u i) ^ 2) + (k : ℝ) * t ^ 2 := by
      have hexp : ∀ i : Fin k, (extendZero hk u i + t) ^ 2 =
          (extendZero hk u i) ^ 2 + 2 * t * extendZero hk u i + t ^ 2 := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_extendZero, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hu : StrictAnti (extendZero hk u)
    · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu, hvd, hsq, mul_add,
        Real.exp_add, mul_assoc]
      congr 1; congr 1; ring
    · rw [Set.indicator_of_notMem (mt hiff.mp hu), Set.indicator_of_notMem hu, zero_mul]
  rw [← (hmp_split.symm).integral_comp' (g := fun x => Φ (L x))]
  have hΦ_factor' : (fun p : (Fin (k - 1) → ℝ) × ℝ => Φ (L (eSplit.symm p))) =
      fun p => (Set.indicator {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)}
        (fun u => descVandermonde (extendZero hk u) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2)) p.1) *
      Real.exp (-((k : ℝ) / 2) * p.2 ^ 2) := by
    funext ⟨u, t⟩; exact hΦ_factor u t
  rw [hΦ_factor', MeasureTheory.integral_prod_mul
    (f := Set.indicator {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)}
      (fun u => descVandermonde (extendZero hk u) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2)))
    (g := fun t : ℝ => Real.exp (-((k : ℝ) / 2) * t ^ 2)),
    integral_gaussian ((k : ℝ) / 2)]
  have hmeas_H : MeasurableSet {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)} := by
    have hcont : Continuous (extendZero hk) := by
      apply continuous_pi; intro i; dsimp [extendZero]
      split_ifs with h
      · exact continuous_apply _
      · exact continuous_neg.comp (continuous_finset_sum _ fun j _ => continuous_apply j)
    exact hmeas_SA.preimage hcont.measurable
  rw [MeasureTheory.integral_indicator hmeas_H]
  change Real.sqrt (2 * Real.pi * (k : ℝ)) * hyperplaneIntegral hk =
    (k : ℝ) * (hyperplaneIntegral hk * Real.sqrt (Real.pi / ((k : ℝ) / 2)))
  have hsqrt : (k : ℝ) * Real.sqrt (Real.pi / ((k : ℝ) / 2)) = Real.sqrt (2 * Real.pi * (k : ℝ)) := by
    have hk0 : (0 : ℝ) < k := by positivity
    calc (k : ℝ) * Real.sqrt (Real.pi / ((k : ℝ) / 2))
        = Real.sqrt ((k : ℝ) ^ 2) * Real.sqrt (Real.pi / ((k : ℝ) / 2)) := by
          rw [Real.sqrt_sq (le_of_lt hk0)]
      _ = Real.sqrt ((k : ℝ) ^ 2 * (Real.pi / ((k : ℝ) / 2))) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (2 * Real.pi * (k : ℝ)) := by congr 1; field_simp
  rw [← hsqrt]; ring

end MehtaIntegral

-- ============================================================================
-- Section 3: Saddle-point asymptotics via step-function DCT & Stirling
-- ============================================================================

section SaddlePointDCT

-- 3.1: Elementary KL divergence inequalities (no Taylor library needed!)
private lemma kl_lower_bound {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hxk : x ≤ (k : ℝ)) :
    (x - 1) ^ 2 / (2 * (k : ℝ)) ≤ x * Real.log x - (x - 1) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [zero_mul, zero_sub, neg_neg, neg_one_sq]
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · let φ : ℝ → ℝ := fun t => t * Real.log t - (t - 1) - (t - 1) ^ 2 / (2 * (k : ℝ))
    let φ' : ℝ → ℝ := fun t => Real.log t - (t - 1) / (k : ℝ)
    have hderiv1 : ∀ t ∈ Set.Ioc (0 : ℝ) (k : ℝ), HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have h1 : HasDerivAt (fun s => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
      have h2 : HasDerivAt (fun s => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h3 : HasDerivAt (fun s => (s - 1) ^ 2 / (2 * (k : ℝ)))
          (2 * (t - 1) ^ 1 * 1 / (2 * (k : ℝ))) t :=
        (((hasDerivAt_id t).sub_const 1).pow 2).div_const (2 * (k : ℝ))
      have hd := (h1.sub h2).sub h3
      have hval : (1 * Real.log t + t * t⁻¹ - 1) - 2 * (t - 1) ^ 1 * 1 / (2 * (k : ℝ)) = φ' t := by
        dsimp [φ']
        rw [mul_inv_cancel₀ ht_pos.ne']
        field_simp
        ring
      rwa [hval] at hd
    have hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) (k : ℝ), HasDerivAt φ' (t⁻¹ - (k : ℝ)⁻¹) t := by
      intro t ht
      have h1 := Real.hasDerivAt_log ht.1.ne'
      have h2 : HasDerivAt (fun s => (s - 1) / (k : ℝ)) (1 / (k : ℝ)) t :=
        ((hasDerivAt_id t).sub_const 1).div_const (k : ℝ)
      have hd := h1.sub h2
      have hval : t⁻¹ - 1 / (k : ℝ) = t⁻¹ - (k : ℝ)⁻¹ := by ring
      rwa [hval] at hd
    have hφ'_mono : MonotoneOn φ' (Set.Ioc (0 : ℝ) (k : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (k : ℝ))
      · refine ContinuousOn.sub (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)
          (by fun_prop)
      · intro t ht
        rw [interior_Ioc] at ht
        exact (hderiv2 t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        rw [(hderiv2 t ht).deriv]
        rw [sub_nonneg]
        exact inv_anti₀ ht.1 (le_of_lt ht.2)
    have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (k : ℝ) := ⟨zero_lt_one, by exact_mod_cast (by omega : 1 ≤ k)⟩
    have hφ1 : φ 1 = 0 := by simp [φ]
    have hφ'1 : φ' 1 = 0 := by simp [φ']
    suffices hnonneg : 0 ≤ φ x by dsimp [φ] at hnonneg; linarith
    rcases le_total x 1 with hx1 | h1x
    · -- On (0, 1], φ' ≤ 0 so φ is antitone, hence φ x ≥ φ 1 = 0
      have hanti : AntitoneOn φ (Set.Ioc (0 : ℝ) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        · refine ((continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)).sub
            (by fun_prop)).sub (by fun_prop)
        · intro t ht
          rw [interior_Ioc] at ht
          have ht' : t ∈ Set.Ioc (0 : ℝ) (k : ℝ) := ⟨ht.1, le_trans (le_of_lt ht.2) h1_mem.2⟩
          exact (hderiv1 t ht').differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          have ht' : t ∈ Set.Ioc (0 : ℝ) (k : ℝ) := ⟨ht.1, le_trans (le_of_lt ht.2) h1_mem.2⟩
          rw [(hderiv1 t ht').deriv, ← hφ'1]
          exact hφ'_mono ht' h1_mem (le_of_lt ht.2)
      rw [← hφ1]
      exact hanti ⟨hx_pos, hx1⟩ ⟨zero_lt_one, le_refl 1⟩ hx1
    · -- On [1, k], φ' ≥ 0 so φ is monotone, hence φ x ≥ φ 1 = 0
      have hmono : MonotoneOn φ (Set.Icc (1 : ℝ) (k : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 (k : ℝ))
        · refine ((continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))).sub
            (by fun_prop)).sub (by fun_prop)
        · intro t ht
          rw [interior_Icc] at ht
          have ht' : t ∈ Set.Ioc (0 : ℝ) (k : ℝ) := ⟨by linarith [ht.1], le_of_lt ht.2⟩
          exact (hderiv1 t ht').differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht' : t ∈ Set.Ioc (0 : ℝ) (k : ℝ) := ⟨by linarith [ht.1], le_of_lt ht.2⟩
          rw [(hderiv1 t ht').deriv, ← hφ'1]
          exact hφ'_mono h1_mem ht' (le_of_lt ht.1)
      rw [← hφ1]
      exact hmono ⟨le_refl 1, h1_mem.2⟩ ⟨h1x, hxk⟩ h1x

private lemma kl_quad_bound {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(1 + t) * Real.log (1 + t) - t - t ^ 2 / 2| ≤ |t| ^ 3 := by
  have ht_bounds : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := abs_le.mp ht
  have h1t_pos : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < 1 + s := fun s hs => by linarith [hs.1]
  rw [abs_le]
  rcases le_total 0 t with ht0 | ht0
  · -- t ∈ [0, 1/2]: show -t^3 ≤ (1+t) log(1+t) - t - t^2/2 ≤ t^3
    rw [abs_of_nonneg ht0]
    have hupper : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        0 ≤ x ^ 2 / 2 + x ^ 3 - ((1 + x) * Real.log (1 + x) - x) := by
      let ψ : ℝ → ℝ := fun x => x ^ 2 / 2 + x ^ 3 - ((1 + x) * Real.log (1 + x) - x)
      let ψ' : ℝ → ℝ := fun x => x + 3 * x ^ 2 - Real.log (1 + x)
      have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' x) x := by
        intro x hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have hlog : HasDerivAt (fun s => Real.log (1 + s)) ((1 + x)⁻¹) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log hpos.ne'
        have h1 : HasDerivAt (fun s => s ^ 2 / 2 + s ^ 3) (2 * x ^ 1 / 2 + 3 * x ^ 2) x :=
          ((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_pow 3 x)
        have h2 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s) - s)
            ((1 * Real.log (1 + x) + (1 + x) * (1 + x)⁻¹) - 1) x :=
          (((hasDerivAt_id x).const_add 1).mul hlog).sub (hasDerivAt_id x)
        have hd := h1.sub h2
        have hval : (2 * x ^ 1 / 2 + 3 * x ^ 2) - ((1 * Real.log (1 + x) + (1 + x) * (1 + x)⁻¹) - 1) = ψ' x := by
          dsimp [ψ']; rw [mul_inv_cancel₀ hpos.ne']; ring
        rwa [hval] at hd
      have hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt ψ' (1 + 6 * x - (1 + x)⁻¹) x := by
        intro x hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have h1 : HasDerivAt (fun s => s + 3 * s ^ 2) (1 + 3 * (2 * x ^ 1)) x :=
          (hasDerivAt_id x).add ((hasDerivAt_pow 2 x).const_mul 3)
        have h2 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + x)⁻¹) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log hpos.ne'
        have hd := h1.sub h2
        have hval : 1 + 3 * (2 * x ^ 1) - (1 + x)⁻¹ = 1 + 6 * x - (1 + x)⁻¹ := by ring
        rwa [hval] at hd
      have hψ'_mono : MonotoneOn ψ' (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine ContinuousOn.sub (by fun_prop)
            (Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.1]))
        · intro x hx; rw [interior_Icc] at hx; exact (hd2 x hx).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hd2 x hx).deriv]
          have hpos : 0 < 1 + x := by linarith [hx.1]
          have hinv : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hx.1])
          linarith [hx.1]
      have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine ContinuousOn.sub (by fun_prop)
            (((by fun_prop : ContinuousOn (fun s : ℝ => 1 + s) _).mul
              (Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.1]))).sub (by fun_prop))
        · intro x hx; rw [interior_Icc] at hx
          exact (hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
          have h0 : ψ' 0 = 0 := by simp [ψ']
          rw [← h0]; exact hψ'_mono ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1)
      intro x hx
      have h0 : ψ 0 = 0 := by simp [ψ]
      rw [← h0]; exact hψ_mono ⟨le_refl 0, by norm_num⟩ hx hx.1
    have hlower : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        0 ≤ ((1 + x) * Real.log (1 + x) - x) - (x ^ 2 / 2 - x ^ 3) := by
      let ψ : ℝ → ℝ := fun x => ((1 + x) * Real.log (1 + x) - x) - (x ^ 2 / 2 - x ^ 3)
      let ψ' : ℝ → ℝ := fun x => Real.log (1 + x) - x + 3 * x ^ 2
      have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' x) x := by
        intro x hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have hlog : HasDerivAt (fun s => Real.log (1 + s)) ((1 + x)⁻¹) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log hpos.ne'
        have h1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s) - s)
            ((1 * Real.log (1 + x) + (1 + x) * (1 + x)⁻¹) - 1) x :=
          (((hasDerivAt_id x).const_add 1).mul hlog).sub (hasDerivAt_id x)
        have h2 : HasDerivAt (fun s => s ^ 2 / 2 - s ^ 3) (2 * x ^ 1 / 2 - 3 * x ^ 2) x :=
          ((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_pow 3 x)
        have hd := h1.sub h2
        have hval : ((1 * Real.log (1 + x) + (1 + x) * (1 + x)⁻¹) - 1) - (2 * x ^ 1 / 2 - 3 * x ^ 2) = ψ' x := by
          dsimp [ψ']; rw [mul_inv_cancel₀ hpos.ne']; ring
        rwa [hval] at hd
      have hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt ψ' ((1 + x)⁻¹ - 1 + 6 * x) x := by
        intro x hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have h1 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + x)⁻¹) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log hpos.ne'
        have h2 : HasDerivAt (fun s => -s + 3 * s ^ 2) (-1 + 3 * (2 * x ^ 1)) x :=
          (hasDerivAt_id x).neg.add ((hasDerivAt_pow 2 x).const_mul 3)
        have hd := h1.add h2
        change HasDerivAt (fun s : ℝ => Real.log (1 + s) + (-s + 3 * s ^ 2)) _ x at hd
        have hval : (1 + x)⁻¹ + (-1 + 3 * (2 * x ^ 1)) = (1 + x)⁻¹ - 1 + 6 * x := by ring
        have hfun : (fun s : ℝ => Real.log (1 + s) + (-s + 3 * s ^ 2)) = ψ' := by
          funext s; dsimp [ψ']; ring
        rw [hfun, hval] at hd; exact hd
      have hψ'_mono : MonotoneOn ψ' (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine ((Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.1])).sub
            (by fun_prop)).add (by fun_prop)
        · intro x hx; rw [interior_Icc] at hx; exact (hd2 x hx).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hd2 x hx).deriv]
          have hpos : 0 < 1 + x := by linarith [hx.1]
          have hge : 1 - x ≤ (1 + x)⁻¹ := by
            rw [← one_div, le_div_iff₀ hpos]
            nlinarith [sq_nonneg x, hx.1, hx.2]
          linarith [hx.1]
      have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine (((by fun_prop : ContinuousOn (fun s : ℝ => 1 + s) _).mul
            (Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.1]))).sub (by fun_prop)).sub
            (by fun_prop)
        · intro x hx; rw [interior_Icc] at hx
          exact (hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
          have h0 : ψ' 0 = 0 := by simp [ψ']
          rw [← h0]; exact hψ'_mono ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1)
      intro x hx
      have h0 : ψ 0 = 0 := by simp [ψ]
      rw [← h0]; exact hψ_mono ⟨le_refl 0, by norm_num⟩ hx hx.1
    constructor
    · linarith [hlower t ⟨ht0, ht_bounds.2⟩]
    · linarith [hupper t ⟨ht0, ht_bounds.2⟩]
  · -- t ∈ [-1/2, 0]: substitute s = -t ∈ [0, 1/2]!
    set s := -t
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 / 2 := by linarith
    have hts : t = -s := by ring
    rw [abs_of_nonpos ht0]
    change -s ^ 3 ≤ (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 ∧
      (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 ≤ s ^ 3
    rw [hts]
    have hupper : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        0 ≤ x ^ 2 / 2 + x ^ 3 - ((1 - x) * Real.log (1 - x) + x) := by
      let ψ : ℝ → ℝ := fun x => x ^ 2 / 2 + x ^ 3 - ((1 - x) * Real.log (1 - x) + x)
      let ψ' : ℝ → ℝ := fun x => x + 3 * x ^ 2 + Real.log (1 - x)
      have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' x) x := by
        intro x hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        have hlog : HasDerivAt (fun u => Real.log (1 - u)) (-(1 - x)⁻¹) x := by
          exact (((hasDerivAt_id x).const_sub 1).log hpos.ne').congr_deriv (by simp; ring)
        have h1 : HasDerivAt (fun u => u ^ 2 / 2 + u ^ 3) (2 * x ^ 1 / 2 + 3 * x ^ 2) x :=
          ((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_pow 3 x)
        have h2 : HasDerivAt (fun u => (1 - u) * Real.log (1 - u) + u)
            ((-1 * Real.log (1 - x) + (1 - x) * (-(1 - x)⁻¹)) + 1) x :=
          (((hasDerivAt_id x).const_sub 1).mul hlog).add (hasDerivAt_id x)
        have hd := h1.sub h2
        have hval : (2 * x ^ 1 / 2 + 3 * x ^ 2) - ((-1 * Real.log (1 - x) + (1 - x) * (-(1 - x)⁻¹)) + 1) = ψ' x := by
          dsimp [ψ']; rw [mul_neg, mul_inv_cancel₀ hpos.ne']; ring
        rwa [hval] at hd
      have hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt ψ' (1 + 6 * x - (1 - x)⁻¹) x := by
        intro x hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        have h1 : HasDerivAt (fun u => u + 3 * u ^ 2) (1 + 3 * (2 * x ^ 1)) x :=
          (hasDerivAt_id x).add ((hasDerivAt_pow 2 x).const_mul 3)
        have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-(1 - x)⁻¹) x := by
          exact (((hasDerivAt_id x).const_sub 1).log hpos.ne').congr_deriv (by simp; ring)
        have hd := h1.add h2
        have hval : 1 + 3 * (2 * x ^ 1) + -(1 - x)⁻¹ = 1 + 6 * x - (1 - x)⁻¹ := by ring
        rwa [hval] at hd
      have hψ'_mono : MonotoneOn ψ' (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine ContinuousOn.add (by fun_prop)
            (Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.2]))
        · intro x hx; rw [interior_Icc] at hx; exact (hd2 x hx).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hd2 x hx).deriv]
          have hpos : 0 < 1 - x := by linarith [hx.2]
          have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
            rw [inv_le_iff_one_le_mul₀ hpos]
            nlinarith [hx.1, hx.2]
          linarith [hx.1]
      have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine ContinuousOn.sub (by fun_prop)
            (((by fun_prop : ContinuousOn (fun u : ℝ => 1 - u) _).mul
              (Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.2]))).add (by fun_prop))
        · intro x hx; rw [interior_Icc] at hx
          exact (hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
          have h0 : ψ' 0 = 0 := by simp [ψ']
          rw [← h0]; exact hψ'_mono ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1)
      intro x hx
      have h0 : ψ 0 = 0 := by simp [ψ]
      rw [← h0]; exact hψ_mono ⟨le_refl 0, by norm_num⟩ hx hx.1
    have hlower : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        0 ≤ ((1 - x) * Real.log (1 - x) + x) - (x ^ 2 / 2 - x ^ 3) := by
      let ψ : ℝ → ℝ := fun x => ((1 - x) * Real.log (1 - x) + x) - (x ^ 2 / 2 - x ^ 3)
      let ψ' : ℝ → ℝ := fun x => -Real.log (1 - x) - x + 3 * x ^ 2
      have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' x) x := by
        intro x hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        have hlog : HasDerivAt (fun u => Real.log (1 - u)) (-(1 - x)⁻¹) x := by
          exact (((hasDerivAt_id x).const_sub 1).log hpos.ne').congr_deriv (by simp; ring)
        have h1 : HasDerivAt (fun u => (1 - u) * Real.log (1 - u) + u)
            ((-1 * Real.log (1 - x) + (1 - x) * (-(1 - x)⁻¹)) + 1) x :=
          (((hasDerivAt_id x).const_sub 1).mul hlog).add (hasDerivAt_id x)
        have h2 : HasDerivAt (fun u => u ^ 2 / 2 - u ^ 3) (2 * x ^ 1 / 2 - 3 * x ^ 2) x :=
          ((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_pow 3 x)
        have hd := h1.sub h2
        have hval : ((-1 * Real.log (1 - x) + (1 - x) * (-(1 - x)⁻¹)) + 1) - (2 * x ^ 1 / 2 - 3 * x ^ 2) = ψ' x := by
          dsimp [ψ']; rw [mul_neg, mul_inv_cancel₀ hpos.ne']; ring
        rwa [hval] at hd
      have hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt ψ' ((1 - x)⁻¹ - 1 + 6 * x) x := by
        intro x hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        have h1 : HasDerivAt (fun u => -Real.log (1 - u)) ((1 - x)⁻¹) x := by
          exact ((((hasDerivAt_id x).const_sub 1).log hpos.ne').neg).congr_deriv (by simp; ring)
        have h2 : HasDerivAt (fun u => -u + 3 * u ^ 2) (-1 + 3 * (2 * x ^ 1)) x :=
          (hasDerivAt_id x).neg.add ((hasDerivAt_pow 2 x).const_mul 3)
        have hd := h1.add h2
        change HasDerivAt (fun u : ℝ => -Real.log (1 - u) + (-u + 3 * u ^ 2)) _ x at hd
        have hval : (1 - x)⁻¹ + (-1 + 3 * (2 * x ^ 1)) = (1 - x)⁻¹ - 1 + 6 * x := by ring
        have hfun : (fun u : ℝ => -Real.log (1 - u) + (-u + 3 * u ^ 2)) = ψ' := by
          funext u; dsimp [ψ']; ring
        rw [hfun, hval] at hd; exact hd
      have hψ'_mono : MonotoneOn ψ' (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine ((Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.2])).neg.sub
            (by fun_prop)).add (by fun_prop)
        · intro x hx; rw [interior_Icc] at hx; exact (hd2 x hx).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hd2 x hx).deriv]
          have hpos : 0 < 1 - x := by linarith [hx.2]
          have hinv : 1 ≤ (1 - x)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith [hx.1])
          linarith [hx.1]
      have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · refine (((by fun_prop : ContinuousOn (fun u : ℝ => 1 - u) _).mul
            (Real.continuousOn_log.comp (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.2]))).add (by fun_prop)).sub
            (by fun_prop)
        · intro x hx; rw [interior_Icc] at hx
          exact (hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hd1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
          have h0 : ψ' 0 = 0 := by simp [ψ']
          rw [← h0]; exact hψ'_mono ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1)
      intro x hx
      have h0 : ψ 0 = 0 := by simp [ψ]
      rw [← h0]; exact hψ_mono ⟨le_refl 0, by norm_num⟩ hx hx.1
    have h1 := hlower s ⟨hs0, hs1⟩
    have h2 := hupper s ⟨hs0, hs1⟩
    have hneg_sq : (-s) ^ 2 = s ^ 2 := neg_sq s
    rw [hneg_sq, show 1 + -s = 1 - s by ring, sub_neg_eq_add]
    constructor <;> linarith

-- 3.2: Uniform Stirling bounds for all m : ℕ
private lemma factorial_lower_stirling (m : ℕ) :
    Real.sqrt (max (1 : ℝ) (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hmax : max (1 : ℝ) ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
      max_eq_right (by exact_mod_cast Nat.succ_pos m)
    rw [hmax]
    have hst := Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero m)
    rw [Stirling.stirlingSeq] at hst
    have hden_pos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      positivity
    have hmul := (le_div_iff₀ hden_pos).mp hst
    have h2pi : (1 : ℝ) ≤ Real.sqrt Real.pi * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (le_of_lt Real.pi_pos)]
      have hpi2 : (1 : ℝ) ≤ Real.pi * 2 := by linarith [Real.two_le_pi]
      exact Real.one_le_sqrt.mpr hpi2
    have hsqrt_split : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    rw [hsqrt_split] at hmul
    calc Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
        = 1 * (Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := (one_mul _).symm
      _ ≤ (Real.sqrt Real.pi * Real.sqrt 2) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right h2pi (by positivity)
      _ = Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by ring
      _ ≤ ((m + 1).factorial : ℝ) := hmul

private lemma factorial_upper_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hmul := (div_le_iff₀ hden_pos).mp hanti
  have hsqrt_split : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsqrt_split] at hmul
  have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  calc (n.factorial : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := hmul
    _ = Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by field_simp

-- 3.3: Global multinomial KL bound for all lam ∈ validShapes n k!
private lemma multinomial_kl_bound {n k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (lam : Fin k → ℕ) (hlam : lam ∈ validShapes n k) :
    (n.factorial : ℝ) / ((k : ℝ) ^ n * ∏ i : Fin k, ((lam i).factorial : ℝ)) ≤
      (Real.exp 1 * Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
      Real.exp (-(1 / (2 * (k : ℝ))) *
        ∑ i : Fin k, (((lam i : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k)) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hk_pos
  have hsum_lam : ∑ i : Fin k, lam i = n := (Finset.mem_filter.mp hlam).2.1
  have hsum_lam_real : ∑ i : Fin k, (lam i : ℝ) = (n : ℝ) := by exact_mod_cast hsum_lam
  -- Step 1: Apply factorial_upper_stirling and factorial_lower_stirling
  have hnum : (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n :=
    factorial_upper_stirling hn
  have hden : ∏ i : Fin k, (Real.sqrt (max (1 : ℝ) (lam i : ℝ)) * ((lam i : ℝ) / Real.exp 1) ^ lam i) ≤
      ∏ i : Fin k, ((lam i).factorial : ℝ) :=
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => factorial_lower_stirling (lam i))
  rw [Finset.prod_mul_distrib] at hden
  have hden_pos : 0 < (∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
      (∏ i : Fin k, ((lam i : ℝ) / Real.exp 1) ^ lam i) := by
    refine mul_pos (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) ?_
    refine Finset.prod_pos fun i _ => ?_
    by_cases h0 : lam i = 0
    · simp [h0]
    · positivity
  have h1 : (n.factorial : ℝ) / ((k : ℝ) ^ n * ∏ i : Fin k, ((lam i).factorial : ℝ)) ≤
      (Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) /
      ((k : ℝ) ^ n * ((∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
        (∏ i : Fin k, ((lam i : ℝ) / Real.exp 1) ^ lam i))) := by
    refine div_le_div₀ (by positivity) hnum (mul_pos (by positivity) hden_pos)
      (mul_le_mul_of_nonneg_left hden (by positivity))
  -- Step 2: Simplify the power ratio ((n/e)^n) / (k^n * ∏ (lam_i / e)^{lam_i}) = exp(-∑ lam_i log(lam_i / (n/k)))!
  have hpow_ratio : ((n : ℝ) / Real.exp 1) ^ n /
      ((k : ℝ) ^ n * ∏ i : Fin k, ((lam i : ℝ) / Real.exp 1) ^ lam i) =
      Real.exp (-∑ i : Fin k, (lam i : ℝ) * Real.log ((lam i : ℝ) / ((n : ℝ) / k))) := by
    have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hsplit : ((n : ℝ) / Real.exp 1) ^ n / (k : ℝ) ^ n =
        ∏ i : Fin k, (((n : ℝ) / k) / Real.exp 1) ^ lam i := by
      rw [← div_pow, div_div, mul_comm (Real.exp 1), ← div_div, ← hsum_lam, ← Finset.prod_pow_eq_pow_sum]
    rw [div_mul_eq_div_div, hsplit, ← Finset.prod_div_distrib]
    rw [show -∑ i : Fin k, (lam i : ℝ) * Real.log ((lam i : ℝ) / ((n : ℝ) / k)) =
        ∑ i : Fin k, -((lam i : ℝ) * Real.log ((lam i : ℝ) / ((n : ℝ) / k))) by rw [Finset.sum_neg_distrib]]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : lam i = 0
    · simp [h0]
    · have hli_pos : (0 : ℝ) < lam i := by positivity
      rw [← div_pow, div_div_div_cancel_right₀ he_ne, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (div_pos hnk_pos hli_pos),
        Real.log_div hnk_pos.ne' hli_pos.ne', Real.log_div hli_pos.ne' hnk_pos.ne']
      congr 1; ring
  -- Step 3: Apply kl_lower_bound to x_i = lam_i / (n/k) ∈ [0, k]!
  have hkl : (1 / (2 * (k : ℝ))) *
        ∑ i : Fin k, (((lam i : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k)) ^ 2 ≤
      ∑ i : Fin k, (lam i : ℝ) * Real.log ((lam i : ℝ) / ((n : ℝ) / k)) := by
    have hsum_zero : ∑ i : Fin k, ((lam i : ℝ) / ((n : ℝ) / k) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_lam_real, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp; ring
    have hrhs : ∑ i : Fin k, (lam i : ℝ) * Real.log ((lam i : ℝ) / ((n : ℝ) / k)) =
        ((n : ℝ) / k) * ∑ i : Fin k,
          (((lam i : ℝ) / ((n : ℝ) / k)) * Real.log ((lam i : ℝ) / ((n : ℝ) / k)) -
            ((lam i : ℝ) / ((n : ℝ) / k) - 1)) := by
      rw [Finset.sum_sub_distrib, hsum_zero, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by field_simp
    have hlhs : (1 / (2 * (k : ℝ))) *
          ∑ i : Fin k, (((lam i : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k)) ^ 2 =
        ((n : ℝ) / k) * ∑ i : Fin k, (((lam i : ℝ) / ((n : ℝ) / k) - 1) ^ 2 / (2 * (k : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt hnk_pos)]
      field_simp
    rw [hrhs, hlhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (le_of_lt hnk_pos)
    have hle_n : lam i ≤ n :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum_lam
    have hxk : (lam i : ℝ) / ((n : ℝ) / k) ≤ (k : ℝ) := by
      rw [div_le_iff₀ hnk_pos]
      have : (lam i : ℝ) ≤ n := by exact_mod_cast hle_n
      calc (lam i : ℝ) ≤ n := this
        _ = (k : ℝ) * ((n : ℝ) / k) := by field_simp
    exact kl_lower_bound hk (by positivity) hxk
  have hexp_le : Real.exp (-∑ i : Fin k, (lam i : ℝ) * Real.log ((lam i : ℝ) / ((n : ℝ) / k))) ≤
      Real.exp (-(1 / (2 * (k : ℝ))) *
        ∑ i : Fin k, (((lam i : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k)) ^ 2) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc (n.factorial : ℝ) / ((k : ℝ) ^ n * ∏ i : Fin k, ((lam i).factorial : ℝ))
      ≤ (Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((k : ℝ) ^ n * ((∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
          (∏ i : Fin k, ((lam i : ℝ) / Real.exp 1) ^ lam i))) := h1
    _ = (Real.exp 1 * Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
        (((n : ℝ) / Real.exp 1) ^ n / ((k : ℝ) ^ n * ∏ i : Fin k, ((lam i : ℝ) / Real.exp 1) ^ lam i)) := by
        ring
    _ = (Real.exp 1 * Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
        Real.exp (-∑ i : Fin k, (lam i : ℝ) * Real.log ((lam i : ℝ) / ((n : ℝ) / k))) := by
        rw [hpow_ratio]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp_le (by positivity)

-- 3.4: Step function gFun n k hk u and its exact integral = A n k / normConst n k!
private noncomputable def normConst (n k : ℕ) : ℝ :=
  (k : ℝ) ^ n * (Real.sqrt (k : ℝ) / (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
    ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)

private noncomputable def cubeOf (n k : ℕ) (hk : 2 ≤ k) (lam : Fin k → ℕ) : Set (Fin (k - 1) → ℝ) :=
  Set.univ.pi fun i : Fin (k - 1) =>
    Set.Ico (((lam ⟨i.val, by omega⟩ : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k))
      (((lam ⟨i.val, by omega⟩ : ℝ) + 1 - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k))

private lemma cubeOf_measurableSet (n k : ℕ) (hk : 2 ≤ k) (lam : Fin k → ℕ) :
    MeasurableSet (cubeOf n k hk lam) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma cubeOf_volume {n k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (lam : Fin k → ℕ) :
    (volume (cubeOf n k hk lam)).toReal = ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hk_pos
  have hkn_pos : (0 : ℝ) < (k : ℝ) / n := div_pos hk_pos hn_pos
  dsimp [cubeOf]
  rw [MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico]
  have hlen : ∀ i : Fin (k - 1),
      ((lam ⟨i.val, by omega⟩ : ℝ) + 1 - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k) -
      ((lam ⟨i.val, by omega⟩ : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k) =
      Real.sqrt ((k : ℝ) / n) := by
    intro i
    rw [← sub_div, show ((lam ⟨i.val, by omega⟩ : ℝ) + 1 - (n : ℝ) / k) -
      ((lam ⟨i.val, by omega⟩ : ℝ) - (n : ℝ) / k) = 1 by ring,
      one_div, ← Real.sqrt_inv, inv_div]
  simp_rw [hlen]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (le_of_lt hkn_pos)]
  congr 1; ring

private lemma cubeOf_disjoint {n k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {lam1 lam2 : Fin k → ℕ} (h1 : lam1 ∈ validShapes n k) (h2 : lam2 ∈ validShapes n k)
    (hne : lam1 ≠ lam2) :
    Disjoint (cubeOf n k hk lam1) (cubeOf n k hk lam2) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  apply hne
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) / k) := Real.sqrt_pos.mpr (div_pos hn_pos hk_pos)
  have hinit : ∀ i : Fin (k - 1), lam1 ⟨i.val, by omega⟩ = lam2 ⟨i.val, by omega⟩ := by
    intro i
    have h1i := hu1 i (Set.mem_univ i)
    have h2i := hu2 i (Set.mem_univ i)
    have h1_lo : (lam1 ⟨i.val, by omega⟩ : ℝ) ≤ (n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u i := by
      have := (div_le_iff₀ hsq_pos).mp h1i.1; linarith
    have h1_hi : (n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u i < (lam1 ⟨i.val, by omega⟩ : ℝ) + 1 := by
      have := (lt_div_iff₀ hsq_pos).mp h1i.2; linarith
    have h2_lo : (lam2 ⟨i.val, by omega⟩ : ℝ) ≤ (n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u i := by
      have := (div_le_iff₀ hsq_pos).mp h2i.1; linarith
    have h2_hi : (n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u i < (lam2 ⟨i.val, by omega⟩ : ℝ) + 1 := by
      have := (lt_div_iff₀ hsq_pos).mp h2i.2; linarith
    have hlt1 : (lam1 ⟨i.val, by omega⟩ : ℝ) < (lam2 ⟨i.val, by omega⟩ : ℝ) + 1 := by linarith
    have hlt2 : (lam2 ⟨i.val, by omega⟩ : ℝ) < (lam1 ⟨i.val, by omega⟩ : ℝ) + 1 := by linarith
    have hnat1 : lam1 ⟨i.val, by omega⟩ < lam2 ⟨i.val, by omega⟩ + 1 := by exact_mod_cast hlt1
    have hnat2 : lam2 ⟨i.val, by omega⟩ < lam1 ⟨i.val, by omega⟩ + 1 := by exact_mod_cast hlt2
    omega
  have hs1 : ∑ i : Fin k, lam1 i = n := (Finset.mem_filter.mp h1).2.1
  have hs2 : ∑ i : Fin k, lam2 i = n := (Finset.mem_filter.mp h2).2.1
  have hlast : lam1 ⟨k - 1, by omega⟩ = lam2 ⟨k - 1, by omega⟩ := by
    have hk_eq : (k - 1) + 1 = k := by omega
    let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
    have he1 : ∑ i : Fin k, lam1 i =
        (∑ j : Fin (k - 1), lam1 ⟨j.val, by omega⟩) + lam1 ⟨k - 1, by omega⟩ := by
      rw [← Fintype.sum_equiv e (fun i => lam1 (e i)) lam1 (fun _ => rfl), Fin.sum_univ_castSucc]; rfl
    have he2 : ∑ i : Fin k, lam2 i =
        (∑ j : Fin (k - 1), lam2 ⟨j.val, by omega⟩) + lam2 ⟨k - 1, by omega⟩ := by
      rw [← Fintype.sum_equiv e (fun i => lam2 (e i)) lam2 (fun _ => rfl), Fin.sum_univ_castSucc]; rfl
    have hsum_init : ∑ j : Fin (k - 1), lam1 ⟨j.val, by omega⟩ = ∑ j : Fin (k - 1), lam2 ⟨j.val, by omega⟩ :=
      Finset.sum_congr rfl fun j _ => hinit j
    omega
  ext i
  by_cases hi : i.val < k - 1
  · exact hinit ⟨i.val, hi⟩
  · have : i = ⟨k - 1, by omega⟩ := Fin.ext (by simp; have := i.isLt; omega)
    rw [this]; exact hlast

private noncomputable def gFun (n k : ℕ) (hk : 2 ≤ k) (u : Fin (k - 1) → ℝ) : ℝ :=
  ∑ lam ∈ validShapes n k,
    Set.indicator (cubeOf n k hk lam)
      (fun _ => (ballotCount n k lam : ℝ) /
        (normConst n k * ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2))) u

private lemma integral_gFun_eq {n k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∫ u : Fin (k - 1) → ℝ, gFun n k hk u = (A n k : ℝ) / normConst n k := by
  dsimp [gFun]
  have hint_term : ∀ lam ∈ validShapes n k,
      Integrable (Set.indicator (cubeOf n k hk lam)
        (fun _ => (ballotCount n k lam : ℝ) /
          (normConst n k * ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2)))) := by
    intro lam _
    rw [integrable_indicator_iff (cubeOf_measurableSet n k hk lam)]
    exact integrableOn_const (hs := by
      dsimp [cubeOf]
      rw [MeasureTheory.volume_pi_pi]
      exact (ENNReal.prod_lt_top (f := fun i : Fin (k - 1) => volume (Set.Ico _ _))
        fun i _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top).ne)
  rw [MeasureTheory.integral_finset_sum _ hint_term]
  have hval : ∀ lam ∈ validShapes n k,
      ∫ u : Fin (k - 1) → ℝ, Set.indicator (cubeOf n k hk lam)
        (fun _ => (ballotCount n k lam : ℝ) /
          (normConst n k * ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2))) u =
      (ballotCount n k lam : ℝ) / normConst n k := by
    intro lam _
    rw [MeasureTheory.integral_indicator_const _ (cubeOf_measurableSet n k hk lam),
      smul_eq_mul, Measure.real, cubeOf_volume hk hn lam]
    have hvol_ne : ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl hval, ← Finset.sum_div, ← Nat.cast_sum, ← A_eq_sum_ballotCount]

-- 3.5: Uniform dominating bound on gFun n k hk u for all n ≥ k!
set_option maxHeartbeats 800000 in
private lemma gFun_uniform_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), k ≤ n → ∀ u : Fin (k - 1) → ℝ,
      ‖gFun n k hk u‖ ≤ C * (1 + ∑ i : Fin (k - 1), |u i|) ^ (k * (k - 1) / 2) *
        ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  -- Helper: bound on n^M * exp(-n / (16 k^2)) for all n : ℕ
  let M : ℕ := k * k
  have hpoly_exp : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (n : ℝ) ^ M * Real.exp (-(n : ℝ) / (16 * (k : ℝ) ^ 2)) ≤ B := by
    let α : ℝ := 1 / (16 * (k : ℝ) ^ 2)
    have hα_pos : 0 < α := by positivity
    refine ⟨(M.factorial : ℝ) / α ^ M, by positivity, fun n => ?_⟩
    have h1 := Real.pow_div_factorial_le_exp (α * (n : ℝ)) (by positivity) M
    have hmul : (n : ℝ) ^ M * Real.exp (-(n : ℝ) / (16 * (k : ℝ) ^ 2)) =
        (n : ℝ) ^ M / Real.exp (α * (n : ℝ)) := by
      rw [show -(n : ℝ) / (16 * (k : ℝ) ^ 2) = -(α * (n : ℝ)) by dsimp [α]; ring,
        Real.exp_neg, div_eq_mul_inv]
    rw [hmul, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hα_pos M)]
    have h2 : (α * (n : ℝ)) ^ M ≤ (M.factorial : ℝ) * Real.exp (α * (n : ℝ)) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < M.factorial)).mp h1
      linarith
    rw [mul_pow] at h2
    linarith
  obtain ⟨Btail, hBtail_nonneg, hBtail⟩ := hpoly_exp
  -- Explicit constant C covering both bulk and tail regimes!
  let Cconst : ℝ := (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ) *
    Real.exp 1 * Real.exp ((k : ℝ) / 4) *
    ((2 * (k : ℝ)) ^ (k * k) * (1 + Btail)) * (3 * (k : ℝ)) ^ (k * (k - 1) / 2)
  refine ⟨Cconst, by positivity, fun n hn u => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hk_pos
  have hkn_pos : (0 : ℝ) < (k : ℝ) / n := div_pos hk_pos hn_pos
  have hnk_ge1 : (1 : ℝ) ≤ (n : ℝ) / k := (one_le_div hk_pos).mpr (by exact_mod_cast hn)
  have hkn_le1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / k) := Real.one_le_sqrt.mpr hnk_ge1
  by_cases hex : ∃ lam ∈ validShapes n k, u ∈ cubeOf n k hk lam
  · obtain ⟨lam, hlam, hu⟩ := hex
    have hg_eq : gFun n k hk u = (ballotCount n k lam : ℝ) /
        (normConst n k * ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2)) := by
      dsimp [gFun]
      rw [Finset.sum_eq_single lam]
      · exact Set.indicator_of_mem hu _
      · intro lam' hlam' hne
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (cubeOf_disjoint hk hn1 hlam hlam' hne.symm) hu) _
      · intro h; exact absurd hlam h
    rw [hg_eq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by dsimp [normConst]; positivity) (by positivity)))]
    rw [ballotCount_formula n k lam hlam]
    -- Define v_i = (lam_i - n/k) / √(n/k) and bound |v_i - extendZero hk u i| ≤ k!
    let v : Fin k → ℝ := fun i => ((lam i : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k)
    have hv_init : ∀ i : Fin (k - 1), |v ⟨i.val, by omega⟩ - u i| ≤ 1 := by
      intro i
      have hui := hu i (Set.mem_univ i)
      have hlo : v ⟨i.val, by omega⟩ ≤ u i := hui.1
      have hhi : u i < v ⟨i.val, by omega⟩ + 1 / Real.sqrt ((n : ℝ) / k) := by
        dsimp [v]
        have : ((lam ⟨i.val, by omega⟩ : ℝ) + 1 - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k) =
            ((lam ⟨i.val, by omega⟩ : ℝ) - (n : ℝ) / k) / Real.sqrt ((n : ℝ) / k) +
            1 / Real.sqrt ((n : ℝ) / k) := by ring
        linarith [hui.2]
      have hinv : 1 / Real.sqrt ((n : ℝ) / k) ≤ 1 := by rw [div_le_one (by positivity)]; exact hsq_ge1
      rw [abs_le]; constructor <;> linarith
    have hv_sum0 : ∑ i : Fin k, v i = 0 := by
      dsimp [v]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Nat.cast_sum,
        (Finset.mem_filter.mp hlam).2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp; ring
    have hv_diff : ∀ i : Fin k, |v i - extendZero hk u i| ≤ (k : ℝ) := by
      intro i
      by_cases hi : i.val < k - 1
      · simp only [extendZero, dif_pos hi]
        exact le_trans (hv_init ⟨i.val, hi⟩) (by exact_mod_cast (by omega : 1 ≤ k))
      · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by simp; have := i.isLt; omega)
        rw [hi_eq]
        simp only [extendZero, lt_self_iff_false, ↓reduceDIte]
        have hk_eq : (k - 1) + 1 = k := by omega
        let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
        have hv_last : v ⟨k - 1, by omega⟩ = -∑ j : Fin (k - 1), v ⟨j.val, by omega⟩ := by
          have hs : ∑ t : Fin k, v t =
              (∑ j : Fin (k - 1), v ⟨j.val, by omega⟩) + v ⟨k - 1, by omega⟩ := by
            rw [← Fintype.sum_equiv e (fun t => v (e t)) v (fun _ => rfl), Fin.sum_univ_castSucc]; rfl
          linarith
        rw [hv_last, sub_neg_eq_add, show -∑ j : Fin (k - 1), v ⟨j.val, by omega⟩ + ∑ j : Fin (k - 1), u j =
            -∑ j : Fin (k - 1), (v ⟨j.val, by omega⟩ - u j) by rw [Finset.sum_sub_distrib]; ring,
          abs_neg]
        calc |∑ j : Fin (k - 1), (v ⟨j.val, by omega⟩ - u j)|
            ≤ ∑ j : Fin (k - 1), |v ⟨j.val, by omega⟩ - u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (k - 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => hv_init j
          _ = ((k - 1 : ℕ) : ℝ) := by simp
          _ ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k 1)
    -- Bound exp(-1/(4k) ∑ v_i^2) ≤ exp(k/4) * ∏_{i < k-1} exp(-1/(8k) u_i^2)
    have hexp_v_to_u : Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) ≤
        Real.exp ((k : ℝ) / 4) * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2) := by
      have hsq_le : ∀ i : Fin (k - 1), (u i) ^ 2 / 2 - 1 ≤ (v ⟨i.val, by omega⟩) ^ 2 := by
        intro i
        have h1 : |u i - v ⟨i.val, by omega⟩| ≤ 1 := by rw [abs_sub_comm]; exact hv_init i
        have h2 : (u i - v ⟨i.val, by omega⟩) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u i - v ⟨i.val, by omega⟩)]
        nlinarith [sq_nonneg (u i - 2 * v ⟨i.val, by omega⟩)]
      have hsum_ge : (1 / 2 : ℝ) * (∑ i : Fin (k - 1), (u i) ^ 2) - (k : ℝ) ≤ ∑ i : Fin k, (v i) ^ 2 := by
        have hk_eq : (k - 1) + 1 = k := by omega
        let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
        have hsplit : ∑ i : Fin k, (v i) ^ 2 =
            (∑ j : Fin (k - 1), (v ⟨j.val, by omega⟩) ^ 2) + (v ⟨k - 1, by omega⟩) ^ 2 := by
          rw [← Fintype.sum_equiv e (fun i => (v (e i)) ^ 2) (fun i => (v i) ^ 2) (fun _ => rfl),
            Fin.sum_univ_castSucc]; rfl
        rw [hsplit]
        have hsum_init : ∑ j : Fin (k - 1), ((u j) ^ 2 / 2 - 1) ≤ ∑ j : Fin (k - 1), (v ⟨j.val, by omega⟩) ^ 2 :=
          Finset.sum_le_sum fun j _ => hsq_le j
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_init
        have hk1 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le k 1)
        nlinarith [sq_nonneg (v ⟨k - 1, by omega⟩)]
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (4 * (k : ℝ)))
      have : (1 / (4 * (k : ℝ))) * ((1 / 2 : ℝ) * ∑ i : Fin (k - 1), (u i) ^ 2 - (k : ℝ)) =
          (1 / (8 * (k : ℝ))) * ∑ i : Fin (k - 1), (u i) ^ 2 - 1 / 4 := by field_simp; ring
      have h14 : (1 / 4 : ℝ) ≤ (k : ℝ) / 4 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      linarith
    -- Bound descVandermonde(x) / (n/k)^{k(k-1)/4} ≤ (3 k)^{k(k-1)/2} * (1 + ∑ |u_i|)^{k(k-1)/2}!
    have hvd_bound : descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
        ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) ≤
        (3 * (k : ℝ)) ^ (k * (k - 1) / 2) * (1 + ∑ i : Fin (k - 1), |u i|) ^ (k * (k - 1) / 2) := by
      have hcard_pairs : ∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k * (k - 1) / 2 := by
        have h1 : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k - 1 - i.val := by
          intro i
          have heq : Finset.univ.filter (fun j : Fin k => i < j) =
              (Finset.Ioo i.val k).attach.image (fun m => ⟨m.1, (Finset.mem_Ioo.mp m.2).2⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Finset.mem_Ioo, Subtype.exists]
            exact ⟨fun hij => ⟨j.val, ⟨hij, j.isLt⟩, rfl⟩,
              fun ⟨m, ⟨him, _⟩, hjm⟩ => by have := congrArg Fin.val hjm; simp at this; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Nat.card_Ioo]; omega
        simp_rw [h1]
        rw [Fin.sum_univ_eq_sum_range (fun m => k - 1 - m)]
        have h2 : ∑ j ∈ Finset.range k, (k - 1 - j) = ∑ j ∈ Finset.range k, j :=
          Finset.sum_range_reflect (fun m => m) k
        rw [h2, Finset.sum_range_id]
      have hpow_eq : ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) =
          (Real.sqrt ((n : ℝ) / k)) ^ (k * (k - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnk_pos)]
        congr 1
        have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
        have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
            Nat.cast_one, Nat.cast_ofNat]
        rw [hcast]; ring
      rw [hpow_eq, ← hcard_pairs, ← Finset.prod_pow_eq_pow_sum]
      dsimp [descVandermonde]
      rw [← Finset.prod_div_distrib]
      have hprod_le : ∏ i : Fin k, (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            (((lam i + (k - 1 - i.val) : ℕ) : ℝ) - ((lam j + (k - 1 - j.val) : ℕ) : ℝ))) /
            (Real.sqrt ((n : ℝ) / k)) ^ (Finset.univ.filter (fun j : Fin k => i < j)).card ≤
          ∏ i : Fin k, ∏ _j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            (3 * (k : ℝ) * (1 + ∑ t : Fin (k - 1), |u t|)) := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
        · refine div_nonneg (Finset.prod_nonneg fun j hj => ?_) (by positivity)
          have hij : i < j := (Finset.mem_filter.mp hj).2
          have hanti : lam j ≤ lam i := (Finset.mem_filter.mp hlam).2.2 (le_of_lt hij)
          have : lam j + (k - 1 - j.val) ≤ lam i + (k - 1 - i.val) := by omega
          have : ((lam j + (k - 1 - j.val) : ℕ) : ℝ) ≤ ((lam i + (k - 1 - i.val) : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        · rw [← Finset.prod_const, ← Finset.prod_div_distrib]
          refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
          · refine div_nonneg ?_ (by positivity)
            have hij : i < j := (Finset.mem_filter.mp hj).2
            have hanti : lam j ≤ lam i := (Finset.mem_filter.mp hlam).2.2 (le_of_lt hij)
            have : lam j + (k - 1 - j.val) ≤ lam i + (k - 1 - i.val) := by omega
            have : ((lam j + (k - 1 - j.val) : ℕ) : ℝ) ≤ ((lam i + (k - 1 - i.val) : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          · have hij : i < j := (Finset.mem_filter.mp hj).2
            have hdiff_eq : (((lam i + (k - 1 - i.val) : ℕ) : ℝ) - ((lam j + (k - 1 - j.val) : ℕ) : ℝ)) /
                Real.sqrt ((n : ℝ) / k) =
                (v i - v j) + ((j.val - i.val : ℕ) : ℝ) / Real.sqrt ((n : ℝ) / k) := by
              have hji : (k - 1 - i.val : ℕ) - (k - 1 - j.val : ℕ) = j.val - i.val := by have := j.isLt; omega
              dsimp [v]; push_cast
              have hsub : ((k - 1 - i.val : ℕ) : ℝ) - ((k - 1 - j.val : ℕ) : ℝ) = ((j.val - i.val : ℕ) : ℝ) := by
                rw [← Nat.cast_sub (by have := j.isLt; omega), hji]
              rw [← sub_div, ← add_div]; congr 1; linarith
            rw [hdiff_eq]
            have hvi : |v i| ≤ (k : ℝ) + ∑ t : Fin (k - 1), |u t| := by
              have hez : |extendZero hk u i| ≤ ∑ t : Fin (k - 1), |u t| := by
                dsimp [extendZero]
                split_ifs with hi'
                · exact Finset.single_le_sum (f := fun t : Fin (k - 1) => |u t|) (fun _ _ => abs_nonneg _)
                    (Finset.mem_univ (⟨i.val, hi'⟩ : Fin (k - 1)))
                · rw [abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
              calc |v i| = |(v i - extendZero hk u i) + extendZero hk u i| := by ring_nf
                _ ≤ |v i - extendZero hk u i| + |extendZero hk u i| := abs_add_le _ _
                _ ≤ (k : ℝ) + ∑ t : Fin (k - 1), |u t| := add_le_add (hv_diff i) hez
            have hvj : |v j| ≤ (k : ℝ) + ∑ t : Fin (k - 1), |u t| := by
              have hez : |extendZero hk u j| ≤ ∑ t : Fin (k - 1), |u t| := by
                dsimp [extendZero]
                split_ifs with hj'
                · exact Finset.single_le_sum (f := fun t : Fin (k - 1) => |u t|) (fun _ _ => abs_nonneg _)
                    (Finset.mem_univ (⟨j.val, hj'⟩ : Fin (k - 1)))
                · rw [abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
              calc |v j| = |(v j - extendZero hk u j) + extendZero hk u j| := by ring_nf
                _ ≤ |v j - extendZero hk u j| + |extendZero hk u j| := abs_add_le _ _
                _ ≤ (k : ℝ) + ∑ t : Fin (k - 1), |u t| := add_le_add (hv_diff j) hez
            have hji_le : ((j.val - i.val : ℕ) : ℝ) / Real.sqrt ((n : ℝ) / k) ≤ (k : ℝ) := by
              have h1 : ((j.val - i.val : ℕ) : ℝ) ≤ k := by exact_mod_cast (by have := j.isLt; omega : j.val - i.val ≤ k)
              exact le_trans (div_le_self (by positivity) hsq_ge1) h1
            have hsum_nonneg : 0 ≤ ∑ t : Fin (k - 1), |u t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
            calc (v i - v j) + ((j.val - i.val : ℕ) : ℝ) / Real.sqrt ((n : ℝ) / k)
                ≤ |v i| + |v j| + (k : ℝ) := by linarith [le_abs_self (v i), neg_le_abs (v j)]
              _ ≤ 3 * (k : ℝ) + 2 * ∑ t : Fin (k - 1), |u t| := by linarith
              _ ≤ 3 * (k : ℝ) * (1 + ∑ t : Fin (k - 1), |u t|) := by nlinarith
      exact hprod_le.trans_eq (by
        simp only [Finset.prod_const, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
    -- Rewrite the target expression cleanly in terms of multinomial * factorial ratio * descVandermonde!
    have hfac_split : ∀ i : Fin k,
        (((lam i + (k - 1 - i.val)).factorial : ℕ) : ℝ) =
        ((lam i).factorial : ℝ) * ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ) := by
      intro i
      generalize (k - 1 - i.val) = m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← Nat.add_assoc,
          Nat.factorial_succ, Nat.cast_mul, mul_comm]
    have hprod_fac : (∏ i : Fin k, (((lam i + (k - 1 - i.val)).factorial : ℕ) : ℝ)) =
        (∏ i : Fin k, ((lam i).factorial : ℝ)) *
        (∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ)) := by
      simp_rw [hfac_split, Finset.prod_mul_distrib]
    -- Now split into BULK (∀ i, lam i ≥ n / (2k)) vs TAIL (∃ i, lam i < n / (2k))!
    have hcore_bound :
        (Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
        (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
          (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
            ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))) *
        Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) ≤
        (2 * (k : ℝ)) ^ (k * k) * (1 + Btail) := by
      have hprod_ge1 : (1 : ℝ) ≤ ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ) := by
        rw [← Finset.prod_const_one]
        refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => ?_
        rw [← Finset.prod_const_one]
        refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun r hr => ?_
        have := (Finset.mem_Icc.mp hr).1; exact_mod_cast (by omega : 1 ≤ lam i + r)
      have hsqrt_ge1 : (1 : ℝ) ≤ ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ)) := by
        calc (1 : ℝ) = ∏ _i : Fin k, (1 : ℝ) := (Finset.prod_const_one).symm
          _ ≤ ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => Real.one_le_sqrt.mpr (le_max_left 1 _)
      by_cases hbulk : ∀ i : Fin k, (n : ℝ) / (2 * (k : ℝ)) ≤ (lam i : ℝ)
      · -- BULK: every lam i ≥ n / (2k)!
        have hexp1 : Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have : 0 ≤ ∑ i : Fin k, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hk_pos)]
        have hsqrt_lb : ((n : ℝ) / (2 * (k : ℝ))) ^ ((k : ℝ) / 2) ≤
            ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ)) := by
          calc ((n : ℝ) / (2 * (k : ℝ))) ^ ((k : ℝ) / 2)
              = (Real.sqrt ((n : ℝ) / (2 * (k : ℝ)))) ^ k := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
            _ = ∏ _i : Fin k, Real.sqrt ((n : ℝ) / (2 * (k : ℝ))) := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ)) :=
                Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) fun i _ =>
                  Real.sqrt_le_sqrt (le_trans (hbulk i) (le_max_right _ _))
        have hfac_lb : ((n : ℝ) / (2 * (k : ℝ))) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤
            ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ) := by
          have hsum_deg : ∑ i : Fin k, (k - 1 - i.val) = k * (k - 1) / 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun m => k - 1 - m)]
            have h2 : ∑ j ∈ Finset.range k, (k - 1 - j) = ∑ j ∈ Finset.range k, j :=
              Finset.sum_range_reflect (fun m => m) k
            rw [h2, Finset.sum_range_id]
          have hpow_nat : ((n : ℝ) / (2 * (k : ℝ))) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) =
              ((n : ℝ) / (2 * (k : ℝ))) ^ (k * (k - 1) / 2) := by
            rw [← Real.rpow_natCast]; congr 1
            have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
            rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
              Nat.cast_one, Nat.cast_ofNat]
          rw [hpow_nat, ← hsum_deg, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
          have hcard : (Finset.Icc 1 (k - 1 - i.val)).card = k - 1 - i.val := by simp
          calc ((n : ℝ) / (2 * (k : ℝ))) ^ (k - 1 - i.val)
              = ∏ _r ∈ Finset.Icc 1 (k - 1 - i.val), ((n : ℝ) / (2 * (k : ℝ))) := by
                rw [Finset.prod_const, hcard]
            _ ≤ ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ) := by
                refine Finset.prod_le_prod (fun _ _ => (by positivity : (0 : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ)))) fun r _ => ?_
                have : (lam i : ℝ) ≤ ((lam i + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
                linarith [hbulk i]
        have hr1 : Real.sqrt (n : ℝ) / (∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
            ((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ (2 * (k : ℝ)) ^ k := by
          calc Real.sqrt (n : ℝ) / (∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
                ((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2)
              ≤ Real.sqrt (n : ℝ) / ((n : ℝ) / (2 * (k : ℝ))) ^ ((k : ℝ) / 2) *
                ((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
                gcongr
            _ = (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (k : ℝ) := by
                rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                  show (n : ℝ) / (2 * (k : ℝ)) = ((n : ℝ) / k) / 2 by ring,
                  Real.div_rpow (le_of_lt hnk_pos) (by norm_num : (0 : ℝ) ≤ 2),
                  Real.div_rpow (le_of_lt hn_pos) (le_of_lt hk_pos),
                  Real.div_rpow (le_of_lt hn_pos) (le_of_lt hk_pos)]
                have hk1 : (((k - 1 : ℕ) : ℝ) / 2) = (k : ℝ) / 2 - 1 / 2 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
                rw [hk1, Real.rpow_sub hn_pos, Real.rpow_sub hk_pos]
                have hne1 : (n : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := by positivity
                have hne2 : (k : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := by positivity
                have hne3 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
                have hne4 : (k : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
                have hne5 : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := by positivity
                field_simp
            _ ≤ (2 * (k : ℝ)) ^ k := by
                have h2 : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ k := by
                  rw [← Real.rpow_natCast]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                have hk2 : Real.sqrt (k : ℝ) ≤ (k : ℝ) ^ k := by
                  have hle1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
                  have hsqle : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
                    nlinarith [Real.sq_sqrt (le_of_lt hk_pos), Real.sqrt_nonneg (k : ℝ)]
                  calc Real.sqrt (k : ℝ) ≤ (k : ℝ) := hsqle
                    _ = (k : ℝ) ^ 1 := (pow_one _).symm
                    _ ≤ (k : ℝ) ^ k := pow_le_pow_right₀ hle1 (by omega)
                rw [mul_pow]
                exact mul_le_mul h2 hk2 (by positivity) (by positivity)
        have hr2 : ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
            (∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ)) ≤
            (2 * (k : ℝ)) ^ (k * (k - 1)) := by
          calc ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
                (∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))
              ≤ ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
                ((n : ℝ) / (2 * (k : ℝ))) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
                gcongr
            _ = (2 : ℝ) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
                rw [← Real.div_rpow (le_of_lt hnk_pos) (by positivity)]
                congr 1; field_simp
            _ ≤ (2 * (k : ℝ)) ^ (k * (k - 1)) := by
                rw [← Real.rpow_natCast]
                have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
                calc (2 : ℝ) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2)
                    ≤ (2 : ℝ) ^ ((k * (k - 1) : ℕ) : ℝ) := by
                      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
                      nlinarith
                  _ ≤ (2 * (k : ℝ)) ^ ((k * (k - 1) : ℕ) : ℝ) := by
                      apply Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
        have hmul_b : (2 * (k : ℝ)) ^ k * (2 * (k : ℝ)) ^ (k * (k - 1)) = (2 * (k : ℝ)) ^ (k * k) := by
          rw [← pow_add]; congr 1
          have : k + k * (k - 1) = k * k := by
            have hk1 : k = (k - 1) + 1 := by omega
            calc k + k * (k - 1) = k * (1 + (k - 1)) := by ring
              _ = k * k := by rw [show 1 + (k - 1) = k by omega]
          exact this
        calc (Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
              (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
                (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
                  ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))) *
              Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2)
            = ((Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
                ((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
              (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
                ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ)) *
              Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) := by ring
          _ ≤ (2 * (k : ℝ)) ^ k * (2 * (k : ℝ)) ^ (k * (k - 1)) * 1 := by
              refine mul_le_mul (mul_le_mul hr1 hr2 (by positivity) (by positivity)) hexp1 (by positivity) (by positivity)
          _ = (2 * (k : ℝ)) ^ (k * k) := by rw [mul_one, hmul_b]
          _ ≤ (2 * (k : ℝ)) ^ (k * k) * (1 + Btail) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
      · -- TAIL: ∃ i0, lam i0 < n / (2k), so v_{i0}^2 ≥ n / (4k), giving exp(-n / (16 k^2))!
        push Not at hbulk
        obtain ⟨i0, hi0⟩ := hbulk
        have hv0_sq : (n : ℝ) / (4 * (k : ℝ)) ≤ (v i0) ^ 2 := by
          dsimp [v]
          have hsub : (n : ℝ) / (2 * (k : ℝ)) ≤ (n : ℝ) / k - (lam i0 : ℝ) := by
            have : (n : ℝ) / k = 2 * ((n : ℝ) / (2 * (k : ℝ))) := by ring
            linarith
          have hsq : ((n : ℝ) / (2 * (k : ℝ))) ^ 2 ≤ ((lam i0 : ℝ) - (n : ℝ) / k) ^ 2 := by
            have : ((lam i0 : ℝ) - (n : ℝ) / k) ^ 2 = ((n : ℝ) / k - (lam i0 : ℝ)) ^ 2 := by ring
            rw [this]
            exact pow_le_pow_left₀ (by positivity) hsub 2
          rw [div_pow, Real.sq_sqrt (le_of_lt hnk_pos), le_div_iff₀ hnk_pos]
          have : (n : ℝ) / (4 * (k : ℝ)) * ((n : ℝ) / k) = ((n : ℝ) / (2 * (k : ℝ))) ^ 2 := by ring
          linarith
        have hsum_v_ge : (n : ℝ) / (4 * (k : ℝ)) ≤ ∑ i : Fin k, (v i) ^ 2 :=
          le_trans hv0_sq (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i0))
        have hexp_tail : Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) ≤
            Real.exp (-(n : ℝ) / (16 * (k : ℝ) ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left hsum_v_ge (by positivity : (0 : ℝ) ≤ 1 / (4 * (k : ℝ)))
          have h1 : (1 / (4 * (k : ℝ))) * ((n : ℝ) / (4 * (k : ℝ))) = (n : ℝ) / (16 * (k : ℝ) ^ 2) := by ring
          have h2 : -(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2 = -((1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) := by ring
          have h3 : -(n : ℝ) / (16 * (k : ℝ) ^ 2) = -((n : ℝ) / (16 * (k : ℝ) ^ 2)) := by ring
          linarith
        have hpoly_le : Real.sqrt (n : ℝ) * (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
            ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2)) ≤ (n : ℝ) ^ M := by
          have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
          have h2 : ((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k))) (by positivity)
          have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
          have h3 : ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤ (n : ℝ) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k)))
              (by nlinarith)
          calc Real.sqrt (n : ℝ) * (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
                ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2))
              ≤ (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) *
                (n : ℝ) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2)) :=
                mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity) (by positivity)
            _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (((k - 1 : ℕ) : ℝ) / 2) + (k : ℝ) * ((k : ℝ) - 1) / 2) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ (n : ℝ) ^ (M : ℝ) := by
                apply Real.rpow_le_rpow_of_exponent_le hn1r
                dsimp [M]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
                have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
                nlinarith
            _ = (n : ℝ) ^ M := Real.rpow_natCast _ _
        calc (Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
              (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
                (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
                  ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))) *
              Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2)
            ≤ Real.sqrt (n : ℝ) * (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
                ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2)) *
              Real.exp (-(n : ℝ) / (16 * (k : ℝ) ^ 2)) := by
              refine mul_le_mul (mul_le_mul (div_le_self (by positivity) hsqrt_ge1)
                (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hprod_ge1) (by positivity))
                (by positivity) (by positivity)) hexp_tail (by positivity) (by positivity)
          _ ≤ (n : ℝ) ^ M * Real.exp (-(n : ℝ) / (16 * (k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hpoly_le (by positivity)
          _ ≤ Btail := hBtail n
          _ ≤ (2 * (k : ℝ)) ^ (k * k) * (1 + Btail) := by
              have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
              have h1 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ (k * k) :=
                one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * (k : ℝ))
              nlinarith
    -- Combine multinomial_kl_bound + hcore_bound + hexp_v_to_u + hvd_bound!
    have hsplit_exp : Real.exp (-(1 / (2 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) =
        Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) *
        Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew : (n.factorial : ℝ) * descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
          (∏ i : Fin k, (((lam i + (k - 1 - i.val)).factorial : ℕ) : ℝ)) /
          (normConst n k * ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2)) =
        ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ)) *
        ((n.factorial : ℝ) / ((k : ℝ) ^ n * ∏ i : Fin k, ((lam i).factorial : ℝ))) *
        (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
          (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
            ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))) *
        (descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
          ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) := by
      rw [hprod_fac]
      dsimp [normConst]
      have hinv1 : ((k : ℝ) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2) =
          (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2))⁻¹ := by
        rw [← Real.inv_rpow (le_of_lt hnk_pos), inv_div]
      have hinv2 : ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) =
          (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4))⁻¹ := by
        rw [← Real.inv_rpow (le_of_lt hnk_pos), inv_div]
      have hpow2 : ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) =
          ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) *
          ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) := by
        rw [← Real.rpow_add hnk_pos]; congr 1; ring
      rw [hinv1, hinv2, hpow2]
      have hne1 : Real.sqrt (k : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hk_pos
      have hne2 : (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      have hne3 : (k : ℝ) ^ n ≠ 0 := by positivity
      have hne4 : ((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      have hne5 : ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) ≠ 0 := by positivity
      have hne6 : (∏ i : Fin k, ((lam i).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne7 : (∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun r hr => by
          have := (Finset.mem_Icc.mp hr).1; positivity
      field_simp
    have hvd_nonneg : 0 ≤ descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
        ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) := by
      refine div_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_) (by positivity)
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hanti : lam j ≤ lam i := (Finset.mem_filter.mp hlam).2.2 (le_of_lt hij)
      have : lam j + (k - 1 - j.val) ≤ lam i + (k - 1 - i.val) := by omega
      have : ((lam j + (k - 1 - j.val) : ℕ) : ℝ) ≤ ((lam i + (k - 1 - i.val) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [hrew]
    have hkl_b := multinomial_kl_bound hk hn1 lam hlam
    calc ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ)) *
          ((n.factorial : ℝ) / ((k : ℝ) ^ n * ∏ i : Fin k, ((lam i).factorial : ℝ))) *
          (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
            (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
              ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))) *
          (descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
            ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4))
        ≤ ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ)) *
          ((Real.exp 1 * Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
            Real.exp (-(1 / (2 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2)) *
          (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
            (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
              ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))) *
          (descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
            ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) := by
          gcongr
      _ = ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ)) * Real.exp 1 *
          ((Real.sqrt (n : ℝ) / ∏ i : Fin k, Real.sqrt (max (1 : ℝ) (lam i : ℝ))) *
            (((n : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) *
              (((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
                ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lam i + r : ℕ) : ℝ))) *
            Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2)) *
          Real.exp (-(1 / (4 * (k : ℝ))) * ∑ i : Fin k, (v i) ^ 2) *
          (descVandermonde (fun i : Fin k => ((lam i + (k - 1 - i.val) : ℕ) : ℝ)) /
            ((n : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) := by
          rw [hsplit_exp]; ring
      _ ≤ ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ)) * Real.exp 1 *
          ((2 * (k : ℝ)) ^ (k * k) * (1 + Btail)) *
          (Real.exp ((k : ℝ) / 4) * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) *
          ((3 * (k : ℝ)) ^ (k * (k - 1) / 2) * (1 + ∑ i : Fin (k - 1), |u i|) ^ (k * (k - 1) / 2)) := by
          gcongr
      _ = Cconst * (1 + ∑ i : Fin (k - 1), |u i|) ^ (k * (k - 1) / 2) *
          ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2) := by
          dsimp [Cconst]; ring
  · -- u is not in any cubeOf n k hk lam, so gFun n k hk u = 0!
    have hg0 : gFun n k hk u = 0 := by
      dsimp [gFun]
      refine Finset.sum_eq_zero fun lam hlam => ?_
      exact Set.indicator_of_notMem (fun hu => hex ⟨lam, hlam, hu⟩) _
    rw [hg0, norm_zero]
    positivity

private lemma integrable_dominating {k : ℕ} (hk : 2 ≤ k) (C : ℝ) :
    Integrable (fun u : Fin (k - 1) → ℝ =>
      C * (1 + ∑ i : Fin (k - 1), |u i|) ^ (k * (k - 1) / 2) *
        ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  let D : ℕ := k * (k - 1) / 2
  -- Bound (1 + ∑ |u i|)^D ≤ k^D * (1 + ∑ |u i|^D) using max!
  have hbound : ∀ u : Fin (k - 1) → ℝ,
      ‖C * (1 + ∑ i : Fin (k - 1), |u i|) ^ D *
          ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)‖ ≤
      |C| * (k : ℝ) ^ D * ((∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) +
        ∑ j : Fin (k - 1), |u j| ^ D * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) := by
    intro u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (show 0 ≤ 1 + ∑ i : Fin (k - 1), |u i| from add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
      abs_of_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)]
    let m : ℝ := max 1 (Finset.univ.sup' (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun i : Fin (k - 1) => |u i|))
    have hm1 : 1 ≤ m := le_max_left _ _
    have hmi : ∀ i : Fin (k - 1), |u i| ≤ m := fun i =>
      le_trans (Finset.le_sup' (fun i : Fin (k - 1) => |u i|) (Finset.mem_univ i)) (le_max_right _ _)
    have hsum_le : 1 + ∑ i : Fin (k - 1), |u i| ≤ (k : ℝ) * m := by
      have h1 : ∑ i : Fin (k - 1), |u i| ≤ ((k - 1 : ℕ) : ℝ) * m := by
        calc ∑ i : Fin (k - 1), |u i| ≤ ∑ _i : Fin (k - 1), m := Finset.sum_le_sum fun i _ => hmi i
          _ = ((k - 1 : ℕ) : ℝ) * m := by simp
      have hk1 : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = k := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      nlinarith
    have hm_pow : m ^ D ≤ 1 + ∑ j : Fin (k - 1), |u j| ^ D := by
      rcases le_total (Finset.univ.sup' (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun i : Fin (k - 1) => |u i|)) 1 with hle | hge
      · have : m = 1 := max_eq_left hle
        rw [this, one_pow]
        linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin (k - 1) => |u j| ^ D)
          (fun j _ => pow_nonneg (abs_nonneg _) D)]
      · obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup'
          (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun i : Fin (k - 1) => |u i|)
        have : m = |u j0| := by dsimp only [m]; rw [max_eq_right hge, hj0]
        rw [this]
        have hle' : |u j0| ^ D ≤ ∑ j : Fin (k - 1), |u j| ^ D :=
          Finset.single_le_sum (f := fun j : Fin (k - 1) => |u j| ^ D)
            (fun j _ => pow_nonneg (abs_nonneg _) D) (Finset.mem_univ j0)
        linarith
    have hpow : (1 + ∑ i : Fin (k - 1), |u i|) ^ D ≤ (k : ℝ) ^ D * (1 + ∑ j : Fin (k - 1), |u j| ^ D) := by
      calc (1 + ∑ i : Fin (k - 1), |u i|) ^ D
          ≤ ((k : ℝ) * m) ^ D := pow_le_pow_left₀ (by positivity) hsum_le D
        _ = (k : ℝ) ^ D * m ^ D := mul_pow _ _ _
        _ ≤ (k : ℝ) ^ D * (1 + ∑ j : Fin (k - 1), |u j| ^ D) :=
            mul_le_mul_of_nonneg_left hm_pow (by positivity)
    rw [mul_assoc, mul_add, ← Finset.sum_mul]
    calc |C| * ((1 + ∑ i : Fin (k - 1), |u i|) ^ D * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2))
        ≤ |C| * (((k : ℝ) ^ D * (1 + ∑ j : Fin (k - 1), |u j| ^ D)) *
            ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) := by
          gcongr
      _ = |C| * (k : ℝ) ^ D * (1 * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2) +
          (∑ j : Fin (k - 1), |u j| ^ D) * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) := by ring
      _ = _ := by rw [one_mul, Finset.sum_mul, mul_add]
  have hint_dom : Integrable (fun u : Fin (k - 1) → ℝ =>
      |C| * (k : ℝ) ^ D * ((∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) +
        ∑ j : Fin (k - 1), |u j| ^ D * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2))) := by
    apply Integrable.const_mul
    apply Integrable.add
    · exact MeasureTheory.Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by positivity)
    · refine integrable_finset_sum _ fun j _ => ?_
      have heq : (fun u : Fin (k - 1) → ℝ =>
          |u j| ^ D * ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) =
          fun u => ∏ i : Fin (k - 1),
            (if i = j then |u i| ^ D * Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)
             else Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2)) := by
        ext u
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc, if_pos rfl]
        congr 1
        refine Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]
      rw [heq]
      let g : Fin (k - 1) → ℝ → ℝ := fun i t =>
        if i = j then |t| ^ D * Real.exp (-(1 / (8 * (k : ℝ))) * t ^ 2)
        else Real.exp (-(1 / (8 * (k : ℝ))) * t ^ 2)
      have hgi : ∀ i : Fin (k - 1), Integrable (g i) volume := fun i => by
        dsimp only [g]
        split_ifs
        · exact integrable_abs_pow_mul_exp D (a := 1 / (8 * (k : ℝ))) (by positivity)
        · exact integrable_exp_neg_mul_sq (by positivity)
      exact MeasureTheory.Integrable.fintype_prod (f := g) hgi
  refine hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall hbound)

-- 3.6: Pointwise a.e. convergence of gFun n k hk u to Set.indicator {StrictAnti (extendZero hk u)} (...)
set_option maxHeartbeats 800000 in
private lemma gFun_ae_tendsto {k : ℕ} (hk : 2 ≤ k) :
    ∀ᵐ u : Fin (k - 1) → ℝ,
      Tendsto (fun n : ℕ => gFun (n + k) k hk u) atTop
        (𝓝 (Set.indicator {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)}
          (fun u => descVandermonde (extendZero hk u) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2)) u)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  -- Exclude the measure-zero union of hyperplanes {u | ∃ i ≠ j, extendZero hk u i = extendZero hk u j}!
  let diag : Set (Fin (k - 1) → ℝ) :=
    ⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {u : Fin (k - 1) → ℝ | extendZero hk u i = extendZero hk u j}
  have hdiag_null : (volume : Measure (Fin (k - 1) → ℝ)) diag = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    let S : Submodule ℝ (Fin (k - 1) → ℝ) :=
      { carrier := {u | extendZero hk u i = extendZero hk u j}
        add_mem' := fun {u1 u2} h1 h2 => by
          simp only [Set.mem_setOf_eq] at h1 h2 ⊢
          have hlin : ∀ t : Fin k, extendZero hk (u1 + u2) t = extendZero hk u1 t + extendZero hk u2 t := by
            intro t; dsimp [extendZero]; split_ifs
            · rfl
            · simp [Finset.sum_add_distrib]; ring
          rw [hlin i, hlin j, h1, h2]
        zero_mem' := by simp [extendZero]
        smul_mem' := fun c {u} hu => by
          simp only [Set.mem_setOf_eq] at hu ⊢
          have hlin : ∀ t : Fin k, extendZero hk (c • u) t = c * extendZero hk u t := by
            intro t; dsimp [extendZero]; split_ifs
            · rfl
            · simp [Finset.mul_sum]
          rw [hlin i, hlin j, hu] }
    have hne_top : S ≠ ⊤ := by
      intro htop
      -- Pick a basis vector Pi.single a 1 that separates i and j!
      by_cases hi : i.val < k - 1
      · have hmem : (Pi.single ⟨i.val, hi⟩ (1 : ℝ) : Fin (k - 1) → ℝ) ∈ S := by rw [htop]; trivial
        change extendZero hk (Pi.single ⟨i.val, hi⟩ (1 : ℝ)) i =
          extendZero hk (Pi.single ⟨i.val, hi⟩ (1 : ℝ)) j at hmem
        dsimp [extendZero] at hmem
        rw [dif_pos hi, Pi.single_eq_same] at hmem
        by_cases hj : j.val < k - 1
        · have hne_ji : (⟨j.val, hj⟩ : Fin (k - 1)) ≠ ⟨i.val, hi⟩ :=
            fun h => hij (Fin.ext (congrArg Fin.val h).symm)
          rw [dif_pos hj, Pi.single_eq_of_ne hne_ji] at hmem
          norm_num at hmem
        · rw [dif_neg hj, Finset.sum_eq_single ⟨i.val, hi⟩] at hmem
          · simp at hmem; norm_num at hmem
          · intro t _ hne; exact Pi.single_eq_of_ne hne 1
          · intro h; exact absurd (Finset.mem_univ _) h
      · have hj : j.val < k - 1 := by
          have := i.isLt; have := j.isLt
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        have hmem : (Pi.single ⟨j.val, hj⟩ (1 : ℝ) : Fin (k - 1) → ℝ) ∈ S := by rw [htop]; trivial
        change extendZero hk (Pi.single ⟨j.val, hj⟩ (1 : ℝ)) i =
          extendZero hk (Pi.single ⟨j.val, hj⟩ (1 : ℝ)) j at hmem
        dsimp [extendZero] at hmem
        rw [dif_neg hi, dif_pos hj, Pi.single_eq_same, Finset.sum_eq_single ⟨j.val, hj⟩] at hmem
        · simp at hmem; norm_num at hmem
        · intro t _ hne; exact Pi.single_eq_of_ne hne 1
        · intro h; exact absurd (Finset.mem_univ _) h
    exact Measure.addHaar_submodule volume S hne_top
  filter_upwards [compl_mem_ae_iff.mpr hdiag_null] with u hu
  have hu_inj : ∀ i j : Fin k, i ≠ j → extendZero hk u i ≠ extendZero hk u j := by
    intro i j hij heq
    apply hu
    simp only [diag, Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨i, j, hij, heq⟩
  -- Define the floor shape lam_n for n ≥ k:
  let rawInt : ℕ → Fin k → ℤ := fun n i =>
    if h : i.val < k - 1 then ⌊(n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u ⟨i.val, h⟩⌋
    else (n : ℤ) - ∑ j : Fin (k - 1), ⌊(n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j⌋
  have hraw_approx : ∀ (n : ℕ) (i : Fin k),
      |(rawInt n i : ℝ) - ((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * extendZero hk u i)| ≤ (k : ℝ) := by
    intro n i
    by_cases hi : i.val < k - 1
    · simp only [rawInt, extendZero, dif_pos hi]
      have h1 := Int.floor_le ((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u ⟨i.val, hi⟩)
      have h2 := Int.lt_floor_add_one ((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u ⟨i.val, hi⟩)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [abs_le]; constructor <;> linarith
    · simp only [rawInt, extendZero, dif_neg hi, Int.cast_sub, Int.cast_natCast, Int.cast_sum]
      have hsum_eq : (n : ℝ) - ∑ j : Fin (k - 1), ((⌊(n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j⌋ : ℤ) : ℝ) -
          ((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * (-∑ j : Fin (k - 1), u j)) =
          ∑ j : Fin (k - 1), (((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j) -
            ((⌊(n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j⌋ : ℤ) : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hk1]; field_simp; ring
      rw [hsum_eq]
      calc |∑ j : Fin (k - 1), (((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j) -
              ((⌊(n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j⌋ : ℤ) : ℝ))|
          ≤ ∑ j : Fin (k - 1), |((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j) -
              ((⌊(n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j⌋ : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (k - 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            have h1 := Int.floor_le ((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j)
            have h2 := Int.lt_floor_add_one ((n : ℝ) / k + Real.sqrt ((n : ℝ) / k) * u j)
            rw [abs_le]; constructor <;> linarith
        _ = ((k - 1 : ℕ) : ℝ) := by simp
        _ ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k 1)
  have hraw_div : ∀ i : Fin k,
      Tendsto (fun m : ℕ => ((rawInt (m + k) i : ℝ) - ((m + k : ℕ) : ℝ) / k) /
          Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 (extendZero hk u i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by
      have ht : Tendsto (fun m : ℕ => Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos)
      exact (tendsto_const_nhds (x := (k : ℝ))).div_atTop ht)
    have hsq_pos : 0 < Real.sqrt (((m + k : ℕ) : ℝ) / k) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, show ((rawInt (m + k) i : ℝ) - ((m + k : ℕ) : ℝ) / k) /
          Real.sqrt (((m + k : ℕ) : ℝ) / k) - extendZero hk u i =
        ((rawInt (m + k) i : ℝ) - (((m + k : ℕ) : ℝ) / k +
          Real.sqrt (((m + k : ℕ) : ℝ) / k) * extendZero hk u i)) /
          Real.sqrt (((m + k : ℕ) : ℝ) / k) by field_simp; ring,
      abs_div, abs_of_pos hsq_pos]
    exact div_le_div_of_nonneg_right (hraw_approx (m + k) i) (le_of_lt hsq_pos)
  by_cases hsa : StrictAnti (extendZero hk u)
  · -- Case 1: u is strictly in the interior of H_k!
    rw [Set.indicator_of_mem hsa]
    -- Eventually rawInt (m + k) is strictly decreasing and ≥ 1, hence a validShape!
    have hev_valid : ∀ᶠ m : ℕ in atTop,
        (∀ i : Fin k, 1 ≤ rawInt (m + k) i) ∧
        (∀ i j : Fin k, i < j → rawInt (m + k) j < rawInt (m + k) i) := by
      have h1 : ∀ i : Fin k, ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ (rawInt (m + k) i : ℝ) := by
        intro i
        have ht : Tendsto (fun m : ℕ => (rawInt (m + k) i : ℝ) / (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 1) := by
          have hsq : Tendsto (fun m : ℕ => 1 / Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos))
          have hmul := (hraw_div i).mul hsq
          rw [mul_zero] at hmul
          have hadd := tendsto_const_nhds (x := (1 : ℝ)).add hmul
          rw [add_zero] at hadd
          refine hadd.congr' ?_
          filter_upwards with m
          have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
          have hsq_eq : Real.sqrt (((m + k : ℕ) : ℝ) / k) ^ 2 = ((m + k : ℕ) : ℝ) / k := Real.sq_sqrt (le_of_lt hnk_pos)
          have hsq_ne : Real.sqrt (((m + k : ℕ) : ℝ) / k) ≠ 0 := Real.sqrt_ne_zero'.mpr hnk_pos
          field_simp; rw [hsq_eq]; field_simp; ring
        have hgt : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) < (rawInt (m + k) i : ℝ) / (((m + k : ℕ) : ℝ) / k) :=
          ht.eventually (Ioi_mem_nhds (by norm_num))
        have hbig : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ ((m + k : ℕ) : ℝ) / k :=
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos).eventually
            (Filter.eventually_ge_atTop 2)
        filter_upwards [hgt, hbig] with m hm1 hm2
        have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
        have := (lt_div_iff₀ hnk_pos).mp hm1
        linarith
      have h2 : ∀ i j : Fin k, i < j → ∀ᶠ m : ℕ in atTop, (rawInt (m + k) j : ℝ) < (rawInt (m + k) i : ℝ) := by
        intro i j hij
        have hdiff := (hraw_div i).sub (hraw_div j)
        have hpos : 0 < extendZero hk u i - extendZero hk u j := sub_pos.mpr (hsa hij)
        filter_upwards [hdiff.eventually (Ioi_mem_nhds hpos)] with m hm
        have hsq_pos : 0 < Real.sqrt (((m + k : ℕ) : ℝ) / k) := Real.sqrt_pos.mpr (by positivity)
        rw [← sub_div, div_pos_iff_of_pos_right hsq_pos] at hm
        linarith
      rw [Filter.eventually_and]
      constructor
      · rw [Filter.eventually_all]
        intro i; filter_upwards [h1 i] with m hm; exact_mod_cast hm
      · rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
        by_cases hij : i < j
        · filter_upwards [h2 i j hij] with m hm _; exact_mod_cast hm
        · exact Filter.Eventually.of_forall fun _ h => absurd h hij
    -- Define the natural shape lamN m i := (rawInt (m + k) i).toNat
    let lamN : ℕ → Fin k → ℕ := fun m i => (rawInt (m + k) i).toNat
    have hev_lam : ∀ᶠ m : ℕ in atTop,
        lamN m ∈ validShapes (m + k) k ∧ u ∈ cubeOf (m + k) k hk (lamN m) ∧
        ∀ i : Fin k, ((lamN m i : ℕ) : ℝ) = (rawInt (m + k) i : ℝ) ∧ 1 ≤ lamN m i := by
      filter_upwards [hev_valid] with m ⟨hpos, hanti⟩
      have hcast : ∀ i : Fin k, ((lamN m i : ℕ) : ℤ) = rawInt (m + k) i := fun i =>
        Int.toNat_of_nonneg (by linarith [hpos i])
      have hsum_int : ∑ i : Fin k, rawInt (m + k) i = (m + k : ℤ) := by
        have hk_eq : (k - 1) + 1 = k := by omega
        let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
        have hsp : ∑ i : Fin k, rawInt (m + k) i =
            (∑ j : Fin (k - 1), rawInt (m + k) ⟨j.val, by omega⟩) + rawInt (m + k) ⟨k - 1, by omega⟩ := by
          rw [← Fintype.sum_equiv e (fun i => rawInt (m + k) (e i)) (rawInt (m + k)) (fun _ => rfl),
            Fin.sum_univ_castSucc]; rfl
        rw [hsp]
        have hinit : ∀ j : Fin (k - 1), rawInt (m + k) ⟨j.val, by omega⟩ =
            ⌊((m + k : ℕ) : ℝ) / k + Real.sqrt (((m + k : ℕ) : ℝ) / k) * u j⌋ := fun j => by
          simp [rawInt, j.isLt]
        simp_rw [hinit]
        simp [rawInt]
      have hsum_nat : ∑ i : Fin k, lamN m i = m + k := by
        have : ((∑ i : Fin k, lamN m i : ℕ) : ℤ) = ((m + k : ℕ) : ℤ) := by
          rw [Nat.cast_sum]; simp_rw [hcast]; exact hsum_int
        exact_mod_cast this
      have hmem_vs : lamN m ∈ validShapes (m + k) k := by
        rw [validShapes, Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum_nat, ?_⟩
        · have hle : lamN m i ≤ ∑ j : Fin k, lamN m j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · intro i j hij
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_refl _
          · have hlt_int := hanti i j hlt
            rw [← hcast i, ← hcast j] at hlt_int
            exact le_of_lt (by exact_mod_cast hlt_int)
      have hu_cube : u ∈ cubeOf (m + k) k hk (lamN m) := by
        intro i _
        have hsq_pos : 0 < Real.sqrt (((m + k : ℕ) : ℝ) / k) := Real.sqrt_pos.mpr (by positivity)
        have hci : ((lamN m ⟨i.val, by omega⟩ : ℕ) : ℝ) =
            ((⌊((m + k : ℕ) : ℝ) / k + Real.sqrt (((m + k : ℕ) : ℝ) / k) * u i⌋ : ℤ) : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) (hcast ⟨i.val, by omega⟩)
          simpa [rawInt, i.isLt] using this
        rw [Set.mem_Ico, hci, div_le_iff₀ hsq_pos, lt_div_iff₀ hsq_pos]
        have hfl1 := Int.floor_le (((m + k : ℕ) : ℝ) / k + Real.sqrt (((m + k : ℕ) : ℝ) / k) * u i)
        have hfl2 := Int.lt_floor_add_one (((m + k : ℕ) : ℝ) / k + Real.sqrt (((m + k : ℕ) : ℝ) / k) * u i)
        constructor <;> linarith
      refine ⟨hmem_vs, hu_cube, fun i => ⟨by exact_mod_cast hcast i, ?_⟩⟩
      have h1 := hpos i; rw [← hcast i] at h1; exact_mod_cast h1
    -- Now compute the limit of the 4 factors of gFun (m + k) k hk u!
    -- Factor 1: Stirling prefactors → 1
    have hlim_stirling : Tendsto (fun m : ℕ =>
        ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ)) *
        (Stirling.stirlingSeq (m + k) / ∏ i : Fin k, Stirling.stirlingSeq (lamN m i)) *
        (Real.sqrt (2 * ((m + k : ℕ) : ℝ)) / ∏ i : Fin k, Real.sqrt (2 * (lamN m i : ℝ))) *
        (((m + k : ℕ) : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2)) atTop (𝓝 1) := by
      have hlam_top : ∀ i : Fin k, Tendsto (fun m : ℕ => lamN m i) atTop atTop := by
        intro i
        rw [Filter.tendsto_atTop_atTop]
        intro B
        have hdiv : Tendsto (fun m : ℕ => (rawInt (m + k) i : ℝ) / (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 1) := by
          have hsq : Tendsto (fun m : ℕ => 1 / Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos))
          have hadd := tendsto_const_nhds (x := (1 : ℝ)).add ((hraw_div i).mul hsq)
          rw [mul_zero, add_zero] at hadd
          refine hadd.congr' (Filter.Eventually.of_forall fun m => ?_)
          have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
          have hsq_eq : Real.sqrt (((m + k : ℕ) : ℝ) / k) ^ 2 = ((m + k : ℕ) : ℝ) / k := Real.sq_sqrt (le_of_lt hnk_pos)
          have hsq_ne : Real.sqrt (((m + k : ℕ) : ℝ) / k) ≠ 0 := Real.sqrt_ne_zero'.mpr hnk_pos
          field_simp; rw [hsq_eq]; field_simp; ring
        have hgt : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) < (rawInt (m + k) i : ℝ) / (((m + k : ℕ) : ℝ) / k) :=
          hdiv.eventually (Ioi_mem_nhds (by norm_num))
        have hbig : ∀ᶠ m : ℕ in atTop, (2 * (B : ℝ)) ≤ ((m + k : ℕ) : ℝ) / k :=
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos).eventually
            (Filter.eventually_ge_atTop _)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_lam.and (hgt.and hbig))
        refine ⟨N, fun m hm => ?_⟩
        obtain ⟨⟨_, _, hcast⟩, hm1, hm2⟩ := hN m hm
        have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
        have hlt := (lt_div_iff₀ hnk_pos).mp hm1
        have hle : (B : ℝ) ≤ (lamN m i : ℝ) := by rw [(hcast i).1]; linarith
        exact_mod_cast hle
      have hlam_ratio : ∀ i : Fin k,
          Tendsto (fun m : ℕ => (lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 1) := by
        intro i
        have hsq : Tendsto (fun m : ℕ => 1 / Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos))
        have hadd := tendsto_const_nhds (x := (1 : ℝ)).add ((hraw_div i).mul hsq)
        rw [mul_zero, add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [hev_lam] with m ⟨_, _, hcast⟩
        rw [(hcast i).1]
        have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
        have hsq_eq : Real.sqrt (((m + k : ℕ) : ℝ) / k) ^ 2 = ((m + k : ℕ) : ℝ) / k := Real.sq_sqrt (le_of_lt hnk_pos)
        have hsq_ne : Real.sqrt (((m + k : ℕ) : ℝ) / k) ≠ 0 := Real.sqrt_ne_zero'.mpr hnk_pos
        field_simp; rw [hsq_eq]; field_simp; ring
      have hst_lim : Tendsto (fun m : ℕ =>
          Stirling.stirlingSeq (m + k) / ∏ i : Fin k, Stirling.stirlingSeq (lamN m i)) atTop
          (𝓝 (Real.sqrt Real.pi / ∏ _i : Fin k, Real.sqrt Real.pi)) := by
        refine (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat k)).div
          (tendsto_finset_prod _ fun i _ => Stirling.tendsto_stirlingSeq_sqrt_pi.comp (hlam_top i)) ?_
        exact Finset.prod_ne_zero_iff.mpr fun _ _ => Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hsqrt_lim : Tendsto (fun m : ℕ =>
          (Real.sqrt (2 * ((m + k : ℕ) : ℝ)) / ∏ i : Fin k, Real.sqrt (2 * (lamN m i : ℝ))) *
          (((m + k : ℕ) : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2)) atTop
          (𝓝 (Real.sqrt (k : ℝ) / (Real.sqrt 2) ^ (k - 1))) := by
        have hprod1 : Tendsto (fun m : ℕ =>
            ∏ i : Fin k, Real.sqrt (((m + k : ℕ) : ℝ) / k / (lamN m i : ℝ))) atTop
            (𝓝 (∏ _i : Fin k, (1 : ℝ))) := by
          refine tendsto_finset_prod _ fun i _ => ?_
          have hinv := (hlam_ratio i).inv₀ one_ne_zero
          rw [inv_one] at hinv
          have hsq := (Real.continuous_sqrt.tendsto 1).comp hinv
          rw [Real.sqrt_one] at hsq
          refine hsq.congr fun m => by simp only [Function.comp_apply, inv_div]
        rw [Finset.prod_const_one] at hprod1
        have hmul := hprod1.const_mul (Real.sqrt (k : ℝ) / (Real.sqrt 2) ^ (k - 1))
        rw [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards [hev_lam] with m ⟨_, _, hcast⟩
        have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
        have h1 : ∀ i : Fin k, Real.sqrt (2 * (lamN m i : ℝ)) = Real.sqrt 2 * Real.sqrt (lamN m i : ℝ) :=
          fun i => Real.sqrt_mul (by norm_num) _
        have h2 : ∀ i : Fin k, Real.sqrt (((m + k : ℕ) : ℝ) / k / (lamN m i : ℝ)) =
            Real.sqrt (((m + k : ℕ) : ℝ) / k) / Real.sqrt (lamN m i : ℝ) :=
          fun i => Real.sqrt_div (le_of_lt hnk_pos) _
        simp_rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        have hnum : Real.sqrt (2 * ((m + k : ℕ) : ℝ)) =
            Real.sqrt 2 * Real.sqrt (k : ℝ) * Real.sqrt (((m + k : ℕ) : ℝ) / k) := by
          rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp
        have hpow_nk : (((m + k : ℕ) : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) =
            (Real.sqrt (((m + k : ℕ) : ℝ) / k)) ^ (k - 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnk_pos)]; congr 1; ring
        have hpow_k : (Real.sqrt (((m + k : ℕ) : ℝ) / k)) ^ k =
            Real.sqrt (((m + k : ℕ) : ℝ) / k) * (Real.sqrt (((m + k : ℕ) : ℝ) / k)) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hpow_2 : (Real.sqrt 2) ^ k = Real.sqrt 2 * (Real.sqrt 2) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hnum, hpow_nk, hpow_k, hpow_2]
        have hne_lam : (∏ i : Fin k, Real.sqrt (lamN m i : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Real.sqrt_ne_zero'.mpr (by have := (hcast i).2; positivity)
        have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        have hne2p : (Real.sqrt 2) ^ (k - 1) ≠ 0 := by positivity
        field_simp
      have htot := ((hst_lim.const_mul ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ))).mul hsqrt_lim)
      have hval1 : ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) / Real.sqrt (k : ℝ)) *
          (Real.sqrt Real.pi / ∏ _i : Fin k, Real.sqrt Real.pi) *
          (Real.sqrt (k : ℝ) / (Real.sqrt 2) ^ (k - 1)) = 1 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h2pi : (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) =
            (Real.sqrt 2) ^ (k - 1) * (Real.sqrt Real.pi) ^ (k - 1) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt Real.pi_pos), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (le_of_lt Real.pi_pos)]
          congr 2 <;> ring
        have hpi_k : (Real.sqrt Real.pi) ^ k = Real.sqrt Real.pi * (Real.sqrt Real.pi) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [h2pi, hpi_k]
        have hne1 : Real.sqrt (k : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hk_pos
        have hne2 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        have hne3 : (Real.sqrt Real.pi) ^ (k - 1) ≠ 0 := by positivity
        have hne4 : (Real.sqrt 2) ^ (k - 1) ≠ 0 := by positivity
        field_simp
      rw [hval1] at htot
      refine htot.congr fun m => by ring
    -- Factor 2: Factorial shift ratio ((n/k)^{k(k-1)/2}) / ∏_{i, r} (lam_i + r) → 1!
    have hlim_shift : Tendsto (fun m : ℕ =>
        (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) /
        ∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lamN m i + r : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hterm : ∀ (i : Fin k) (r : ℕ),
          Tendsto (fun m : ℕ => ((lamN m i + r : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 1) := by
        intro i r
        have hsq : Tendsto (fun m : ℕ => 1 / Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos))
        have hr0 : Tendsto (fun m : ℕ => (r : ℝ) / (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos)
        have hadd := (tendsto_const_nhds (x := (1 : ℝ)).add ((hraw_div i).mul hsq)).add hr0
        rw [mul_zero, add_zero, add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [hev_lam] with m ⟨_, _, hcast⟩
        rw [Nat.cast_add (lamN m i) r, (hcast i).1]
        have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
        have hsq_eq : Real.sqrt (((m + k : ℕ) : ℝ) / k) ^ 2 = ((m + k : ℕ) : ℝ) / k := Real.sq_sqrt (le_of_lt hnk_pos)
        have hsq_ne : Real.sqrt (((m + k : ℕ) : ℝ) / k) ≠ 0 := Real.sqrt_ne_zero'.mpr hnk_pos
        field_simp; rw [hsq_eq]; field_simp; ring
      have hprod := tendsto_finset_prod Finset.univ fun i _ =>
        tendsto_finset_prod (Finset.Icc 1 (k - 1 - i.val)) fun r _ => hterm i r
      simp only [Finset.prod_const_one] at hprod
      have hinv := hprod.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards with m
      have hsum_deg : ∑ i : Fin k, (k - 1 - i.val) = k * (k - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun t => k - 1 - t)]
        have h2 : ∑ j ∈ Finset.range k, (k - 1 - j) = ∑ j ∈ Finset.range k, j :=
          Finset.sum_range_reflect (fun t => t) k
        rw [h2, Finset.sum_range_id]
      have hpow_nat : (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) =
          (((m + k : ℕ) : ℝ) / k) ^ (k * (k - 1) / 2) := by
        rw [← Real.rpow_natCast]; congr 1
        have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
          Nat.cast_one, Nat.cast_ofNat]
      simp only [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_deg, ← div_pow, ← hpow_nat, inv_div]
    -- Factor 3: Vandermonde ratio → descVandermonde (extendZero hk u)!
    have hlim_vd : Tendsto (fun m : ℕ =>
        descVandermonde (fun i : Fin k => ((lamN m i + (k - 1 - i.val) : ℕ) : ℝ)) /
        (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) atTop
        (𝓝 (descVandermonde (extendZero hk u))) := by
      have hpair : ∀ (i j : Fin k), i < j →
          Tendsto (fun m : ℕ =>
            (((lamN m i + (k - 1 - i.val) : ℕ) : ℝ) - ((lamN m j + (k - 1 - j.val) : ℕ) : ℝ)) /
            Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop
            (𝓝 (extendZero hk u i - extendZero hk u j)) := by
        intro i j hij
        have hji : Tendsto (fun m : ℕ => ((j.val - i.val : ℕ) : ℝ) / Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos))
        have hsum := ((hraw_div i).sub (hraw_div j)).add hji
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [hev_lam] with m ⟨_, _, hcast⟩
        push_cast; rw [(hcast i).1, (hcast j).1]
        have hsub : ((k - 1 - i.val : ℕ) : ℝ) - ((k - 1 - j.val : ℕ) : ℝ) = ((j.val - i.val : ℕ) : ℝ) := by
          rw [← Nat.cast_sub (by have := j.isLt; omega)]; congr 1; have := j.isLt; omega
        rw [← sub_div, ← add_div]; congr 1; linarith
      have hprod := tendsto_finset_prod Finset.univ fun i _ =>
        tendsto_finset_prod (Finset.univ.filter (fun j : Fin k => i < j)) fun j hj =>
          hpair i j (Finset.mem_filter.mp hj).2
      refine hprod.congr' ?_
      filter_upwards with m
      have hcard_pairs : ∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k * (k - 1) / 2 := by
        have h1 : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k - 1 - i.val := by
          intro i
          have heq : Finset.univ.filter (fun j : Fin k => i < j) =
              (Finset.Ioo i.val k).attach.image (fun t => ⟨t.1, (Finset.mem_Ioo.mp t.2).2⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Finset.mem_Ioo, Subtype.exists]
            exact ⟨fun hij => ⟨j.val, ⟨hij, j.isLt⟩, rfl⟩,
              fun ⟨t, ⟨hit, _⟩, hjt⟩ => by have := congrArg Fin.val hjt; simp at this; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Nat.card_Ioo]; omega
        simp_rw [h1]
        rw [Fin.sum_univ_eq_sum_range (fun t => k - 1 - t)]
        have h2 : ∑ j ∈ Finset.range k, (k - 1 - j) = ∑ j ∈ Finset.range k, j :=
          Finset.sum_range_reflect (fun t => t) k
        rw [h2, Finset.sum_range_id]
      have hpow_eq : (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) =
          (Real.sqrt (((m + k : ℕ) : ℝ) / k)) ^ (k * (k - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
          Nat.cast_one, Nat.cast_ofNat]; ring
      dsimp [descVandermonde]
      simp only [Finset.prod_div_distrib, Finset.prod_const]
      rw [Finset.prod_pow_eq_pow_sum, hcard_pairs, ← hpow_eq]
    -- Factor 4: Exponential KL ratio → exp(-(1/2) * ∑ (extendZero hk u i)^2)!
    have hlim_exp : Tendsto (fun m : ℕ =>
        ((((m + k : ℕ) : ℝ) / Real.exp 1) ^ (m + k)) /
        ((k : ℝ) ^ (m + k) * ∏ i : Fin k, ((lamN m i : ℝ) / Real.exp 1) ^ lamN m i)) atTop
        (𝓝 (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2))) := by
      have hkl_lim : ∀ i : Fin k,
          Tendsto (fun m : ℕ =>
            (((m + k : ℕ) : ℝ) / k) *
              (((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k)) *
                Real.log ((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k)) -
                ((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k) - 1))) atTop
            (𝓝 ((extendZero hk u i) ^ 2 / 2)) := by
        intro i
        let tN : ℕ → ℝ := fun m => (lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k) - 1
        have htN_lim : Tendsto tN atTop (𝓝 0) := by
          have hsq : Tendsto (fun m : ℕ => 1 / Real.sqrt (((m + k : ℕ) : ℝ) / k)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_div_const hk_pos))
          have hmul := (hraw_div i).mul hsq
          rw [mul_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [hev_lam] with m ⟨_, _, hcast⟩
          dsimp [tN]; rw [(hcast i).1]
          have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
          have hsq_eq : Real.sqrt (((m + k : ℕ) : ℝ) / k) ^ 2 = ((m + k : ℕ) : ℝ) / k := Real.sq_sqrt (le_of_lt hnk_pos)
          have hsq_ne : Real.sqrt (((m + k : ℕ) : ℝ) / k) ≠ 0 := Real.sqrt_ne_zero'.mpr hnk_pos
          field_simp; rw [hsq_eq]; field_simp
        have hsq_tN : Tendsto (fun m : ℕ => Real.sqrt (((m + k : ℕ) : ℝ) / k) * tN m) atTop
            (𝓝 (extendZero hk u i)) := by
          refine (hraw_div i).congr' ?_
          filter_upwards [hev_lam] with m ⟨_, _, hcast⟩
          dsimp [tN]; rw [(hcast i).1]
          have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
          have hsq_eq : Real.sqrt (((m + k : ℕ) : ℝ) / k) ^ 2 = ((m + k : ℕ) : ℝ) / k := Real.sq_sqrt (le_of_lt hnk_pos)
          have hsq_ne : Real.sqrt (((m + k : ℕ) : ℝ) / k) ≠ 0 := Real.sqrt_ne_zero'.mpr hnk_pos
          field_simp; rw [hsq_eq]; field_simp
        have hmain : Tendsto (fun m : ℕ => (Real.sqrt (((m + k : ℕ) : ℝ) / k) * tN m) ^ 2 / 2) atTop
            (𝓝 ((extendZero hk u i) ^ 2 / 2)) := (hsq_tN.pow 2).div_const 2
        have herr : Tendsto (fun m : ℕ =>
            (((m + k : ℕ) : ℝ) / k) * ((1 + tN m) * Real.log (1 + tN m) - tN m) -
            (Real.sqrt (((m + k : ℕ) : ℝ) / k) * tN m) ^ 2 / 2) atTop (𝓝 0) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hbound_lim : Tendsto (fun m : ℕ =>
              (Real.sqrt (((m + k : ℕ) : ℝ) / k) * tN m) ^ 2 * |tN m|) atTop (𝓝 ((extendZero hk u i) ^ 2 * 0)) :=
            (hsq_tN.pow 2).mul (htN_lim.abs.trans (by simp))
          rw [mul_zero] at hbound_lim
          refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_lim
          filter_upwards [htN_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
          rw [sub_zero, Real.norm_eq_abs]
          have ht_le : |tN m| ≤ 1 / 2 := by
            rw [Real.dist_eq, sub_zero] at hm; exact le_of_lt hm
          have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
          have hfac : (((m + k : ℕ) : ℝ) / k) * ((1 + tN m) * Real.log (1 + tN m) - tN m) -
              (Real.sqrt (((m + k : ℕ) : ℝ) / k) * tN m) ^ 2 / 2 =
              (((m + k : ℕ) : ℝ) / k) * ((1 + tN m) * Real.log (1 + tN m) - tN m - (tN m) ^ 2 / 2) := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hnk_pos)]; ring
          rw [hfac, abs_mul, abs_of_pos hnk_pos]
          calc (((m + k : ℕ) : ℝ) / k) * |(1 + tN m) * Real.log (1 + tN m) - tN m - (tN m) ^ 2 / 2|
              ≤ (((m + k : ℕ) : ℝ) / k) * |tN m| ^ 3 :=
                mul_le_mul_of_nonneg_left (kl_quad_bound ht_le) (le_of_lt hnk_pos)
            _ = (Real.sqrt (((m + k : ℕ) : ℝ) / k) * tN m) ^ 2 * |tN m| := by
                rw [mul_pow, Real.sq_sqrt (le_of_lt hnk_pos), pow_succ, sq_abs]; ring
        have htot := hmain.add herr
        rw [add_zero] at htot
        refine htot.congr fun m => ?_
        have h1t : 1 + tN m = (lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k) := by dsimp [tN]; ring
        rw [h1t]; ring
      have hsum_lim := tendsto_finset_sum Finset.univ fun i _ => hkl_lim i
      have hexp_lim := (Real.continuous_exp.tendsto _).comp hsum_lim.neg
      have htarget : -∑ i : Fin k, (extendZero hk u i) ^ 2 / 2 =
          -(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2 := by
        rw [← Finset.sum_div]; ring
      rw [htarget] at hexp_lim
      refine hexp_lim.congr' ?_
      filter_upwards [hev_lam] with m ⟨hmem_vs, _, hcast⟩
      have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
      have hsum_lam : ∑ i : Fin k, lamN m i = m + k := (Finset.mem_filter.mp hmem_vs).2.1
      have hsum_lam_r : ∑ i : Fin k, (lamN m i : ℝ) = ((m + k : ℕ) : ℝ) := by exact_mod_cast hsum_lam
      have hsum_zero : ∑ i : Fin k, ((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k) - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_lam_r, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp; ring
      have hrhs : -∑ i : Fin k, (((m + k : ℕ) : ℝ) / k) *
            (((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k)) *
              Real.log ((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k)) -
              ((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k) - 1)) =
          -∑ i : Fin k, (lamN m i : ℝ) * Real.log ((lamN m i : ℝ) / (((m + k : ℕ) : ℝ) / k)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_zero, sub_zero, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by field_simp
      dsimp only [Function.comp_apply]
      rw [hrhs]
      have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      have hsplit : (((m + k : ℕ) : ℝ) / Real.exp 1) ^ (m + k) / (k : ℝ) ^ (m + k) =
          ∏ i : Fin k, ((((m + k : ℕ) : ℝ) / k) / Real.exp 1) ^ lamN m i := by
        rw [Finset.prod_pow_eq_pow_sum, hsum_lam, ← div_pow, div_div, mul_comm (Real.exp 1), ← div_div]
      rw [div_mul_eq_div_div, hsplit, ← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hli_pos : (0 : ℝ) < lamN m i := by have := (hcast i).2; positivity
      rw [← div_pow, div_div_div_cancel_right₀ he_ne, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (div_pos hnk_pos hli_pos),
        Real.log_div hnk_pos.ne' hli_pos.ne', Real.log_div hli_pos.ne' hnk_pos.ne']
      congr 1; ring
    -- Multiply all 4 limits together!
    have hprod_lim := ((hlim_stirling.mul hlim_shift).mul hlim_vd).mul hlim_exp
    rw [one_mul, one_mul] at hprod_lim
    refine hprod_lim.congr' ?_
    filter_upwards [hev_lam] with m ⟨hmem_vs, hu_cube, hcast⟩
    have hg_eq : gFun (m + k) k hk u = (ballotCount (m + k) k (lamN m) : ℝ) /
        (normConst (m + k) k * ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2)) := by
      dsimp [gFun]
      rw [Finset.sum_eq_single (lamN m)]
      · exact Set.indicator_of_mem hu_cube _
      · intro lam' hlam' hne
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (cubeOf_disjoint hk (by omega) hmem_vs hlam' hne.symm) hu_cube) _
      · intro h; exact absurd hmem_vs h
    rw [hg_eq, ballotCount_formula (m + k) k (lamN m) hmem_vs]
    have hfac_split : ∀ i : Fin k,
        (((lamN m i + (k - 1 - i.val)).factorial : ℕ) : ℝ) =
        ((lamN m i).factorial : ℝ) * ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lamN m i + r : ℕ) : ℝ) := by
      intro i; generalize (k - 1 - i.val) = d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← Nat.add_assoc,
          Nat.factorial_succ, Nat.cast_mul, mul_comm]
    have hprod_fac : (∏ i : Fin k, (((lamN m i + (k - 1 - i.val)).factorial : ℕ) : ℝ)) =
        (∏ i : Fin k, ((lamN m i).factorial : ℝ)) *
        (∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lamN m i + r : ℕ) : ℝ)) := by
      simp_rw [hfac_split, Finset.prod_mul_distrib]
    have hst_n : ((m + k).factorial : ℝ) = Stirling.stirlingSeq (m + k) *
        (Real.sqrt (2 * ((m + k : ℕ) : ℝ)) * (((m + k : ℕ) : ℝ) / Real.exp 1) ^ (m + k)) := by
      rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
    have hst_lam : ∀ i : Fin k, ((lamN m i).factorial : ℝ) = Stirling.stirlingSeq (lamN m i) *
        (Real.sqrt (2 * (lamN m i : ℝ)) * ((lamN m i : ℝ) / Real.exp 1) ^ lamN m i) := fun i => by
      have hpos := (hcast i).2
      rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
    rw [hprod_fac, hst_n]
    simp_rw [hst_lam, Finset.prod_mul_distrib]
    dsimp [normConst]
    have hnk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) / k := by positivity
    have hinv1 : ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2) =
        ((((m + k : ℕ) : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2))⁻¹ := by
      rw [← Real.inv_rpow (le_of_lt hnk_pos), inv_div]
    have hinv2 : ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) =
        ((((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4))⁻¹ := by
      rw [← Real.inv_rpow (le_of_lt hnk_pos), inv_div]
    have hpow2 : (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 2) =
        (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) *
        (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) := by
      rw [← Real.rpow_add hnk_pos]; congr 1; ring
    rw [hinv1, hinv2, hpow2]
    have hne1 : Real.sqrt (k : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hk_pos
    have hne2 : (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
    have hne3 : (k : ℝ) ^ (m + k) ≠ 0 := by positivity
    have hne4 : (((m + k : ℕ) : ℝ) / k) ^ (((k - 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
    have hne5 : (((m + k : ℕ) : ℝ) / k) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) ≠ 0 := by positivity
    have hne6 : (∏ i : Fin k, Stirling.stirlingSeq (lamN m i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by
        have hpos := (hcast i).2
        have := Stirling.sqrt_pi_le_stirlingSeq (by omega : lamN m i ≠ 0)
        linarith [Real.sqrt_pos.mpr Real.pi_pos]
    have hne7 : (∏ i : Fin k, Real.sqrt (2 * (lamN m i : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by have := (hcast i).2; positivity
    have hne8 : (∏ i : Fin k, ((lamN m i : ℝ) / Real.exp 1) ^ lamN m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by have := (hcast i).2; positivity
    have hne9 : (∏ i : Fin k, ∏ r ∈ Finset.Icc 1 (k - 1 - i.val), ((lamN m i + r : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun r hr => by
        have := (Finset.mem_Icc.mp hr).1; positivity
    field_simp
  · -- Case 2: u is NOT strictly antitone (and off the diagonal), so ∃ i < j with u_i < u_j → gFun = 0 eventually!
    rw [Set.indicator_of_notMem hsa]
    have hex_inv : ∃ i j : Fin k, i < j ∧ extendZero hk u i < extendZero hk u j := by
      by_contra hno
      push Not at hno
      apply hsa
      intro i j hij
      exact lt_of_le_of_ne (hno i j hij) (hu_inj j i (ne_of_gt hij))
    obtain ⟨i, j, hij, hlt⟩ := hex_inv
    have hev0 : ∀ᶠ m : ℕ in atTop, gFun (m + k) k hk u = 0 := by
      have hdiff := (hraw_div j).sub (hraw_div i)
      filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with m hm
      have hsq_pos : 0 < Real.sqrt (((m + k : ℕ) : ℝ) / k) := Real.sqrt_pos.mpr (by positivity)
      rw [← sub_div, div_pos_iff_of_pos_right hsq_pos] at hm
      have hraw_lt : rawInt (m + k) i < rawInt (m + k) j := by exact_mod_cast (by linarith : (rawInt (m + k) i : ℝ) < rawInt (m + k) j)
      dsimp [gFun]
      refine Finset.sum_eq_zero fun lam hlam => ?_
      refine Set.indicator_of_notMem (fun hu_cube => ?_) _
      -- If u ∈ cubeOf (m + k) k hk lam, then lam = rawInt (m + k), contradicting Antitone lam!
      have hinit : ∀ t : Fin (k - 1), (lam ⟨t.val, by omega⟩ : ℤ) = rawInt (m + k) ⟨t.val, by omega⟩ := by
        intro t
        have hut := hu_cube t (Set.mem_univ t)
        have hlo : (lam ⟨t.val, by omega⟩ : ℝ) ≤ ((m + k : ℕ) : ℝ) / k + Real.sqrt (((m + k : ℕ) : ℝ) / k) * u t := by
          have := (div_le_iff₀ hsq_pos).mp hut.1; linarith
        have hhi : ((m + k : ℕ) : ℝ) / k + Real.sqrt (((m + k : ℕ) : ℝ) / k) * u t < (lam ⟨t.val, by omega⟩ : ℝ) + 1 := by
          have := (lt_div_iff₀ hsq_pos).mp hut.2; linarith
        simp only [rawInt, dif_pos t.isLt]
        exact (Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩).symm
      have hall : ∀ t : Fin k, (lam t : ℤ) = rawInt (m + k) t := by
        intro t
        by_cases ht : t.val < k - 1
        · exact hinit ⟨t.val, ht⟩
        · have hteq : t = ⟨k - 1, by omega⟩ := Fin.ext (by simp; have := t.isLt; omega)
          rw [hteq]
          have hk_eq : (k - 1) + 1 = k := by omega
          let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
          have hs_lam : ∑ r : Fin k, (lam r : ℤ) =
              (∑ r : Fin (k - 1), (lam ⟨r.val, by omega⟩ : ℤ)) + (lam ⟨k - 1, by omega⟩ : ℤ) := by
            rw [← Fintype.sum_equiv e (fun r => (lam (e r) : ℤ)) (fun r => (lam r : ℤ)) (fun _ => rfl),
              Fin.sum_univ_castSucc]; rfl
          have hs_n : ∑ r : Fin k, (lam r : ℤ) = ((m + k : ℕ) : ℤ) := by
            rw [← Nat.cast_sum, (Finset.mem_filter.mp hlam).2.1]
          have hinit_sum : ∑ r : Fin (k - 1), (lam ⟨r.val, by omega⟩ : ℤ) =
              ∑ r : Fin (k - 1), ⌊((m + k : ℕ) : ℝ) / k + Real.sqrt (((m + k : ℕ) : ℝ) / k) * u r⌋ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hinit r]; simp [rawInt, r.isLt]
          simp only [rawInt, lt_self_iff_false, ↓reduceDIte]
          omega
      have hanti : lam j ≤ lam i := (Finset.mem_filter.mp hlam).2.2 (le_of_lt hij)
      have hanti_z : (lam j : ℤ) ≤ (lam i : ℤ) := by exact_mod_cast hanti
      rw [hall i, hall j] at hanti_z
      omega
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)

-- 3.7: Final theorem for k ≥ 2 and combined main theorem!
private lemma tendsto_ratio_hyperplaneIntegral {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (A n k : ℝ) / normConst n k) atTop (𝓝 (hyperplaneIntegral hk)) := by
  obtain ⟨C, _, hC⟩ := gFun_uniform_bound hk
  have hmeas_g : ∀ m : ℕ, AEStronglyMeasurable (gFun (m + k) k hk) volume := by
    intro m
    change AEStronglyMeasurable (fun u : Fin (k - 1) → ℝ =>
      ∑ lam ∈ validShapes (m + k) k, Set.indicator (cubeOf (m + k) k hk lam)
        (fun _ => (ballotCount (m + k) k lam : ℝ) /
          (normConst (m + k) k * ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / 2))) u) volume
    exact Finset.aestronglyMeasurable_fun_sum _ fun lam _ =>
      aestronglyMeasurable_const.indicator (cubeOf_measurableSet (m + k) k hk lam)
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun m : ℕ => gFun (m + k) k hk)
    (f := Set.indicator {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)}
      (fun u => descVandermonde (extendZero hk u) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (extendZero hk u i) ^ 2)))
    (fun u => C * (1 + ∑ i : Fin (k - 1), |u i|) ^ (k * (k - 1) / 2) *
      ∏ i : Fin (k - 1), Real.exp (-(1 / (8 * (k : ℝ))) * (u i) ^ 2))
    hmeas_g (integrable_dominating hk C)
    (fun m => Filter.Eventually.of_forall (hC (m + k) (by omega)))
    (gFun_ae_tendsto hk)
  have hmeas_H : MeasurableSet {u : Fin (k - 1) → ℝ | StrictAnti (extendZero hk u)} := by
    have hcont : Continuous (extendZero hk) := by
      apply continuous_pi; intro i; dsimp [extendZero]
      split_ifs with h
      · exact continuous_apply _
      · exact continuous_neg.comp (continuous_finset_sum _ fun j _ => continuous_apply j)
    have hSA : MeasurableSet {v : Fin k → ℝ | StrictAnti v} := by
      have heq : {v : Fin k → ℝ | StrictAnti v} =
          ⋂ i : Fin k, ⋂ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            {v : Fin k → ℝ | v j < v i} := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_apply j) (continuous_apply i)).measurableSet
    exact hSA.preimage hcont.measurable
  rw [MeasureTheory.integral_indicator hmeas_H] at hdct
  have hdct' : Tendsto (fun m : ℕ => ∫ u, gFun (m + k) k hk u) atTop (𝓝 (hyperplaneIntegral hk)) := hdct
  rw [← Filter.tendsto_add_atTop_iff_nat k]
  refine hdct'.congr fun m => integral_gFun_eq hk (by omega)

private lemma hyperplaneIntegral_val {k : ℕ} (hk : 2 ≤ k) :
    hyperplaneIntegral hk =
      (2 : ℝ) ^ ((k : ℝ) / 2) * (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) /
      Real.sqrt (2 * Real.pi * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1 := hyperplaneIntegral_eq hk
  rw [mehtaIntegral_eq k] at h1
  have hsq_ne : Real.sqrt (2 * Real.pi * (k : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  exact (eq_div_iff hsq_ne).mpr (by linarith)

private lemma hyperplaneIntegral_pos {k : ℕ} (hk : 2 ≤ k) : 0 < hyperplaneIntegral hk := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [hyperplaneIntegral_val hk]
  refine div_pos (mul_pos (by positivity) (Finset.prod_pos fun j hj => ?_)) (Real.sqrt_pos.mpr (by positivity))
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact Real.Gamma_pos_of_pos (by positivity)

private lemma normConst_mul_hyperplaneIntegral {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    normConst n k * hyperplaneIntegral hk =
      (k : ℝ) ^ n / Real.pi ^ ((k : ℝ) / 2) *
        (((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) *
        ∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [hyperplaneIntegral_val hk]
  dsimp [normConst]
  have h2pi_k : (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) * Real.sqrt (2 * Real.pi * (k : ℝ)) =
      (2 : ℝ) ^ ((k : ℝ) / 2) * Real.pi ^ ((k : ℝ) / 2) * Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_eq_rpow (2 * Real.pi), ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hexp : (((k - 1 : ℕ) : ℝ) / 2) + 1 / 2 = (k : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    rw [hexp, Real.mul_rpow (by norm_num) (le_of_lt Real.pi_pos)]
  have hne1 : Real.sqrt (k : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hk_pos
  have hne2 : (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
  have hne3 : Real.sqrt (2 * Real.pi * (k : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hne4 : Real.pi ^ ((k : ℝ) / 2) ≠ 0 := by positivity
  have hne5 : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := by positivity
  calc (k : ℝ) ^ n * (Real.sqrt (k : ℝ) / (2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
        ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) *
        ((2 : ℝ) ^ ((k : ℝ) / 2) * (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) /
          Real.sqrt (2 * Real.pi * (k : ℝ)))
      = (k : ℝ) ^ n * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) *
        (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) *
        (Real.sqrt (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) /
          ((2 * Real.pi) ^ (((k - 1 : ℕ) : ℝ) / 2) * Real.sqrt (2 * Real.pi * (k : ℝ)))) := by ring
    _ = (k : ℝ) ^ n * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) *
        (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) *
        (1 / Real.pi ^ ((k : ℝ) / 2)) := by
        rw [h2pi_k]; congr 1; field_simp
    _ = _ := by ring

private lemma main_k_ge_two {k : ℕ} (hk : 2 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (A n k : ℝ))
      (fun n : ℕ => (k : ℝ) ^ n / Real.pi ^ ((k : ℝ) / 2) *
        (((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) *
        ∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hI_pos : 0 < hyperplaneIntegral hk := hyperplaneIntegral_pos hk
  have hlim_ratio : Tendsto (fun n : ℕ => (A n k : ℝ) / normConst n k) atTop (𝓝 (hyperplaneIntegral hk)) :=
    tendsto_ratio_hyperplaneIntegral hk
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := hlim_ratio.div_const (hyperplaneIntegral hk)
    rw [div_self hI_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    simp only [Pi.div_apply]
    rw [← normConst_mul_hyperplaneIntegral hk n, div_mul_eq_div_div]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [← normConst_mul_hyperplaneIntegral hk n]
    have hnc_pos : 0 < normConst n k := by dsimp [normConst]; positivity
    exact (mul_pos hnc_pos hI_pos).ne'

private lemma main_all (k : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (A n k : ℝ))
      (fun n : ℕ => (k : ℝ) ^ n / Real.pi ^ ((k : ℝ) / 2) *
        (((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) *
        ∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) := by
  match k with
  | 0 => simpa using main_k_zero
  | 1 => simpa using main_k_one
  | k + 2 => exact main_k_ge_two (by omega)

end SaddlePointDCT

end OeisA182172Proof

/-! ## Bridge: the A229053 counting function equals the A182172 one

`a k n` (A229053) asks that every prefix contains each letter `i + 1` at most as often as `i`
(adjacent letters); `A n k` (A182172) asks it for every pair `i ≤ j`. These conditions agree, so the
two counts agree and the A182172 asymptotic (proved above for every `k`) gives A229053 (k = 11). -/

namespace A229053Bridge

open Finset

/-- The count of letter `i` among the first `m` positions, with letters compared through `val`. -/
theorem count_val {n k : ℕ} (w : Fin n → Fin k) (m : ℕ) (i : Fin k) :
    (univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card =
      (univ.filter (fun t : Fin n => t.val < m ∧ (w t).val = i.val)).card := by
  congr 1
  ext t
  simp [Fin.ext_iff]

/-- Adjacent comparisons propagate to all pairs. -/
theorem chain {k : ℕ} (c : ℕ → ℕ) (h : ∀ i : ℕ, i + 1 < k → c (i + 1) ≤ c i) :
    ∀ d i : ℕ, i + d < k → c (i + d) ≤ c i := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hid
    have h1 := ih i (by omega)
    have h2 := h (i + d) (by omega)
    rw [← add_assoc]
    exact le_trans h2 h1

theorem cond_iff {n k : ℕ} (w : Fin n → Fin k) :
    (∀ m : ℕ, m ≤ n → ∀ i : ℕ, i + 1 < k →
      (univ.filter (fun j : Fin n => j.val < m ∧ (w j).val = i + 1)).card ≤
        (univ.filter (fun j : Fin n => j.val < m ∧ (w j).val = i)).card) ↔
    (∀ m ≤ n, ∀ i j : Fin k, i ≤ j →
      (univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
        (univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card) := by
  constructor
  · intro h m hm i j hij
    rw [count_val w m i, count_val w m j]
    have hc := chain (k := k)
      (fun l => (univ.filter (fun t : Fin n => t.val < m ∧ (w t).val = l)).card)
      (fun l hl => h m hm l hl) (j.val - i.val) i.val (by have := j.isLt; have := i.isLt; omega)
    have hji : i.val + (j.val - i.val) = j.val := by
      have : i.val ≤ j.val := hij
      omega
    simpa [hji] using hc
  · intro h m hm i hi
    have hle : (⟨i, by omega⟩ : Fin k) ≤ ⟨i + 1, hi⟩ := by
      simp [Fin.le_def]
    have := h m hm ⟨i, by omega⟩ ⟨i + 1, hi⟩ hle
    rw [count_val w m, count_val w m] at this
    simpa using this

/-- The two counting functions agree. -/
theorem a_eq_A (k n : ℕ) : OMA.S_oeis_a229053.a k n = A229053Src.A n k := by
  unfold OMA.S_oeis_a229053.a A229053Src.A
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro w
  exact cond_iff w

end A229053Bridge

theorem OMA.solution : type_of% @OMA.S_oeis_a229053.main := by
  have h := OeisA182172Proof.main_all 11
  simpa only [A229053Bridge.a_eq_A, Nat.cast_ofNat] using h
