import OMAReductions.R_mo_108852_R1

-- Step mo-108852.R1.H3 of reduction mo-108852.R1.
-- The body below is the ACCEPTED root proof proofs/mo-108852.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_108852, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_108852).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).
/-
Crux. For every R : Type with a commutative ring structure, every n k : ℕ,
and every A P T : Matrix (Fin n) (Fin n) R, if A * P = P * T, then
additiveCompound k A * compound k P = compound k P * additiveCompound k T.
Here compound k P S U is the determinant of the minor of P with rows S
and columns U in increasing order, for all S U : Subsets n k.

The numerical check also tested the Newton-basis recurrence and the
intertwining identity over finite rings, with 360 randomized trials.
-/

open scoped BigOperators
open Matrix Polynomial
open OMA.S_mo_108852

namespace OMA.Mo108852

variable {R : Type} [CommRing R]

noncomputable section

private def idx {n k : ℕ} (S : Subsets n k) : Fin k ↪o Fin n :=
  S.val.orderEmbOfFin S.property

private def compound {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Subsets n k) (Subsets n k) R :=
  fun S T => (A.submatrix (idx S) (idx T)).det

-- In the exterior-power basis, each matrix entry is a minor determinant.
private theorem compound_mul {n k : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    compound k (A * B) = compound k A * compound k B := by
  classical
  let b := Pi.basisFun R (Fin n)
  let b' : Module.Basis (Subsets n k) R _ := b.exteriorPower k
  have hm (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (Matrix.toLin' M)) = compound k M := by
    ext S T
    rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
      ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [b, compound, idx, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hm' (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' M)) = compound k M :=
    hm M
  have hc : LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' (A * B))) =
      LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' A)) *
        LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' B)) := by
    rw [Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp b' b' b']
  exact (hm' (A * B)).symm.trans (hc.trans (congrArg₂ (· * ·) (hm' A) (hm' B)))

private def pencil {ι : Type} [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix ι ι (Polynomial R) :=
  fun i j => (if i = j then 1 else 0) + X * C (A i j)

private theorem compound_pencil {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (S T : Subsets n k) :
    ((compound k (pencil A)) S T).coeff 1 = additiveCompound k A S T := rfl

private theorem pencil_intertwine {ι : Type} [Fintype ι] [DecidableEq ι] (A P T : Matrix ι ι R)
    (h : A * P = P * T) :
    pencil A * P.map (C : R →+* Polynomial R) = P.map (C : R →+* Polynomial R) * pencil T := by
  classical
  have hp (M : Matrix ι ι R) :
      pencil M = 1 + (X : Polynomial R) • (M.map (C : R →+* Polynomial R)) := by
    ext i j
    simp [pencil, Matrix.one_apply, smul_eq_mul]
  rw [hp, hp, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hh := congrArg (fun Q : Matrix ι ι R => Q.map (C : R →+* Polynomial R)) h
  simp only [Matrix.map_mul] at hh
  rw [hh]

private theorem compound_map {n k : ℕ} (P : Matrix (Fin n) (Fin n) R) :
    compound k (P.map (C : R →+* Polynomial R)) = (compound k P).map C := by
  apply Matrix.ext
  intro S T
  exact ((C : R →+* Polynomial R).map_det (P.submatrix (idx S) (idx T))).symm

-- The constant factor in each product lets coefficient 1 pass through matrix multiplication.
private theorem additive_intertwine {n k : ℕ} (A P T : Matrix (Fin n) (Fin n) R)
    (h : A * P = P * T) :
    additiveCompound k A * compound k P = compound k P * additiveCompound k T := by
  have hm := congrArg (compound (R := Polynomial R) (n := n) k) (pencil_intertwine A P T h)
  rw [compound_mul, compound_mul, compound_map] at hm
  ext S U
  have hh := congrArg (fun M : Matrix (Subsets n k) (Subsets n k) (Polynomial R) =>
    (M S U).coeff 1) hm
  simpa only [Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_mul_C, coeff_C_mul,
    compound_pencil] using hh

private theorem sum_eq_pointwise {ι : Type} [Fintype ι] (f g : ι → ℕ)
    (h : ∀ i, f i ≤ g i) (hs : (∑ i, g i) ≤ ∑ i, f i) : f = g := by
  classical
  funext i
  by_contra! he
  exact (not_lt_of_ge hs) (Finset.sum_lt_sum (fun j _ => h j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) he⟩)

private theorem det_by_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (w : ι → ℕ)
    (h : ∀ i j, M i j ≠ 0 → w j ≤ w i → i = j) :
    M.det = ∏ i, M i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    suffices hp : (∏ i, M (σ i) i) = 0 by simp [hp]
    by_contra! hp
    have hn (i : ι) : M (σ i) i ≠ 0 := fun hz =>
      hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    have hle (i : ι) : w (σ i) ≤ w i := by
      by_contra! hlt
      have he := h (σ i) i (hn i) hlt.le
      exact hlt.ne (congrArg w he.symm)
    have he := sum_eq_pointwise (w ∘ σ) w hle (Equiv.sum_comp σ w).ge
    apply hσ
    ext i
    exact h (σ i) i (hn i) (congrFun he i).ge
  · simp

private def weight {n k : ℕ} (f : Fin n → ℕ) (S : Subsets n k) : ℕ :=
  ∑ i : Fin k, f (idx S i)

-- A nonzero permutation term pairs rows to columns of weakly greater weight.
private theorem compound_sparse {n k : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (f : Fin n → ℕ) (hf : Function.Injective f)
    (h : ∀ i j, M i j ≠ 0 → f i ≤ f j)
    (S T : Subsets n k) (hne : S ≠ T) (hw : weight f T ≤ weight f S) :
    compound k M S T = 0 := by
  classical
  rw [compound, Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  suffices hp : (∏ i : Fin k, M (idx S (σ i)) (idx T i)) = 0 by
    simpa only [Matrix.submatrix_apply, hp, smul_zero]
  by_contra! hp
  have hle (i : Fin k) : f (idx S (σ i)) ≤ f (idx T i) :=
    h _ _ (fun hz => hp (Finset.prod_eq_zero (Finset.mem_univ i) hz))
  have hw' : (∑ i : Fin k, f (idx T i)) ≤ ∑ i : Fin k, f (idx S (σ i)) := by
    rw [show (∑ i : Fin k, f (idx S (σ i))) = weight f S from Equiv.sum_comp σ (f ∘ idx S)]
    exact hw
  have eqs : (idx S : Fin k → Fin n) ∘ σ = idx T := by
    funext i
    apply hf
    exact congrFun (sum_eq_pointwise (fun i => f (idx S (σ i))) (fun i => f (idx T i)) hle hw') i
  apply hne
  apply Subtype.ext
  apply Finset.coe_injective
  simpa only [idx, Finset.range_orderEmbOfFin] using
    (σ.surjective.range_comp (idx S)).symm.trans (congrArg Set.range eqs)

private theorem compound_diag {n k : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (f : Fin n → ℕ) (hf : Function.Injective f)
    (h : ∀ i j, M i j ≠ 0 → f i ≤ f j) (S : Subsets n k) :
    compound k M S S = ∏ i : Fin k, M (idx S i) (idx S i) := by
  apply det_by_weight _ (f ∘ idx S)
  intro i j hn hle
  apply (idx S).injective
  exact hf (le_antisymm (h _ _ hn) hle)

private theorem compound_det_one {n k : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (f : Fin n → ℕ) (hf : Function.Injective f)
    (h : ∀ i j, M i j ≠ 0 → f i ≤ f j)
    (hd : ∀ i, M i i = 1) : (compound k M).det = 1 := by
  classical
  rw [det_by_weight _ (weight f)]
  · simp [compound_diag M f hf h, hd]
  · intro S T hn hw
    by_contra hne
    exact hn (compound_sparse M f hf h S T hne hw)

private theorem coeff_one_product {ι : Type} (s : Finset ι) (x : ι → R) :
    (∏ i ∈ s, (1 + X * C (x i))).coeff 1 = ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, add_mul, one_mul, coeff_add,
      mul_assoc, coeff_X_mul, coeff_C_mul, ih]
    have hzero : (∏ i ∈ s, (1 + X * C (x i))).coeff 0 = 1 := by
      rw [← Polynomial.constantCoeff_apply, map_prod]
      simp
    rw [hzero, mul_one, add_comm]

private theorem pencil_sparse {ι : Type} [DecidableEq ι] (M : Matrix ι ι R) (f : ι → ℕ)
    (h : ∀ i j, M i j ≠ 0 → f i ≤ f j) :
    ∀ i j, pencil M i j ≠ 0 → f i ≤ f j := by
  intro i j hn
  by_cases he : i = j
  · simp [he]
  · apply h i j
    intro hz
    exact hn (by simp [pencil, he, hz])

private theorem additive_det {n k : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (f : Fin n → ℕ) (hf : Function.Injective f) (h : ∀ i j, M i j ≠ 0 → f i ≤ f j) :
    (pencil (additiveCompound k M)).det =
      ∏ S : Subsets n k, (1 + X * C (∑ i ∈ S.val, M i i)) := by
  classical
  have hp := pencil_sparse M f h
  rw [det_by_weight _ (weight f)]
  · apply Finset.prod_congr rfl
    intro S _
    have hd : additiveCompound k M S S = ∑ i ∈ S.val, M i i := by
      rw [← compound_pencil, compound_diag _ f hf hp]
      simp only [pencil, if_pos rfl, if_true]
      rw [coeff_one_product]
      have hS : Finset.univ.image (idx S : Fin k → Fin n) = S.val :=
        Finset.image_orderEmbOfFin_univ S.val S.property
      rw [← hS, Finset.sum_image (fun _ _ _ _ he => (idx S).injective he)]
    simp [pencil, hd]
  · intro S T hn hw
    by_contra hne
    apply hn
    have hz := compound_sparse (pencil M) f hf hp S T hne hw
    rw [pencil, if_neg hne, ← compound_pencil, hz]
    simp

private def extendRoots {n : ℕ} (x : Fin n → R) (i : ℕ) : R :=
  if h : i < n then x ⟨i, h⟩ else 0

private def newton (a : ℕ → R) (j : ℕ) : Polynomial R :=
  ∏ i ∈ Finset.range j, (X - C (a i))

private theorem newton_succ (a : ℕ → R) (j : ℕ) :
    newton a (j + 1) = newton a j * (X - C (a j)) := by
  exact Finset.prod_range_succ _ _

private theorem newton_degree (a : ℕ → R) (j : ℕ) :
    (newton a j).natDegree ≤ j := by
  induction j with
  | zero => simp [newton]
  | succ j ih =>
    rw [newton_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (natDegree_X_sub_C_le _))

private theorem newton_diag (a : ℕ → R) (j : ℕ) :
    (newton a j).coeff j = 1 := by
  induction j with
  | zero => simp [newton]
  | succ j ih =>
    rw [newton_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, ih,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (newton_degree a j) (Nat.lt_succ_self _))]
    simp

private theorem reflect_newton (a : ℕ → R) (j : ℕ) :
    (newton a j).reflect j =
      (∏ i ∈ Finset.range j, (1 + X * C (a i))).comp (-X) := by
  induction j with
  | zero => simp [newton, reflect_one]
  | succ j ih =>
    rw [newton_succ, reflect_mul _ _ (newton_degree a j) (natDegree_X_sub_C_le _), ih,
      Finset.prod_range_succ, mul_comp_neg_X]
    congr 1
    rw [reflect_sub, reflect_one_X, reflect_C, pow_one, add_comp, one_comp, mul_comp, X_comp, C_comp]
    ring

private theorem newton_coeff {n : ℕ} (x : Fin n → R) (i : Fin n) :
    (newton (extendRoots x) n).coeff i.val =
      (-1 : R) ^ (n - i.val) * (chernPoly x).coeff (n - i.val) := by
  have hp : (∏ j ∈ Finset.range n, (1 + X * C (extendRoots x j))) = chernPoly x := by
    rw [chernPoly, ← Fin.prod_univ_eq_prod_range]
    simp [extendRoots]
  have h := congrArg (fun p : Polynomial R => p.coeff (n - i.val))
    (reflect_newton (extendRoots x) n)
  rw [hp] at h
  have hn : n - (n - i.val) = i.val := by omega
  have he : -(X : Polynomial R) = C (-1) * X := by simp
  simp only [coeff_reflect, revAt_le (Nat.sub_le _ _), hn, he, comp_C_mul_X_coeff] at h
  exact h.trans (mul_comm _ _)

private def newtonMatrix {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (newton (extendRoots x) j.val).coeff i.val

private def rootMatrix {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (if i = j then x j else 0) + (if i.val = j.val + 1 then 1 else 0)

private theorem newton_upper {n : ℕ} (x : Fin n → R) (i j : Fin n) (h : j < i) :
    newtonMatrix x i j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((newton_degree _ _).trans_lt h)

private theorem newton_one {n : ℕ} (x : Fin n → R) (i : Fin n) :
    newtonMatrix x i i = 1 :=
  newton_diag _ _

private theorem root_lower {n : ℕ} (x : Fin n → R) (i j : Fin n) (h : i < j) :
    rootMatrix x i j = 0 := by
  have hn : i.val ≠ j.val + 1 := by omega
  simp [rootMatrix, h.ne, hn]

private theorem root_diag {n : ℕ} (x : Fin n → R) (i : Fin n) :
    rootMatrix x i i = x i := by
  simp [rootMatrix]

private theorem sum_shift_left {n : ℕ} (p : Polynomial R) (i : Fin n) :
    (∑ a : Fin n, (if i.val = a.val + 1 then p.coeff a.val else 0)) =
      (X * p).coeff i.val := by
  by_cases hi : i.val = 0
  · simp [hi]
  · let a : Fin n := ⟨i.val - 1, by omega⟩
    have ha : i.val = a.val + 1 := by dsimp [a]; omega
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun b _ hb => ?_), if_pos ha]
    · conv_rhs => rw [ha, coeff_X_mul]
    · have hne : i.val ≠ b.val + 1 := fun h => hb (Fin.ext (by omega))
      simp [hne]

-- Multiplication by X in the Newton basis uses the next polynomial in each column.
private theorem newton_intertwine {n : ℕ} (x : Fin n → R) :
    companion n (chernPoly x).coeff * newtonMatrix x = newtonMatrix x * rootMatrix x := by
  ext i j
  let a := extendRoots x
  let p := newton a j.val
  have ha : a j.val = x j := by simp [a, extendRoots, j.isLt]
  have hc (b : Fin n) : companion n (chernPoly x).coeff i b =
      (if i.val = b.val + 1 then 1 else 0) +
      (if b.val + 1 = n then -(newton a n).coeff i.val else 0) := by
    by_cases hb : b.val + 1 = n
    · have hi : i.val ≠ n := Nat.ne_of_lt i.isLt
      simp [companion, hb, hi, a, newton_coeff]
    · simp [companion, hb]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let last : Fin n := ⟨n - 1, by omega⟩
  have hl : last.val + 1 = n := by dsimp [last]; omega
  have hlast :
      (∑ b : Fin n, if b.val + 1 = n then -(newton a n).coeff i.val * p.coeff b.val else 0) =
        -(newton a n).coeff i.val * p.coeff last.val := by
    rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _) (fun b _ hb => ?_), if_pos hl]
    have hne : b.val + 1 ≠ n := fun h => hb (Fin.ext (by omega))
    simp [hne]
  have hleft :
      (companion n (chernPoly x).coeff * newtonMatrix x) i j =
        (X * p).coeff i.val - (newton a n).coeff i.val * p.coeff last.val := by
    simp only [Matrix.mul_apply, hc, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    change (∑ b : Fin n, if i.val = b.val + 1 then p.coeff b.val else 0) +
      (∑ b : Fin n, if b.val + 1 = n then -(newton a n).coeff i.val * p.coeff b.val else 0) = _
    rw [sum_shift_left, hlast, neg_mul, sub_eq_add_neg]
  have hright :
      (newtonMatrix x * rootMatrix x) i j =
        p.coeff i.val * x j +
          if j.val + 1 < n then (newton a (j.val + 1)).coeff i.val else 0 := by
    simp only [Matrix.mul_apply, rootMatrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change p.coeff i.val * x j +
      (∑ b : Fin n, if b.val = j.val + 1 then (newton a b.val).coeff i.val else 0) = _
    congr 1
    split_ifs with hj
    · let next : Fin n := ⟨j.val + 1, hj⟩
      rw [Finset.sum_eq_single_of_mem next (Finset.mem_univ _) (fun b _ hb => ?_), if_pos rfl]
      have hne : b.val ≠ j.val + 1 := fun h => hb (Fin.ext h)
      simp [hne]
    · apply Finset.sum_eq_zero
      intro b _
      have hne : b.val ≠ j.val + 1 := by omega
      simp [hne]
  have hs : (newton a (j.val + 1)).coeff i.val =
      (X * p).coeff i.val - p.coeff i.val * x j := by
    rw [newton_succ, mul_sub, coeff_sub, coeff_mul_C, ha, mul_comm p X]
  rw [hleft, hright]
  split_ifs with hj
  · have hz : p.coeff last.val = 0 :=
      coeff_eq_zero_of_natDegree_lt ((newton_degree _ _).trans_lt (by omega))
    rw [hz, hs]
    ring
  · have he : j.val + 1 = n := by omega
    have hjl : last.val = j.val := by omega
    have hcoeff := congrArg (fun l : ℕ => (newton a l).coeff i.val) he.symm
    rw [hcoeff, hjl, show p.coeff j.val = 1 from newton_diag _ _, mul_one, hs]
    ring

end

end OMA.Mo108852

open OMA.Mo108852 in
theorem oma_root_main_mo_108852 : type_of% @OMA.S_mo_108852.main := by
  intro R _ n k x
  classical
  let A := companion n (chernPoly x).coeff
  let P := newtonMatrix x
  let T := rootMatrix x
  change (pencil (additiveCompound k A)).det = _
  have h := pencil_intertwine _ _ _
    (additive_intertwine (k := k) A P T (newton_intertwine x))
  have hP : (compound k P).det = 1 := by
    apply compound_det_one P Fin.val Fin.val_injective
    · intro i j hn
      by_contra! hlt
      exact hn (newton_upper x i j hlt)
    · exact newton_one x
  have hmap : ((compound k P).map (C : R →+* Polynomial R)).det = 1 :=
    ((C : R →+* Polynomial R).map_det (compound k P)).symm.trans (by rw [hP, map_one])
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, hmap, mul_one, one_mul] at hdet
  rw [hdet]
  let f (i : Fin n) := n - i.val
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    dsimp [f] at h
    omega
  have hs (i j : Fin n) (hn : T i j ≠ 0) : f i ≤ f j := by
    dsimp [f]
    by_contra! hh
    exact hn (root_lower x i j (by omega))
  rw [additive_det T f hf hs]
  simp only [T, root_diag]

open OMA.Mo108852 in
theorem OMA.solution : OMA.R_mo_108852_R1.H3 := by
  intro R _ n x
  have hup : (newtonMatrix x).IsUpperTriangular := fun i j h => newton_upper x i j h
  have hdet : (newtonMatrix x).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Finset.prod_eq_one (fun i _ => newton_one x i)
  have hu : IsUnit (newtonMatrix x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  refine ⟨hu.unit, rootMatrix x, fun i j h => root_lower x i j h, fun i => root_diag x i, ?_⟩
  rw [IsUnit.unit_spec]
  exact newton_intertwine x
