import OMAStatements.S_mo_245760

-- Crux: ∀ (n : ℕ), 1 ≤ n → ∀ x : CliffordAlgebra (Q n),
--   x ∈ cliffFiltLt n n → (∀ s : S n, s ∈ SMinus n → cliffAction n x s = 0) → x = 0.
-- Right multiplication by the element P acting as spinor parity sends grade k
-- to grade 2n − k. If x kills the odd spinors then xP = x, so an x supported
-- below n is also supported above n. Independence of the grades forces x = 0.

open scoped BigOperators TensorProduct LieAlgebra Matrix
open OMA.S_mo_245760 CliffordAlgebra Module
noncomputable section
namespace Spin
variable {n k : ℕ}
abbrev C (n : ℕ) := CliffordAlgebra (Q n)
abbrev E (n : ℕ) := ExteriorAlgebra ℂ (V n)
abbrev F (n : ℕ) := equivExterior (Q n)
abbrev I (n : ℕ) := Fin n ⊕ Fin n
abbrev c (n : ℕ) := ι (Q n)
abbrev e (n : ℕ) : V n →ₗ[ℂ] E n := ExteriorAlgebra.ι ℂ

lemma hBskew (M : g n) (u v : V n) : B n (M.1 *ᵥ u) v = - B n u (M.1 *ᵥ v) := by
  have hM : M.1ᵀ * LieAlgebra.Orthogonal.JD (Fin n) ℂ =
      LieAlgebra.Orthogonal.JD (Fin n) ℂ * (-M.1) :=
    (mem_skewAdjointMatricesSubmodule _ _).mp M.2
  have hBjd (x y : V n) : B n x y = x ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ y) := by
    simp only [B, LinearMap.mk₂_apply, dotProduct, Fintype.sum_sum_type,
      LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      Matrix.one_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, Finset.sum_add_distrib]
  rw [hBjd, hBjd]
  calc
    (M.1 *ᵥ u) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v)
      = ((M.1ᵀ)ᵀ *ᵥ u) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v) := by
          rw [Matrix.transpose_transpose]
    _ = (u ᵥ* M.1ᵀ) ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v) := by
          rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (M.1ᵀ *ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ v)) :=
          (Matrix.dotProduct_mulVec u M.1ᵀ _).symm
    _ = u ⬝ᵥ ((M.1ᵀ * LieAlgebra.Orthogonal.JD (Fin n) ℂ) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((LieAlgebra.Orthogonal.JD (Fin n) ℂ * (-M.1)) *ᵥ v) := by rw [hM]
    _ = - (u ⬝ᵥ (LieAlgebra.Orthogonal.JD (Fin n) ℂ *ᵥ (M.1 *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg]
lemma hpolar (u v : V n) : QuadraticMap.polar (Q n) u v = B n u v := by
  change (∑ i : Fin n, (u + v) (Sum.inl i) * (u + v) (Sum.inr i)) -
      (∑ i : Fin n, u (Sum.inl i) * u (Sum.inr i)) -
      (∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i)) =
    ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i))
  simp only [Pi.add_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
lemma hcomm2 (u v w : V n) :
    CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w -
      CliffordAlgebra.ι (Q n) w * (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v) =
    B n v w • CliffordAlgebra.ι (Q n) u - B n u w • CliffordAlgebra.ι (Q n) v := by
  have h1 : CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w =
      algebraMap ℂ _ (B n v w) -
        CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) v := by
    simpa [hpolar] using CliffordAlgebra.ι_mul_ι_comm (Q := Q n) v w
  have h2 : CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) u =
      algebraMap ℂ _ (B n u w) -
        CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) w :=
    eq_sub_of_add_eq' (by simpa [hpolar] using CliffordAlgebra.ι_mul_ι_add_swap (Q := Q n) u w)
  calc
    CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w -
        CliffordAlgebra.ι (Q n) w * (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v)
      = CliffordAlgebra.ι (Q n) u *
          (CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) w) -
        (CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) u) *
          CliffordAlgebra.ι (Q n) v := by simp only [mul_assoc]
    _ = CliffordAlgebra.ι (Q n) u *
          (algebraMap ℂ _ (B n v w) -
            CliffordAlgebra.ι (Q n) w * CliffordAlgebra.ι (Q n) v) -
        (algebraMap ℂ _ (B n u w) -
          CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) w) *
          CliffordAlgebra.ι (Q n) v := by rw [h1, h2]
    _ = algebraMap ℂ _ (B n v w) * CliffordAlgebra.ι (Q n) u -
        algebraMap ℂ _ (B n u w) * CliffordAlgebra.ι (Q n) v := by
      rw [Algebra.commutes (B n v w) (CliffordAlgebra.ι (Q n) u)]
      noncomm_ring
    _ = B n v w • CliffordAlgebra.ι (Q n) u - B n u w • CliffordAlgebra.ι (Q n) v := by
      simp only [Algebra.smul_def]
lemma hstd_exp (w : V n) :
    ∑ r : Fin n ⊕ Fin n, B n (dualBasis n r) w • stdBasis n r = w := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis, dualBasis,
    Pi.single_apply]
  have hBdual (r : Fin n ⊕ Fin n) : B n (Pi.single (Sum.swap r) 1) w = w r := by
    rcases r with i | i
    · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
    · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
  simp_rw [hBdual]
  simp
lemma hdual_exp (w : V n) :
    ∑ r : Fin n ⊕ Fin n, B n (stdBasis n r) w • dualBasis n r = w := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis, dualBasis,
    Pi.single_apply]
  have hBstd (r : Fin n ⊕ Fin n) : B n (Pi.single r 1) w = w (Sum.swap r) := by
    rcases r with i | i
    · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
    · simp [B, Sum.swap, Pi.single_apply, Finset.sum_ite_eq']
  simp_rw [hBstd]
  rw [← Equiv.sum_comp (Equiv.sumComm (Fin n) (Fin n))]
  simp only [Sum.swap]
  rcases k with k | k <;> simp
lemma hadj (M : g n) (w : V n) :
    spinLift n M * CliffordAlgebra.ι (Q n) w - CliffordAlgebra.ι (Q n) w * spinLift n M =
    CliffordAlgebra.ι (Q n) (M.1 *ᵥ w) := by
  simp only [spinLift, LieHom.coe_mk, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [hcomm2]
  rw [Finset.sum_sub_distrib]
  have hterm1 : (∑ r : Fin n ⊕ Fin n,
      B n (dualBasis n r) w • CliffordAlgebra.ι (Q n) (M.1 *ᵥ stdBasis n r)) =
      CliffordAlgebra.ι (Q n) (M.1 *ᵥ w) := by
    conv_rhs => rw [← hstd_exp w]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
  have hterm2 : (∑ r : Fin n ⊕ Fin n,
      B n (M.1 *ᵥ stdBasis n r) w • CliffordAlgebra.ι (Q n) (dualBasis n r)) =
      - CliffordAlgebra.ι (Q n) (M.1 *ᵥ w) := by
    simp_rw [hBskew M, neg_smul, Finset.sum_neg_distrib]
    congr 1
    conv_rhs => rw [← hdual_exp (M.1 *ᵥ w)]
    simp only [map_sum, map_smul]
  rw [hterm1, hterm2, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

lemma symB (u v : V n) : B n u v = B n v u := by
  rw [← hpolar, ← hpolar, QuadraticMap.polar_comm]

lemma Fmul (v : V n) (x : C n) :
    F n (c n v * x) = e n v * F n x + (2 : ℂ)⁻¹ • contractLeft (B n v) (F n x) := by
  have h : QuadraticMap.associated (-(Q n)) v = -((2 : ℂ)⁻¹ • B n v) := by
    apply LinearMap.ext
    intro w
    rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, ← hpolar]
    exact congrArg Neg.neg (by
      change QuadraticMap.associatedHom ℂ (Q n) v w = _
      rw [QuadraticMap.associated_apply]
      exact congrArg (fun a : ℂ => a • QuadraticMap.polar (Q n) v w) (invOf_eq_inv (2 : ℂ)))
  change changeForm changeForm.associated_neg_proof (ι (Q n) v * x) = _
  rw [changeForm_ι_mul, h]
  change e n v * F n x - contractLeft (-((2 : ℂ)⁻¹ • B n v)) (F n x) = _
  rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, sub_neg_eq_add]

lemma Fcon (d : Dual ℂ (V n)) (x : C n) :
    F n (contractLeft d x) = contractLeft d (F n x) :=
  changeForm_contractLeft changeForm.associated_neg_proof _ _

lemma Falg (r : ℂ) : F n (algebraMap ℂ _ r) = algebraMap ℂ _ r :=
  changeForm_algebraMap changeForm.associated_neg_proof _

lemma innerCon (v : V n) (x : C n) :
    contractLeft (B n v) x = c n v * x - involute x * c n v := by
  unfold c
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [contractLeft_algebraMap, AlgHom.commutes, Algebra.commutes, sub_self]
  | add x y hx hy => rw [map_add, hx, hy, map_add, add_mul, mul_add]; abel
  | ι_mul y u ih =>
    rw [contractLeft_ι_mul, ih, map_mul, involute_ι, Algebra.smul_def,
      ← hpolar, ← ι_mul_ι_add_swap (Q := Q n)]
    noncomm_ring

-- Under the exterior equivalence this is the Euler operator. The two
-- contractions in the correction term cancel in pairs by anticommutativity.
def deg (n : ℕ) : End ℂ (C n) :=
  ∑ i : I n, (LinearMap.mulLeft ℂ (c n (stdBasis n i))).comp
    (contractLeft (B n (dualBasis n i)))

lemma deg_app (x : C n) : deg n x =
    ∑ i : I n, c n (stdBasis n i) * contractLeft (B n (dualBasis n i)) x := by
  simp only [deg, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

lemma degF (x : C n) : F n (deg n x) =
    ∑ i : I n, e n (stdBasis n i) * contractLeft (B n (dualBasis n i)) (F n x) := by
  simp only [deg_app, map_sum, Fmul, Fcon, Finset.sum_add_distrib]
  suffices h : ∑ i : I n, contractLeft (B n (stdBasis n i))
      (contractLeft (B n (dualBasis n i)) (F n x)) = 0 by
    rw [← Finset.smul_sum, h, smul_zero, add_zero]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  change contractLeft (B n (stdBasis n (.inl i))) (contractLeft (B n (stdBasis n (.inr i))) (F n x)) +
    contractLeft (B n (stdBasis n (.inr i))) (contractLeft (B n (stdBasis n (.inl i))) (F n x)) = 0
  rw [contractLeft_comm, neg_add_cancel]

lemma euler {y : E n} (hy : y ∈ ⋀[ℂ]^k (V n)) :
    (∑ i : I n, e n (stdBasis n i) * contractLeft (B n (dualBasis n i)) y) = (k : ℂ) • y := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [contractLeft_algebraMap]
  | add a b j _ _ ha hb => simp only [map_add, mul_add, Finset.sum_add_distrib, ha, hb, smul_add]
  | mem_mul m hm j y _ ih =>
    obtain ⟨v,rfl⟩ := hm
    have sw (u : V n) (z : E n) : e n u * (e n v * z) = -(e n v * (e n u * z)) := by
      rw [← mul_assoc, ← mul_assoc, ← neg_mul]
      congr 1
      apply eq_neg_of_add_eq_zero_left
      rw [ι_mul_ι_add_swap]
      simp [QuadraticMap.polar]
    change (∑ i : I n, e n (stdBasis n i) * contractLeft (B n (dualBasis n i)) (e n v * y)) = _
    simp only [contractLeft_ι_mul, mul_sub, mul_smul_comm, sw, sub_neg_eq_add,
      Finset.sum_add_distrib, ← Finset.mul_sum, ih, ← smul_mul_assoc, ← Finset.sum_mul,
      ← map_smul, ← map_sum, hstd_exp, Nat.cast_succ, add_smul, one_smul]
    rw [add_comm, map_add, add_mul]

lemma gradeDeg {x : C n} (hx : x ∈ cliffSub n k) : deg n x = (k : ℂ) • x := by
  obtain ⟨y,hy,rfl⟩ := hx
  apply (F n).injective
  change F n (deg n ((F n).symm y)) = F n ((k : ℂ) • (F n).symm y)
  rw [degF, map_smul]
  simp only [LinearEquiv.apply_symm_apply]
  exact euler hy

lemma memGrade {x : C n} : x ∈ cliffSub n k ↔ F n x ∈ ⋀[ℂ]^k (V n) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change F n ((F n).symm y) ∈ _
    rwa [LinearEquiv.apply_symm_apply]
  · intro h
    exact ⟨_,h,(F n).symm_apply_apply x⟩

lemma allGrade (x : C n) : x ∈ ⨆ k : ℕ, cliffSub n k := by
  have h : F n x ∈ ⨆ k : ℕ, ⋀[ℂ]^k (V n) := by
    rw [(DirectSum.Decomposition.isInternal (fun k => ⋀[ℂ]^k (V n))).submodule_iSup_eq_top]
    trivial
  unfold cliffSub
  rw [← Submodule.map_iSup]
  exact ⟨_,h,(F n).symm_apply_apply x⟩

lemma eigGrade {x : C n} (h : deg n x = (k : ℂ) • x) : x ∈ cliffSub n k := by
  let U := ⨆ a ∈ ({a : ℂ | a ≠ (k : ℂ)}), (deg n).eigenspace a
  have htop : x ∈ cliffSub n k ⊔ U := by
    refine (show (⨆ j, cliffSub n j) ≤ cliffSub n k ⊔ U from iSup_le fun j => ?_) (allGrade x)
    by_cases hj : j = k
    · exact hj ▸ le_sup_left
    apply le_sup_of_le_right
    refine le_iSup₂_of_le (j : ℂ) (by exact_mod_cast hj : (j : ℂ) ≠ (k : ℂ)) ?_
    exact fun y hy => End.mem_eigenspace_iff.mpr (gradeDeg hy)
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp htop
  have hd : Disjoint ((deg n).eigenspace (k : ℂ)) U :=
    (End.eigenspaces_iSupIndep _).disjoint_biSup (by simp)
  have hz' : z ∈ (deg n).eigenspace (k : ℂ) := by
    have t := Submodule.sub_mem ((deg n).eigenspace (k : ℂ))
      (End.mem_eigenspace_iff.mpr h) (End.mem_eigenspace_iff.mpr (gradeDeg hy))
    simpa using t
  rw [Submodule.disjoint_def.mp hd z hz' hz, add_zero]
  exact hy

section Pow
variable {M : Type} [AddCommGroup M] [Module ℂ M] {q : QuadraticForm ℂ M}
abbrev pw (q : QuadraticForm ℂ M) (j : ℕ) := LinearMap.range (ι q) ^ j

lemma pow0 {x : CliffordAlgebra q} (hx : x ∈ pw q 0) : ∃ r : ℂ, algebraMap ℂ _ r = x := by
  rw [pw, pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hx
  simpa only [Algebra.algebraMap_eq_smul_one] using hx

lemma powUp (v : M) {x : CliffordAlgebra q} (hx : x ∈ pw q k) : ι q v * x ∈ pw q (k+1) := by
  rw [pw,pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx

lemma powDown (d : Dual ℂ M) {x : CliffordAlgebra q} (hx : x ∈ pw q k) :
    contractLeft d x ∈ pw q (k - 1) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [contractLeft_algebraMap]; exact Submodule.zero_mem _
  | add a b j _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | mem_mul m hm j y hy ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [contractLeft_ι_mul]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) ?_
    cases j with
    | zero =>
      obtain ⟨r,rfl⟩ := pow0 hy
      rw [contractLeft_algebraMap, mul_zero]
      exact Submodule.zero_mem _
    | succ j => exact powUp v ih

lemma powInv {x : CliffordAlgebra q} (hx : x ∈ pw q k) :
    involute x = (-1 : ℂ)^k • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, pow_zero, one_smul]
  | add a b j _ _ ha hb => rw [map_add,ha,hb,smul_add]
  | mem_mul m hm j y _ ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [map_mul, involute_ι, ih, pow_succ, mul_neg_one, neg_smul, neg_mul, mul_smul_comm]

lemma invCon (d : Dual ℂ M) (x : CliffordAlgebra q) :
    involute (contractLeft d x) = -contractLeft d (involute x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, contractLeft_algebraMap, map_zero, neg_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]
  | ι_mul y v ih =>
    rw [contractLeft_ι_mul, map_sub, map_smul, map_mul, involute_ι, ih, map_mul,
      involute_ι, neg_mul_neg, neg_mul, map_neg, neg_neg, contractLeft_ι_mul]
end Pow

lemma Finv (x : C n) : F n (involute x) = involute (F n x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, Falg, AlgHom.commutes]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | ι_mul y v ih =>
    change F n (involute (c n v * y)) = involute (F n (c n v * y))
    rw [map_mul, involute_ι, neg_mul, map_neg, Fmul, Fmul, ih, map_add, map_mul,
      involute_ι, neg_mul, map_smul, invCon, smul_neg, neg_add]

lemma gradeInv {x : C n} (hx : x ∈ cliffSub n k) : involute x = (-1 : ℂ)^k • x := by
  apply (F n).injective
  rw [Finv,map_smul]
  exact powInv (memGrade.mp hx)

lemma actVec (v : V n) : cliffAction n (c n v) = cliffVec n v := by
  simp only [cliffAction, c, lift_ι_apply]

lemma actInv (x : C n) (s : S n) :
    involute (cliffAction n x s) = cliffAction n (involute x) (involute s) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    change involute (r • s) = r • involute s
    rw [map_smul]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | ι_mul y v ih =>
    change involute (cliffAction n (c n v * y) s) = cliffAction n (involute (c n v * y)) (involute s)
    rw [map_mul, actVec, End.mul_apply, map_mul, involute_ι, map_mul, map_neg, actVec,
      End.mul_apply, LinearMap.neg_apply]
    simp only [cliffVec, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.mulLeft_apply, map_add, map_mul, involute_ι, neg_mul, invCon, ih, neg_add]

lemma act_zero {x : C n} (hx : cliffAction n x = 0) (v : V n) :
    cliffAction n (contractLeft (B n v) x) = 0 := by
  have hi : cliffAction n (involute x) = 0 := by
    apply LinearMap.ext
    intro s
    have h := actInv x (involute s)
    rw [involute_involute,hx,LinearMap.zero_apply,map_zero] at h
    exact h.symm
  rw [innerCon,map_sub,map_mul,map_mul,hx,hi,mul_zero,zero_mul,sub_zero]

def low (n k : ℕ) := ⨆ j : {j : ℕ // j < k}, cliffSub n j.val

lemma lo {j : ℕ} (hj : j < k) : cliffSub n j ≤ low n k :=
  le_iSup (fun i : {i : ℕ // i < k} => cliffSub n i.val) ⟨j,hj⟩

lemma downLow (d : Dual ℂ (V n)) {x : C n} (hx : x ∈ low n (k+1)) :
    contractLeft d x ∈ low n k := by
  unfold low at hx
  refine Submodule.iSup_induction _ (motive := fun z => contractLeft d z ∈ low n k) hx ?_ ?_ ?_
  · intro j y hy
    rcases j with ⟨_|j,hj⟩
    · have h : F n y ∈ pw 0 0 := memGrade.mp hy
      obtain ⟨r,hr⟩ := pow0 h
      have hh : y = algebraMap ℂ _ r := (F n).injective (by rw [Falg,hr])
      rw [hh, contractLeft_algebraMap]
      exact Submodule.zero_mem _
    · apply lo (show j < k by omega)
      rw [memGrade, Fcon]
      exact powDown d (memGrade.mp hy)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb

lemma bounded (x : C n) : ∃ k, x ∈ low n k := by
  have h : ∀ z ∈ ⨆ j, cliffSub n j, ∃ k, z ∈ low n k := by
    intro z hz
    refine Submodule.iSup_induction _ (motive := fun z => ∃ k, z ∈ low n k) hz ?_ ?_ ?_
    · intro j y hy
      exact ⟨j+1,lo (Nat.lt_succ_self j) hy⟩
    · exact ⟨0,Submodule.zero_mem _⟩
    · intro a b ha hb
      obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := hb
      have mono {s t : ℕ} (h : s ≤ t) : low n s ≤ low n t :=
        iSup_le fun l => lo (l.property.trans_le h)
      exact ⟨max i j,Submodule.add_mem _ (mono (le_max_left i j) hi) (mono (le_max_right i j) hj)⟩
  exact h x (allGrade x)

-- The kernel is closed under contractions, which lower the degree bound.
-- Induction therefore kills all contractions of x, leaving only a scalar.
lemma faithfulAux {x : C n} (hx : x ∈ low n k) (h : cliffAction n x = 0) : x = 0 := by
  induction k generalizing x with
  | zero =>
    have hb : low n 0 ≤ ⊥ := iSup_le fun j => False.elim (Nat.not_lt_zero _ j.property)
    exact (Submodule.mem_bot ℂ).mp (hb hx)
  | succ k ih =>
    have hd : deg n x = (0 : ℕ) • x := by
      rw [deg_app, zero_smul]
      apply Finset.sum_eq_zero
      intro i _
      rw [ih (downLow _ hx) (act_zero h _), mul_zero]
    have hg : x ∈ cliffSub n 0 := eigGrade (by simpa using hd)
    obtain ⟨r,hr⟩ := pow0 (memGrade.mp hg)
    have he : x = algebraMap ℂ _ r := (F n).injective (by rw [Falg,hr])
    rw [he, AlgHom.commutes] at h
    have hr0 : r = 0 := (FaithfulSMul.algebraMap_injective ℂ (End ℂ (S n))) (by rw [h,map_zero])
    rw [he,hr0,map_zero]

local instance finiteS (n : ℕ) : Module.Finite ℂ (S n) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin n)).ExteriorAlgebra
local instance finiteC (n : ℕ) : Module.Finite ℂ (C n) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (V n)).ExteriorAlgebra.map (F n).symm)

lemma actBij (n : ℕ) : Function.Bijective (cliffAction n) := by
  have hi : Function.Injective (cliffAction n) := by
    intro x y h
    obtain ⟨k,hk⟩ := bounded (x-y)
    exact sub_eq_zero.mp (faithfulAux hk (by rw [map_sub,h,sub_self]))
  refine ⟨hi, ?_⟩
  have hd : finrank ℂ (C n) = finrank ℂ (End ℂ (S n)) := by
    rw [(F n).finrank_eq, finrank_eq_card_basis (Module.finBasis ℂ (V n)).ExteriorAlgebra,
      Fintype.card_finset, Fintype.card_fin]
    change _ = finrank ℂ (S n →ₗ[ℂ] S n)
    rw [Module.finrank_linearMap, finrank_eq_card_basis (Pi.basisFun ℂ (Fin n)).ExteriorAlgebra,
      Fintype.card_finset, Fintype.card_fin]
    simp [V, finrank_pi, pow_add]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (cliffAction n).toLinearMap) hd).mp hi

lemma traceBasis (n : ℕ) :
    ∑ i : I n, c n (stdBasis n i) * c n (dualBasis n i) =
      (n : ℂ) • (1 : C n) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have he (i : Fin n) :
      c n (stdBasis n (.inl i)) * c n (dualBasis n (.inl i)) +
      c n (stdBasis n (.inr i)) * c n (dualBasis n (.inr i)) = 1 := by
    change c n (stdBasis n (.inl i)) * c n (stdBasis n (.inr i)) +
      c n (stdBasis n (.inr i)) * c n (stdBasis n (.inl i)) = 1
    rw [ι_mul_ι_add_swap, hpolar]
    simp [B, stdBasis, Pi.single_apply]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

abbrev parity (n : ℕ) : End ℂ (S n) := involute.toLinearMap

lemma vol (n : ℕ) : ∃ P : C n, cliffAction n P = parity n := (actBij n).2 _

-- P anticommutes with every vector. In the sum of the two degree terms
-- the twisted right multiplications cancel, leaving 2n times xP.
lemma reflectDeg {P : C n} (hP : cliffAction n P = parity n) (x : C n) :
    deg n (x * P) = ((2 * (n : ℂ)) • x - deg n x) * P := by
  have hp : involute P = P := by
    apply (actBij n).1
    apply LinearMap.ext
    intro s
    have ht := actInv P (involute s)
    rw [involute_involute, hP] at ht
    rw [hP]
    change cliffAction n (involute P) s = involute s
    change involute (involute (involute s)) = _ at ht
    rw [involute_involute] at ht
    exact ht.symm
  have ha (v : V n) : P * c n v = -(c n v * P) := by
    apply (actBij n).1
    rw [map_mul, map_neg, map_mul,hP]
    apply LinearMap.ext
    intro s
    have h := actInv (c n v) s
    rw [involute_ι,map_neg,LinearMap.neg_apply] at h
    exact h
  have hh : deg n (x * P) + deg n x * P =
      (2 : ℂ) • ((∑ i : I n, c n (stdBasis n i) * c n (dualBasis n i)) * x * P) := by
    rw [deg_app, deg_app, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [innerCon, innerCon, map_mul,hp, mul_assoc (involute x) P, ha, two_smul]
    noncomm_ring
  rw [traceBasis, smul_mul_assoc, one_mul, smul_mul_assoc, smul_smul] at hh
  rw [sub_mul, smul_mul_assoc]
  exact eq_sub_of_add_eq hh

lemma reflectGrade {P x : C n} (hP : cliffAction n P = parity n) (hx : x ∈ cliffSub n k)
    (hk : k ≤ 2*n) : x * P ∈ cliffSub n (2*n-k) := by
  apply eigGrade
  rw [reflectDeg hP,gradeDeg hx, ← sub_smul,smul_mul_assoc,Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]

lemma extZero {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    {x : ExteriorAlgebra ℂ M} (hx : x ∈ ⋀[ℂ]^k M) (hk : finrank ℂ M < k) : x = 0 := by
  have hd : finrank ℂ (⋀[ℂ]^k M) = 0 := by rw [exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt hk]
  obtain ⟨a,ha,haz⟩ := (Module.finrank_eq_zero_iff.mp hd) ⟨x,hx⟩
  exact congrArg Subtype.val ((smul_eq_zero.mp haz).resolve_left ha)

lemma gradeZero {x : C n} (hx : x ∈ cliffSub n k) (hk : 2*n < k) : x = 0 := by
  apply (F n).injective
  rw [map_zero]
  apply extZero (memGrade.mp hx)
  simpa [V, finrank_pi, two_mul] using hk

lemma splitS (s : S n) : ∃ a : ↥(SPlus n), ∃ b : ↥(SMinus n), a.val + b.val = s := by
  have hs : s ∈ (SPlus n).toSubmodule ⊔ (SMinus n).toSubmodule := by
    change s ∈ evenOdd (0 : QuadraticForm ℂ (W n)) 0 ⊔ evenOdd _ 1
    rw [(evenOdd_isCompl (0 : QuadraticForm ℂ (W n))).sup_eq_top]
    trivial
  obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp hs
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩

lemma lowFaith {x : C n} (hx : x ∈ low n n)
    (h : ∀ s : S n, s ∈ SMinus n → cliffAction n x s = 0) : x = 0 := by
  obtain ⟨P,hP⟩ := vol n
  have hf : x * P = x := by
    apply (actBij n).1
    rw [map_mul,hP]
    apply LinearMap.ext
    intro s
    obtain ⟨a,b,rfl⟩ := splitS s
    change cliffAction n x (involute (a.val + b.val)) = _
    rw [map_add, involute_eq_of_mem_even (show a.val ∈ evenOdd _ 0 from a.property),
      involute_eq_of_mem_odd (show b.val ∈ evenOdd _ 1 from b.property), map_add, map_neg,
      map_add,h _ b.property,neg_zero]
  have hi : iSupIndep (cliffSub n) := by
    have ht : Function.Injective (fun j : ℕ => (j : ℂ)) := Nat.cast_injective
    exact ((deg n).eigenspaces_iSupIndep.comp ht).mono
      (fun j y hy => End.mem_eigenspace_iff.mpr (gradeDeg hy))
  let U := {j : ℕ | j < n}
  let Z := {j : ℕ | n < j}
  have dd := hi.disjoint_biSup_biSup (s := U) (t := Z)
    (Set.disjoint_left.mpr fun j hj hj' => lt_asymm (show j < n from hj) (show n < j from hj'))
  apply Submodule.disjoint_def.mp dd x
  · exact (show low n n ≤ ⨆ j ∈ U, cliffSub n j from
      iSup_le fun j => le_iSup₂_of_le j.val j.property le_rfl) hx
  · rw [← hf]
    unfold low at hx
    refine Submodule.iSup_induction _ (motive := fun y => y * P ∈ ⨆ j ∈ Z, cliffSub n j) hx ?_ ?_ ?_
    · intro j y hy
      have hj := j.property
      have hl : cliffSub n (2*n-j.val) ≤ ⨆ i ∈ Z, cliffSub n i :=
        le_iSup₂_of_le (2*n-j.val) (show 2*n-j.val ∈ Z from by change n < _; omega) le_rfl
      exact hl (reflectGrade hP hy (by omega))
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b ha hb
      rw [add_mul]; exact Submodule.add_mem _ ha hb

-- Changing the quadratic form preserves the filtration by word length.
-- Applying this in both directions identifies it with the sum of low grades.
section Filtration
variable {M : Type} [AddCommGroup M] [Module ℂ M] {q r : QuadraticForm ℂ M}
def fil (q : QuadraticForm ℂ M) (k : ℕ) := ⨆ j : {j : ℕ // j < k}, pw q j.val

lemma pf {i : ℕ} (hi : i < k) : pw q i ≤ fil q k := le_iSup (fun j : {j : ℕ // j < k} => pw q j.val) ⟨i,hi⟩

lemma cfFil {b : LinearMap.BilinForm ℂ M} (h : b.toQuadraticMap = r - q)
    {x : CliffordAlgebra q} (hx : x ∈ fil q k) : changeForm h x ∈ fil r k := by
  have mon {j : ℕ} {y : CliffordAlgebra q} (hy : y ∈ pw q j) :
      changeForm h y ∈ fil r (j+1) := by
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap a =>
      rw [changeForm_algebraMap]
      apply pf (show 0 < 1 by omega)
      rw [pw,pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton]
      exact ⟨a,(Algebra.algebraMap_eq_smul_one a).symm⟩
    | add a b j _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | mem_mul m hm j y _ ih =>
      obtain ⟨v,rfl⟩ := hm
      rw [changeForm_ι_mul]
      unfold fil at ih
      refine Submodule.iSup_induction _ (motive := fun z => ι r v * z - contractLeft (b v) z ∈ fil r (j.succ+1)) ih ?_ ?_ ?_
      · intro i z hz
        have hi := i.property
        exact Submodule.sub_mem _
          (pf (show i.val + 1 < j.succ + 1 by omega) (powUp v hz))
          (pf (show i.val - 1 < j.succ + 1 by omega) (powDown _ hz))
      · rw [mul_zero,map_zero,sub_zero]
        exact Submodule.zero_mem _
      · intro a b ha hb
        rw [mul_add,map_add,add_sub_add_comm]
        exact Submodule.add_mem _ ha hb
  unfold fil at hx
  refine Submodule.iSup_induction _ (motive := fun z => changeForm h z ∈ fil r k) hx ?_ ?_ ?_
  · intro i y hy
    exact (show fil r (i.val+1) ≤ fil r k from iSup_le fun j =>
      pf (j.property.trans_le i.property)) (mon hy)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb
end Filtration

lemma filtEq (n k : ℕ) : cliffFiltLt n k = low n k := by
  have hl (x : C n) : x ∈ low n k ↔ F n x ∈ fil (0 : QuadraticForm ℂ (V n)) k := by
    unfold low cliffSub
    rw [← Submodule.map_iSup]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change F n ((F n).symm y) ∈ _
      rwa [LinearEquiv.apply_symm_apply]
    · intro h
      exact ⟨_,h,(F n).symm_apply_apply x⟩
  ext x
  rw [hl]
  constructor
  · exact cfFil changeForm.associated_neg_proof
  · intro h
    have hh : (F n).symm (F n x) ∈ fil (Q n) k :=
      cfFil (changeForm.neg_proof changeForm.associated_neg_proof) h
    rw [LinearEquiv.symm_apply_apply] at hh
    exact hh

lemma crux (n : ℕ) (_ : 1 ≤ n) (x : C n) (hx : x ∈ cliffFiltLt n n)
    (h : ∀ s : S n, s ∈ SMinus n → cliffAction n x s = 0) : x = 0 := by
  rw [filtEq] at hx
  exact lowFaith hx h

lemma allS (x : S n) : x ∈ ⨆ j : ℕ, ⋀[ℂ]^j (W n) := by
  rw [(DirectSum.Decomposition.isInternal (fun k => ⋀[ℂ]^k (W n))).submodule_iSup_eq_top]
  trivial

lemma topOff (hk : k ≠ n) {x : S n} (hx : x ∈ ⋀[ℂ]^k (W n)) : topCoeff n x = 0 := by
  have hh : (topCoeff n).comp (⋀[ℂ]^k (W n)).subtype = 0 := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ k (W n))
    rintro _ ⟨v,rfl⟩
    change topCoeff n (ExteriorAlgebra.ιMulti ℂ k v) = 0
    rw [topCoeff, ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_neg hk]
    rfl
  exact LinearMap.congr_fun hh ⟨x,hx⟩

lemma topOne (n : ℕ) : ∃ s : S n, topCoeff n s = 1 := by
  let m : Matrix (Fin n) (Fin n) ℂ := 1
  refine ⟨ExteriorAlgebra.ιMulti ℂ n (fun i => m i), ?_⟩
  rw [topCoeff, ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_pos rfl]
  change (1 : Matrix (Fin n) (Fin n) ℂ).det = 1
  exact Matrix.det_one

lemma topCon (d : Dual ℂ (W n)) (x : S n) : topCoeff n (contractLeft d x) = 0 := by
  refine Submodule.iSup_induction _ (motive := fun y => topCoeff n (contractLeft d y) = 0)
    (allS x) ?_ (by simp) (by intro a b ha hb; rw [map_add,map_add,ha,hb,add_zero])
  intro j y hy
  by_cases h : n < j
  · rw [extZero hy (by simpa [W,finrank_pi] using h),map_zero,map_zero]
  cases j with
  | zero =>
    obtain ⟨r,rfl⟩ := pow0 hy
    rw [contractLeft_algebraMap,map_zero]
  | succ j => exact topOff (show j+1-1 ≠ n by omega) (powDown d hy)

lemma topInv (x : S n) : topCoeff n (involute x) = (-1 : ℂ)^n * topCoeff n x := by
  refine Submodule.iSup_induction _ (motive := fun y =>
    topCoeff n (involute y) = (-1 : ℂ)^n * topCoeff n y)
    (allS x) ?_ (by simp) (by intro a b ha hb; rw [map_add,map_add,ha,hb,map_add,mul_add])
  intro j y hy
  rw [powInv hy,map_smul,smul_eq_mul]
  by_cases hj : j = n
  · rw [hj]
  · rw [topOff hj hy,mul_zero,mul_zero]

lemma formEq (a b : S n) : spinForm n a b = topCoeff n (reverse a * b) := rfl

lemma formInv (a b : S n) :
    spinForm n (involute a) (involute b) = (-1 : ℂ)^n * spinForm n a b := by
  rw [formEq,formEq,reverse_involute,← map_mul,topInv]

lemma formMul (v : W n) (a b : S n) :
    spinForm n (ExteriorAlgebra.ι ℂ v * a) b =
    spinForm n a (ExteriorAlgebra.ι ℂ v * b) := by
  rw [formEq,formEq,reverse.map_mul,reverse_ι,mul_assoc]

lemma formCon (d : Dual ℂ (W n)) (a b : S n) :
    spinForm n (contractLeft d a) b = spinForm n a (contractLeft d b) := by
  induction a using CliffordAlgebra.left_induction generalizing b with
  | algebraMap r =>
    rw [contractLeft_algebraMap, map_zero, LinearMap.zero_apply, formEq, reverse.commutes,
      ← Algebra.smul_def, map_smul, topCon, smul_zero]
  | add a a' ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | ι_mul a v ih =>
    rw [contractLeft_ι_mul,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
      formMul, ih,contractLeft_ι_mul,map_sub,map_smul,formMul,sub_sub_cancel]

lemma formVector (v : V n) (a b : S n) :
    spinForm n (cliffAction n (c n v) a) b = spinForm n a (cliffAction n (c n v) b) := by
  simp only [actVec, cliffVec, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.mulLeft_apply, map_add, formMul, formCon]

-- Multiplication and contraction are self-adjoint for the top coefficient
-- pairing. Reversing the word then gives the adjoint of any Clifford action.
lemma formAdj (x : C n) (a b : S n) :
    spinForm n (cliffAction n x a) b = spinForm n a (cliffAction n (reverse x) b) := by
  induction x using CliffordAlgebra.left_induction generalizing b with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes]
    change spinForm n (r • a) b = spinForm n a (r • b)
    rw [map_smul,LinearMap.smul_apply,map_smul]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
  | ι_mul y v ih =>
    rw [map_mul,End.mul_apply,formVector,ih,reverse.map_mul,reverse_ι,map_mul,End.mul_apply]

lemma dualDim {X : Type} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X] :
    finrank ℂ X = finrank ℂ (Dual ℂ X) := by
  change _ = finrank ℂ (X →ₗ[ℂ] ℂ)
  rw [Module.finrank_linearMap,finrank_self,mul_one]

lemma injOfZero {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (f : X →ₗ[ℂ] Y) (h : ∀ x, f x = 0 → x = 0) : Function.Injective f := by
  intro x y he
  exact sub_eq_zero.mp (h _ (by rw [map_sub,he,sub_self]))

lemma formND (a : S n) (ha : ∀ b, spinForm n a b = 0) : a = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ a).mp
  intro f
  obtain ⟨x,hx⟩ := (actBij n).2 (f.smulRight (1 : S n))
  obtain ⟨s,hs⟩ := topOne n
  have hh := formAdj x a s
  rw [hx,LinearMap.smulRight_apply,map_smul,LinearMap.smul_apply,ha,
    formEq,reverse.map_one,one_mul,hs,smul_eq_mul,mul_one] at hh
  exact hh

lemma formBij (n : ℕ) : Function.Bijective (spinForm n) := by
  have hi := injOfZero (spinForm n) fun x hx => formND x (fun y => LinearMap.congr_fun hx y)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := spinForm n) dualDim).mp hi⟩

lemma formRight (b : S n) (hb : ∀ a, spinForm n a b = 0) : b = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ b).mp
  intro f
  obtain ⟨a,rfl⟩ := (formBij n).2 f
  exact hb a

lemma revSpin (A : g n) : reverse (spinLift n A) = -spinLift n A := by
  have hh : ∑ i : I n, B n (A.val *ᵥ stdBasis n i) (dualBasis n i) = 0 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    change B n (A.val *ᵥ stdBasis n (.inl i)) (stdBasis n (.inr i)) +
      B n (A.val *ᵥ stdBasis n (.inr i)) (stdBasis n (.inl i)) = 0
    rw [hBskew,symB,neg_add_cancel]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  simp only [spinLift, LieHom.coe_mk, map_smul, map_sum, reverse.map_mul, reverse_ι,
    ← smul_add, ← Finset.sum_add_distrib, ι_mul_ι_add_swap, hpolar]
  rw [← map_sum, hh, map_zero, smul_zero]

lemma invariant (A : g n) (a b : S n) :
    spinForm n (cliffAction n (spinLift n A) a) b +
      spinForm n a (cliffAction n (spinLift n A) b) = 0 := by
  rw [formAdj,revSpin,map_neg,LinearMap.neg_apply,map_neg,neg_add_cancel]

abbrev T (n : ℕ) := ↥(SPlus n) ⊗[ℂ] ↥(SMinus n)

lemma pairT (a : ↥(SPlus n)) (b : ↥(SMinus n)) (x : C n) :
    spinPairing n (a ⊗ₜ[ℂ] b) x = spinForm n a.val (cliffAction n x b.val) := by
  rw [spinPairing, TensorProduct.lift.tmul]
  rfl

lemma pairLie (A : g n) (t : T n) (x : C n) :
    spinPairing n ⁅A,t⁆ x + spinPairing n t ⁅A,x⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [lie_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,
      add_add_add_comm,ha,hb,add_zero]
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right,map_add,LinearMap.add_apply,pairT,pairT,pairT]
    change spinForm n (cliffAction n (spinLift n A) a.val) (cliffAction n x b.val) +
      spinForm n a.val (cliffAction n x (cliffAction n (spinLift n A) b.val)) +
      spinForm n a.val (cliffAction n (spinLift n A * x - x * spinLift n A) b.val) = 0
    rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,End.mul_apply,End.mul_apply,map_sub]
    rw [add_assoc, add_sub_cancel, invariant]

abbrev der (A : g n) := OMA.S_mo_245760.extDeriv (Matrix.toLin' A.val)

lemma derAlg (A : g n) (r : ℂ) : der A (algebraMap ℂ _ r) = 0 := by
  simp only [der, OMA.S_mo_245760.extDeriv,foldr'_algebraMap,smul_zero]

lemma derMul (A : g n) (v : V n) (y : E n) :
    der A (e n v * y) = e n (A.val *ᵥ v) * y + e n v * der A y := by
  unfold der OMA.S_mo_245760.extDeriv
  rw [foldr'_ι_mul]
  rfl

lemma derCon (A : g n) (v : V n) (y : E n) :
    der A (contractLeft (B n v) y) =
    contractLeft (B n (A.val *ᵥ v)) y + contractLeft (B n v) (der A y) := by
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => rw [derAlg,contractLeft_algebraMap,contractLeft_algebraMap,map_zero,map_zero,add_zero]
  | add a b ha hb => simp only [map_add,ha,hb]; abel
  | ι_mul z u ih =>
    rw [contractLeft_ι_mul,map_sub,map_smul,derMul,ih,contractLeft_ι_mul,derMul,
      map_add,contractLeft_ι_mul,contractLeft_ι_mul,hBskew,neg_smul,mul_add]
    abel

-- The commutator with the spin lift agrees on generators with the given
-- action on V. The derivation rule for contractions extends this to every word.
lemma equivLie (A : g n) (x : C n) : F n ⁅A,x⁆ = ⁅A,F n x⁆ := by
  change F n (spinLift n A * x - x * spinLift n A) = der A (F n x)
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [Algebra.commutes,sub_self,map_zero,Falg,derAlg]
  | add a b ha hb =>
    rw [mul_add,add_mul,add_sub_add_comm,map_add,ha,hb,map_add,map_add]
  | ι_mul y v ih =>
    have hh : spinLift n A * (c n v * y) - c n v * y * spinLift n A =
        c n (A.val *ᵥ v) * y + c n v * (spinLift n A * y - y * spinLift n A) := by
      unfold c
      rw [← hadj]
      noncomm_ring
    rw [hh,map_add,Fmul,Fmul,ih,Fmul,map_add,derMul,map_smul,derCon,smul_add]
    abel

lemma symmLie (A : g n) (y : E n) : (F n).symm ⁅A,y⁆ = ⁅A,(F n).symm y⁆ := by
  apply (F n).injective
  rw [LinearEquiv.apply_symm_apply,equivLie,LinearEquiv.apply_symm_apply]

lemma gradeLie (A : g n) {x : C n} (hx : x ∈ cliffSub n k) : ⁅A,x⁆ ∈ cliffSub n k := by
  rw [memGrade,equivLie]
  exact (wedgeRep n k).lie_mem (memGrade.mp hx)

def gradeRep (n k : ℕ) : LieSubmodule ℂ (g n) (C n) where
  toSubmodule := cliffSub n k
  lie_mem := fun {A _} hx => gradeLie A hx

def gradeEquiv (n k : ℕ) : ↥(gradeRep n k) ≃ₗ⁅ℂ, g n⁆ ↥(wedgeRep n k) where
  toFun x := ⟨F n x.val,memGrade.mp x.property⟩
  map_add' x y := Subtype.ext (map_add (F n) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (F n) a x.val)
  map_lie' {A x} := Subtype.ext (equivLie A x.val)
  invFun y := ⟨(F n).symm y.val,⟨y.val,y.property,rfl⟩⟩
  left_inv x := Subtype.ext ((F n).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((F n).apply_symm_apply y.val)

def matchedRep (n : ℕ) : LieSubmodule ℂ (g n) (C n) where
  toSubmodule := matchedClifford n
  lie_mem {A x} hx := by
    change x ∈ matchedClifford n at hx
    unfold matchedClifford at hx
    refine Submodule.iSup_induction _ (motive := fun z => ⁅A,z⁆ ∈ matchedClifford n) hx ?_ ?_ ?_
    · intro j y hy
      exact Submodule.mem_iSup_of_mem j (gradeLie A hy)
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro a b ha hb
      rw [lie_add]; exact Submodule.add_mem _ ha hb

def upgrade {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [LieRingModule (g n) X] [LieModule ℂ (g n) X] [LieRingModule (g n) Y] [LieModule ℂ (g n) Y]
    (f : X ≃ₗ[ℂ] Y) (h : ∀ (A : g n) x, f ⁅A,x⁆ = ⁅A,f x⁆) : X ≃ₗ⁅ℂ, g n⁆ Y where
  toFun := f
  map_add' := f.map_add
  map_smul' := f.map_smul
  map_lie' {A x} := h A x
  invFun := f.symm
  left_inv := f.symm_apply_apply
  right_inv := f.apply_symm_apply

lemma plusInv (a : ↥(SPlus n)) : involute a.val = a.val :=
  involute_eq_of_mem_even a.property

lemma minusInv (b : ↥(SMinus n)) : involute b.val = -b.val :=
  involute_eq_of_mem_odd b.property

lemma vanishSign {x : C n} (a : S n) (b : ↥(SMinus n)) {u v : ℂ}
    (ha : involute a = u • a) (hx : involute x = v • x) (huv : u * v = (-1)^n) :
    spinForm n a (cliffAction n x b.val) = 0 := by
  have hh := formInv a (cliffAction n x b.val)
  rw [ha,actInv,minusInv,hx,map_smul,LinearMap.smul_apply,map_neg,map_smul,
    LinearMap.smul_apply,map_neg,map_smul,smul_eq_mul,smul_eq_mul,
    mul_neg,← mul_assoc,huv] at hh
  have ht : (2 : ℂ) * ((-1 : ℂ)^n * spinForm n a (cliffAction n x b.val)) = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by norm_num))).resolve_left
    (by exact pow_ne_zero _ (by norm_num))

lemma unmatched (hn : 1 ≤ n) (t : T n) {x : C n} (hx : x ∈ cliffSub n k)
    (hk : k % 2 ≠ (n-1) % 2) : spinPairing n t x = 0 := by
  have he : (1 : ℂ) * (-1)^k = (-1)^n := by
    rw [one_mul,neg_one_pow_eq_pow_mod_two k,neg_one_pow_eq_pow_mod_two n,
      show k % 2 = n % 2 by omega]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb,add_zero]
  | tmul a b =>
    rw [pairT]
    exact vanishSign a.val b (by rw [one_smul,plusInv]) (gradeInv hx) he

lemma onMatch {x : C n} (hx : x ∈ matchedClifford n) :
    involute x = (-1 : ℂ)^(n-1) • x := by
  unfold matchedClifford at hx
  refine Submodule.iSup_induction _ (motive := fun y => involute y = (-1 : ℂ)^(n-1) • y) hx ?_
    (by simp) (by intro a b ha hb; rw [map_add,ha,hb,smul_add])
  intro i y hy
  rw [gradeInv hy,neg_one_pow_eq_pow_mod_two i.val,i.property.2,← neg_one_pow_eq_pow_mod_two]

lemma rightND (hn : 1 ≤ n) (x : C n) (hx : x ∈ matchedClifford n)
    (h : ∀ t, spinPairing n t x = 0) : x = 0 := by
  apply crux n hn x
  · rw [filtEq]
    exact (show matchedClifford n ≤ low n n from iSup_le fun j => lo j.property.1) hx
  intro s hs
  apply formRight
  intro a
  obtain ⟨p,m,rfl⟩ := splitS a
  let b : ↥(SMinus n) := ⟨s,hs⟩
  have hm : spinForm n m.val (cliffAction n x b.val) = 0 := by
    apply vanishSign m.val b (u := -1) (by rw [neg_one_smul,minusInv]) (onMatch hx)
    rw [← pow_succ',Nat.sub_add_cancel hn]
  change spinForm n (p.val + m.val) (cliffAction n x b.val) = 0
  rw [map_add,LinearMap.add_apply,hm,add_zero,← pairT,h]

lemma reflectedPair {P : C n} (hp : cliffAction n P = parity n) (x : C n) (t : T n) :
    spinPairing n t (x * P) = -spinPairing n t x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb,LinearMap.add_apply,neg_add]
  | tmul a b =>
    rw [pairT,pairT,map_mul,hp,End.mul_apply]
    change spinForm n a.val (cliffAction n x (involute b.val)) = _
    rw [minusInv,map_neg,map_neg]

lemma inMatch (hk : k < n) (hp : k % 2 = (n-1) % 2) :
    cliffSub n k ≤ matchedClifford n :=
  le_iSup (fun j : {j : ℕ // j < n ∧ j % 2 = (n-1) % 2} => cliffSub n j.val)
    ⟨k,hk,hp⟩

-- Grades of the wrong parity pair to zero, including the middle grade.
-- Right multiplication by P reduces the remaining high grades to low ones.
lemma vanishAll (hn : 1 ≤ n) (t : T n)
    (ht : ∀ x ∈ matchedClifford n, spinPairing n t x = 0) (x : C n) :
    spinPairing n t x = 0 := by
  have hlow (j : ℕ) (hj : j < n) (y : C n) (hy : y ∈ cliffSub n j) : spinPairing n t y = 0 := by
    by_cases hp : j % 2 = (n-1) % 2
    · exact ht y (inMatch hj hp hy)
    · exact unmatched hn t hy hp
  refine Submodule.iSup_induction _ (motive := fun y => spinPairing n t y = 0)
    (allGrade x) ?_ (by simp) (by intro a b ha hb; rw [map_add,ha,hb,add_zero])
  intro j y hy
  rcases lt_trichotomy j n with h|h|h
  · exact hlow _ h _ hy
  · exact unmatched hn t hy (by omega)
  · by_cases hj : j ≤ 2*n
    · obtain ⟨P,hP⟩ := vol n
      have hh := hlow (2*n-j) (by omega) _ (reflectGrade hP hy hj)
      rwa [reflectedPair hP,neg_eq_zero] at hh
    · rw [gradeZero hy (by omega),map_zero]

-- A tensor functional gives a map from odd spinors to the dual of the even
-- spinors. Lift through the spin form and extend to an endomorphism of S.
lemma realize (f : Dual ℂ (T n)) : ∃ x : C n, ∀ t, spinPairing n t x = f t := by
  let p := (SPlus n).toSubmodule.subtype
  let J : S n →ₗ[ℂ] Dual ℂ ↥(SPlus n) := p.dualMap.comp (spinForm n).flip
  have hi : Function.Injective (spinForm n).flip :=
    injOfZero _ fun b hb => formRight b (fun a => LinearMap.congr_fun hb a)
  have hs : Function.Surjective (spinForm n).flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dualDim).mp hi
  have hJ : Function.Surjective J := by
    have hh : Function.Surjective p.dualMap :=
      LinearMap.dualMap_surjective_iff.mpr (SPlus n).toSubmodule.subtype_injective
    exact hh.comp hs
  obtain ⟨j,hj⟩ := J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hJ)
  let L : ↥(SMinus n) →ₗ[ℂ] S n := j.comp (TensorProduct.curry f).flip
  obtain ⟨a,ha⟩ := LinearMap.exists_extend (p := (SMinus n).toSubmodule) L
  obtain ⟨x,hx⟩ := (actBij n).2 a
  refine ⟨x, fun t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add b c hb hc => rw [map_add,LinearMap.add_apply,hb,hc,map_add]
  | tmul b c =>
    rw [pairT,hx]
    have he : a c.val = j ((TensorProduct.curry f).flip c) := LinearMap.congr_fun ha c
    rw [he]
    exact LinearMap.congr_fun (LinearMap.congr_fun hj ((TensorProduct.curry f).flip c)) b

lemma leftND (hn : 1 ≤ n) (t : T n)
    (ht : ∀ x ∈ matchedClifford n, spinPairing n t x = 0) : t = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ t).mp
  intro f
  obtain ⟨x,hx⟩ := realize f
  rw [← hx]
  exact vanishAll hn t ht x

def pairingM (n : ℕ) : T n →ₗ[ℂ] Dual ℂ ↥(matchedRep n) :=
  (matchedRep n).toSubmodule.subtype.dualMap.comp (spinPairing n)

lemma pairingBij (hn : 1 ≤ n) : Function.Bijective (pairingM n) := by
  have hi : Function.Injective (pairingM n) := by
    apply injOfZero
    intro t ht
    exact leftND hn t (fun x hx => LinearMap.congr_fun ht ⟨x,hx⟩)
  have hi' : Function.Injective (pairingM n).flip := by
    apply injOfZero
    intro x hx
    apply Subtype.ext
    exact rightND hn x.val x.property (fun t => LinearMap.congr_fun hx t)
  have hd : finrank ℂ (T n) = finrank ℂ (Dual ℂ ↥(matchedRep n)) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    rw [← dualDim,dualDim (X := T n)]
    exact LinearMap.finrank_le_finrank_of_injective hi'
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def matchIso (hn : 1 ≤ n) : T n ≃ₗ⁅ℂ,g n⁆ Dual ℂ ↥(matchedRep n) :=
  upgrade (LinearEquiv.ofBijective _ (pairingBij hn)) (by
    intro A t
    apply LinearMap.ext
    intro x
    rw [Dual.lie_apply]
    exact eq_neg_of_add_eq_zero_left (pairLie A t x.val))

lemma Bbij (n : ℕ) : Function.Bijective (B n) := by
  have hi : Function.Injective (B n) := by
    apply injOfZero
    intro x hx
    have h (i : I n) : B n (dualBasis n i) x = 0 := by
      rw [symB,hx,LinearMap.zero_apply]
    have he := hstd_exp x
    simp only [h,zero_smul,Finset.sum_const_zero] at he
    exact he.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B n) dualDim).mp hi⟩

abbrev Wd (n k : ℕ) := ↥(wedgeRep n k)

lemma wedgeBij (n k : ℕ) : Function.Bijective (wedgeToDual n k) := by
  let b := Module.finBasis ℂ (V n)
  have hs : Function.Surjective (exteriorPower.pairingDual ℂ (V n) k) := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← (b.exteriorPower k).dualBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Module.Basis.coe_dualBasis,exteriorPower.basis_coord]
    exact ⟨exteriorPower.ιMulti_family ℂ k b.coord i,rfl⟩
  have he : Function.Surjective (wedgeToDual n k) :=
    hs.comp (exteriorPower.map_surjective (Bbij n).2)
  letI : Module.Finite ℂ (Wd n k) := inferInstanceAs (Module.Finite ℂ (⋀[ℂ]^k (V n)))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := wedgeToDual n k) dualDim).mpr he,he⟩

abbrev wed (u : Fin k → V n) : Wd n k := exteriorPower.ιMulti ℂ k u
abbrev bigWed (u : Fin k → V n) := ExteriorAlgebra.ιMulti ℂ k u

lemma wedgeVal (u v : Fin k → V n) :
    wedgeToDual n k (wed u) (wed v) =
      (Matrix.of fun i j => B n (u j) (v i)).det := by
  change exteriorPower.pairingDual ℂ (V n) k
    (exteriorPower.map k (B n) (exteriorPower.ιMulti ℂ k u)) (exteriorPower.ιMulti ℂ k v) = _
  rw [exteriorPower.map_apply_ιMulti,exteriorPower.pairingDual_ιMulti_ιMulti]
  rfl

lemma bigSucc (u : Fin (k+1) → V n) :
    bigWed u = e n (u 0) * bigWed (fun i : Fin k => u i.succ) := by
  simp only [bigWed, ExteriorAlgebra.ιMulti_apply,List.ofFn_succ,List.prod_cons]

def replace (A : g n) (u : Fin k → V n) (i : Fin k) : Fin k → V n :=
  Function.update u i (A.val *ᵥ u i)

lemma derivBig (A : g n) (u : Fin k → V n) :
    der A (bigWed u) = ∑ i, bigWed (replace A u i) := by
  induction k with
  | zero =>
    have h : bigWed u = algebraMap ℂ (E n) 1 := by
      simp [bigWed, ExteriorAlgebra.ιMulti_apply]
    rw [h,derAlg,Finset.sum_of_isEmpty]
  | succ k ih =>
    let v : Fin k → V n := fun i => u i.succ
    have h0 : bigWed (replace A u 0) = e n (A.val *ᵥ u 0) * bigWed v := by
      rw [bigSucc]
      simp [replace,v]
    have hi (i : Fin k) :
        bigWed (replace A u i.succ) = e n (u 0) * bigWed (replace A v i) := by
      rw [bigSucc]
      have ht : (fun j : Fin k => replace A u i.succ j.succ) = replace A v i := by
        funext j
        by_cases hj : j = i
        · subst j; simp [replace,v]
        · simp [replace,v,hj]
      rw [ht]
      simp [replace,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
    rw [bigSucc,derMul,Fin.sum_univ_succ,h0,ih]
    simp_rw [hi,Finset.mul_sum]
    rfl

lemma derivWed (A : g n) (u : Fin k → V n) :
    ⁅A,wed u⁆ = ∑ i, wed (replace A u i) := by
  apply Subtype.ext
  change der A (bigWed u) = ((⋀[ℂ]^k (V n)).subtype (∑ i, exteriorPower.ιMulti ℂ k (replace A u i)))
  rw [derivBig,map_sum]
  rfl

-- Skew-adjointness turns the column replacements into the negatives of
-- the row replacements after summing the two cofactor expansions.
lemma pairedReplace (A : g n) (u v : Fin k → V n) :
    (∑ i, wedgeToDual n k (wed (replace A u i)) (wed v)) +
    (∑ i, wedgeToDual n k (wed u) (wed (replace A v i))) = 0 := by
  let m : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => B n (u j) (v i)
  let d : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => B n (u j) (A.val *ᵥ v i)
  have hc (j : Fin k) :
      wedgeToDual n k (wed (replace A u j)) (wed v) = m.cramer (-(fun i => d i j)) j := by
    rw [wedgeVal, Matrix.cramer_apply]
    apply congrArg Matrix.det
    ext i l
    rw [Matrix.of_apply,Matrix.updateCol_apply]
    by_cases h : l = j
    · subst l
      simp [replace,d,hBskew]
    · simp [replace,m,h]
  have hr (i : Fin k) :
      wedgeToDual n k (wed u) (wed (replace A v i)) = mᵀ.cramer (d i) i := by
    rw [wedgeVal,Matrix.cramer_transpose_apply]
    apply congrArg Matrix.det
    ext l j
    rw [Matrix.of_apply,Matrix.updateRow_apply]
    by_cases h : l = i
    · subst l; simp [replace,d]
    · simp [replace,m,h]
  simp only [hc,hr,map_neg,Pi.neg_apply,Finset.sum_neg_distrib,Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm,neg_add_cancel]

lemma wedSpan (n k : ℕ) : Submodule.span ℂ (Set.range (wed (n := n) (k := k))) = ⊤ :=
  exteriorPower.ιMulti_span ℂ k (V n)

lemma wedgeLie (A : g n) (a b : Wd n k) :
    wedgeToDual n k ⁅A,a⁆ b + wedgeToDual n k a ⁅A,b⁆ = 0 := by
  have gen (u v : Fin k → V n) :
      wedgeToDual n k ⁅A,wed u⁆ (wed v) + wedgeToDual n k (wed u) ⁅A,wed v⁆ = 0 := by
    rw [derivWed,derivWed,map_sum,LinearMap.sum_apply,map_sum]
    exact pairedReplace A u v
  have gen' (u : Fin k → V n) :
      wedgeToDual n k ⁅A,wed u⁆ b + wedgeToDual n k (wed u) ⁅A,b⁆ = 0 := by
    have hb : b ∈ Submodule.span ℂ (Set.range (wed (n := n) (k := k))) := by rw [wedSpan]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨v,rfl⟩ := hx; exact gen u v
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add,map_add,map_add,add_add_add_comm,hx,hy,add_zero]
    | smul r x _ hx => rw [lie_smul,map_smul,map_smul,← smul_add,hx,smul_zero]
  have ha : a ∈ Submodule.span ℂ (Set.range (wed (n := n) (k := k))) := by rw [wedSpan]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨u,rfl⟩ := hx; exact gen' u
  | zero => simp
  | add x y _ _ hx hy =>
    rw [lie_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,add_add_add_comm,hx,hy,add_zero]
  | smul r x _ hx =>
    rw [lie_smul,map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,← smul_add,hx,smul_zero]

lemma memKer {t : T n} :
    t ∈ spinKernel n ↔ ∀ x ∈ low n (n-1), spinPairing n t x = 0 := by
  unfold spinKernel
  rw [filtEq,Submodule.mem_iInf]
  constructor
  · intro h x hx
    exact h ⟨x,hx⟩
  · intro h x
    exact h x.val x.property

lemma lowLie (A : g n) {x : C n} (hx : x ∈ low n k) : ⁅A,x⁆ ∈ low n k := by
  unfold low at hx
  refine Submodule.iSup_induction _ (motive := fun z => ⁅A,z⁆ ∈ low n k) hx ?_ ?_ ?_
  · intro j y hy
    exact lo j.property (gradeLie A hy)
  · rw [lie_zero]; exact Submodule.zero_mem _
  · intro a b ha hb
    rw [lie_add]; exact Submodule.add_mem _ ha hb

def kerRep (n : ℕ) : LieSubmodule ℂ (g n) (T n) where
  toSubmodule := spinKernel n
  lie_mem {A t} ht := by
    apply memKer.mpr
    intro x hx
    have he := pairLie A t x
    rwa [memKer.mp ht _ (lowLie A hx),add_zero] at he

def inc (n k : ℕ) : Wd n k →ₗ[ℂ] C n :=
  (F n).symm.toLinearMap.comp (wedgeRep n k).toSubmodule.subtype

lemma incGrade (y : Wd n k) : inc n k y ∈ cliffSub n k := ⟨y.val,y.property,rfl⟩

lemma incInj (n k : ℕ) : Function.Injective (inc n k) := by
  intro a b h
  exact Subtype.ext ((F n).symm.injective h)

lemma incSurj {x : C n} (hx : x ∈ cliffSub n k) : ∃ y, inc n k y = x := by
  exact ⟨⟨F n x,memGrade.mp hx⟩,(F n).symm_apply_apply x⟩

lemma incLie (A : g n) (y : Wd n k) : inc n k ⁅A,y⁆ = ⁅A,inc n k y⁆ := symmLie A y.val

lemma gradeLowDisjoint (n k : ℕ) : Disjoint (cliffSub n k) (low n k) := by
  have hi : iSupIndep (cliffSub n) := by
    have ht : Function.Injective (fun j : ℕ => (j : ℂ)) := Nat.cast_injective
    exact ((deg n).eigenspaces_iSupIndep.comp ht).mono
      (fun j y hy => End.mem_eigenspace_iff.mpr (gradeDeg hy))
  have hd := hi.disjoint_biSup (x := k) (y := {i : ℕ | i < k}) (by simp)
  exact hd.mono_right (iSup_le fun i => le_iSup₂_of_le i.val i.property le_rfl)

-- Pass to the quotient by lower grades. The grade k inclusion stays injective,
-- so each functional extends to one that vanishes on every lower grade.
lemma extending (f : Dual ℂ (Wd n k)) :
    ∃ l : Dual ℂ (C n), (∀ y, l (inc n k y) = f y) ∧ (∀ x ∈ low n k, l x = 0) := by
  let p := (low n k).mkQ
  let i := p.comp (inc n k)
  have hp (x : C n) : p x = 0 ↔ x ∈ low n k := Submodule.Quotient.mk_eq_zero _
  have hi : Function.Injective i := by
    apply injOfZero
    intro y hy
    have he := Submodule.disjoint_def.mp (gradeLowDisjoint n k) _ (incGrade y) ((hp _).mp hy)
    apply incInj n k
    rw [he,map_zero]
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨f.comp (r.comp p), ?_, ?_⟩
  · intro y
    exact congrArg f (LinearMap.congr_fun hr y)
  · intro x hx
    rw [LinearMap.comp_apply,LinearMap.comp_apply,(hp x).mpr hx,map_zero,map_zero]

def restrictPair (n : ℕ) : ↥(kerRep n) →ₗ[ℂ] Dual ℂ (Wd n (n-1)) :=
  (inc n (n-1)).dualMap.comp ((spinPairing n).comp (kerRep n).toSubmodule.subtype)

lemma restrictVal (t : ↥(kerRep n)) (y : Wd n (n-1)) :
    restrictPair n t y = spinPairing n t.val (inc n (n-1) y) := rfl

lemma restrictInj (hn : 1 ≤ n) : Function.Injective (restrictPair n) := by
  apply injOfZero
  intro t h
  apply Subtype.ext
  apply leftND hn
  intro x hx
  unfold matchedClifford at hx
  refine Submodule.iSup_induction _ (motive := fun z => spinPairing n t.val z = 0) hx ?_
    (by rw [map_zero]) (by intro a b ha hb; rw [map_add,ha,hb,add_zero])
  intro j z hz
  have hj := j.property.1
  by_cases he : j.val = n-1
  · rw [he] at hz
    obtain ⟨y,rfl⟩ := incSurj hz
    exact LinearMap.congr_fun h y
  · exact memKer.mp t.property z (lo (show j.val < n-1 by omega) hz)

lemma restrictSurj (hn : 1 ≤ n) : Function.Surjective (restrictPair n) := by
  intro f
  obtain ⟨l,hl,hlow⟩ := extending f
  obtain ⟨t,ht⟩ := (pairingBij hn).2 (l.comp (matchedRep n).toSubmodule.subtype)
  have he (x : C n) (hx : x ∈ matchedClifford n) : spinPairing n t x = l x :=
    LinearMap.congr_fun ht ⟨x,hx⟩
  have hk : t ∈ spinKernel n := by
    apply memKer.mpr
    intro x hx
    unfold low at hx
    refine Submodule.iSup_induction _ (motive := fun z => spinPairing n t z = 0) hx ?_
      (by rw [map_zero]) (by intro a b ha hb; rw [map_add,ha,hb,add_zero])
    intro j z hz
    have hj := j.property
    by_cases hp : j.val % 2 = (n-1) % 2
    · rw [he z (inMatch (by omega) hp hz)]
      exact hlow z (lo hj hz)
    · exact unmatched hn t hz hp
  refine ⟨⟨t,hk⟩, ?_⟩
  apply LinearMap.ext
  intro y
  exact (he _ (inMatch (show n-1 < n by omega) rfl (incGrade y))).trans (hl y)

def kerLin (hn : 1 ≤ n) : ↥(kerRep n) ≃ₗ[ℂ] Wd n (n-1) :=
  (LinearEquiv.ofBijective (restrictPair n) ⟨restrictInj hn,restrictSurj hn⟩).trans
    (LinearEquiv.ofBijective _ (wedgeBij n (n-1))).symm

lemma kerVal (hn : 1 ≤ n) (t : ↥(kerRep n)) (y : Wd n (n-1)) :
    wedgeToDual n (n-1) (kerLin hn t) y = spinPairing n t.val (inc n (n-1) y) := by
  let w := LinearEquiv.ofBijective _ (wedgeBij n (n-1))
  exact LinearMap.congr_fun (w.apply_symm_apply (restrictPair n t)) y

def kerIso (hn : 1 ≤ n) : ↥(kerRep n) ≃ₗ⁅ℂ,g n⁆ Wd n (n-1) :=
  upgrade (kerLin hn) (by
    intro A t
    apply (wedgeBij n (n-1)).1
    apply LinearMap.ext
    intro y
    have hw := wedgeLie A (kerLin hn t) y
    rw [kerVal,incLie] at hw
    rw [kerVal]
    exact (eq_neg_of_add_eq_zero_left (pairLie A t.val (inc n (n-1) y))).trans
      (eq_neg_of_add_eq_zero_left hw).symm)

end Spin
open Spin

theorem OMA.solution : type_of% @OMA.S_mo_245760.main := by
  intro n hn
  refine ⟨actBij n, evenOdd_isCompl _, invariant, formND, pairLie, equivLie,
    ⟨kerRep n, rfl, kerIso hn, fun t y => kerVal hn t y⟩,
    ⟨matchedRep n, rfl, matchIso hn, fun _ _ => rfl⟩,
    fun k => ⟨gradeRep n k, rfl, ⟨gradeEquiv n k⟩⟩⟩
