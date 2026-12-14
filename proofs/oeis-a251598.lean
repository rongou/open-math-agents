import OMAStatements.S_oeis_a251598
import Mathlib

namespace Sp8WeinerProof
open PowerSeries
open scoped BigOperators Matrix

abbrev Idx := Fin 4 ⊕ Fin 4
abbrev TSpace (m : ℕ) := (Fin m → Idx) → ℂ
abbrev Wt := Fin 4 → ℤ

/-! ### Part 1: Tensor Power Equivalence with `TSpace m` -/

noncomputable def toTSpaceMulti (m : ℕ) :
    MultilinearMap ℂ (fun _ : Fin m => OMA.S_oeis_a251598.V) (TSpace m) where
  toFun v f := ∏ r : Fin m, v r (f r)
  map_update_add' := by
    intro dec v i x y
    cases Subsingleton.elim dec inferInstance
    funext f
    simp only [Pi.add_apply]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hcongr : ∀ z : OMA.S_oeis_a251598.V,
        ∏ r ∈ Finset.univ.erase i, Function.update v i z r (f r) =
          ∏ r ∈ Finset.univ.erase i, v r (f r) := by
      intro z
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hcongr (x + y), hcongr x, hcongr y, Pi.add_apply, mul_add]
  map_update_smul' := by
    intro dec v i c x
    cases Subsingleton.elim dec inferInstance
    funext f
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hcongr : ∀ z : OMA.S_oeis_a251598.V,
        ∏ r ∈ Finset.univ.erase i, Function.update v i z r (f r) =
          ∏ r ∈ Finset.univ.erase i, v r (f r) := by
      intro z
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hcongr (c • x), hcongr x, Pi.smul_apply, smul_eq_mul]
    ring

noncomputable def toTSpace (m : ℕ) :
    (PiTensorProduct ℂ fun _ : Fin m => OMA.S_oeis_a251598.V) →ₗ[ℂ] TSpace m :=
  PiTensorProduct.lift (toTSpaceMulti m)

noncomputable def basisVec (c : Idx) : OMA.S_oeis_a251598.V := Pi.single c 1

noncomputable def fromTSpace (m : ℕ) :
    TSpace m →ₗ[ℂ] (PiTensorProduct ℂ fun _ : Fin m => OMA.S_oeis_a251598.V) where
  toFun F := ∑ f : Fin m → Idx, F f • (PiTensorProduct.tprod ℂ) (fun r => basisVec (f r))
  map_add' F G := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

lemma toTSpace_fromTSpace (m : ℕ) (F : TSpace m) : toTSpace m (fromTSpace m F) = F := by
  funext g
  simp only [fromTSpace, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    toTSpace, PiTensorProduct.lift.tprod, toTSpaceMulti, MultilinearMap.coe_mk,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hprod : ∀ f : Fin m → Idx,
      (∏ r : Fin m, basisVec (f r) (g r)) = if g = f then 1 else 0 := by
    intro f
    by_cases hgf : g = f
    · subst hgf; rw [if_pos rfl]; refine Finset.prod_eq_one fun r _ => ?_; simp [basisVec]
    · rw [if_neg hgf]
      have hex : ∃ r : Fin m, g r ≠ f r := by
        by_contra h; push Not at h; exact hgf (funext h)
      obtain ⟨r₀, hr₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      simp [basisVec, Pi.single_eq_of_ne hr₀]
  simp only [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma fromTSpace_toTSpace (m : ℕ) (x : PiTensorProduct ℂ fun _ : Fin m => OMA.S_oeis_a251598.V) :
    fromTSpace m (toTSpace m x) = x := by
  refine PiTensorProduct.induction_on' x ?_ ?_
  · intro c v
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, map_smul,
      toTSpace, PiTensorProduct.lift.tprod]
    congr 1
    have hv : v = fun r => ∑ a : Idx, v r a • basisVec a := by
      funext r c₀; simp [basisVec, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, MultilinearMap.map_sum_finset]
    simp only [fromTSpace, toTSpaceMulti, MultilinearMap.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ]
  · intro x y hx hy; rw [map_add, map_add, hx, hy]

noncomputable def tspaceEquiv (m : ℕ) :
    (PiTensorProduct ℂ fun _ : Fin m => OMA.S_oeis_a251598.V) ≃ₗ[ℂ] TSpace m where
  toLinearMap := toTSpace m
  invFun := fromTSpace m
  left_inv := fromTSpace_toTSpace m
  right_inv := toTSpace_fromTSpace m

noncomputable def matAct (m : ℕ) (A : Matrix Idx Idx ℂ) : Module.End ℂ (TSpace m) where
  toFun F f := ∑ g : Fin m → Idx, (∏ r : Fin m, A (f r) (g r)) * F g
  map_add' F G := by funext f; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring

lemma toTSpace_act (m : ℕ) (A : Matrix Idx Idx ℂ)
    (x : PiTensorProduct ℂ fun _ : Fin m => OMA.S_oeis_a251598.V) :
    toTSpace m (OMA.S_oeis_a251598.act m A x) = matAct m A (toTSpace m x) := by
  refine PiTensorProduct.induction_on' x ?_ ?_
  · intro c v
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, map_smul, map_smul, map_smul]
    congr 1
    unfold OMA.S_oeis_a251598.act toTSpace
    rw [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
    funext f
    simp only [toTSpaceMulti, MultilinearMap.coe_mk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      matAct, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
  · intro x y hx hy; rw [map_add, map_add, map_add, map_add, hx, hy]

noncomputable def matInvariants (m : ℕ) : Submodule ℂ (TSpace m) :=
  ⨅ A ∈ Matrix.symplecticGroup (Fin 4) ℂ, LinearMap.eqLocus (matAct m A) LinearMap.id

lemma map_invariants_eq (m : ℕ) :
    Submodule.map (tspaceEquiv m).toLinearMap (OMA.S_oeis_a251598.invariants m) = matInvariants m := by
  ext F
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, OMA.S_oeis_a251598.invariants, matInvariants,
    Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩ A hA
    change matAct m A (toTSpace m x) = toTSpace m x
    rw [← toTSpace_act, hx A hA]
  · intro hF
    refine ⟨(tspaceEquiv m).symm F, ?_, (tspaceEquiv m).apply_symm_apply F⟩
    intro A hA
    apply (tspaceEquiv m).injective
    change toTSpace m (OMA.S_oeis_a251598.act m A ((tspaceEquiv m).symm F)) =
      toTSpace m ((tspaceEquiv m).symm F)
    rw [toTSpace_act]
    change matAct m A (tspaceEquiv m ((tspaceEquiv m).symm F)) = tspaceEquiv m ((tspaceEquiv m).symm F)
    rw [(tspaceEquiv m).apply_symm_apply, hF A hA]

lemma finrank_invariants_eq (m : ℕ) :
    Module.finrank ℂ (OMA.S_oeis_a251598.invariants m) = Module.finrank ℂ (matInvariants m) := by
  rw [← map_invariants_eq, LinearEquiv.finrank_map_eq]

lemma matAct_mul (m : ℕ) (A B : Matrix Idx Idx ℂ) :
    matAct m (A * B) = matAct m A * matAct m B := by
  refine LinearMap.ext fun F => funext fun f => ?_
  simp only [matAct, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
    Matrix.mul_apply, Finset.mul_sum]
  have h1 : ∀ h : Fin m → Idx,
      (∏ r : Fin m, ∑ b : Idx, A (f r) b * B b (h r)) * F h =
        ∑ g : Fin m → Idx, (∏ r : Fin m, A (f r) (g r)) * ((∏ r : Fin m, B (g r) (h r)) * F h) := by
    intro h
    rw [Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  simp_rw [h1]; rw [Finset.sum_comm]

/-! ### Part 2: `sp(8)` Integer Basis, Nilpotent Exponential, and 4-Stage Symplectic Elimination -/

def upperPairs : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

abbrev PosRootIdx := Fin 6 ⊕ Fin 6 ⊕ Fin 4
abbrev RootIdx := PosRootIdx ⊕ PosRootIdx
abbrev SpBasisIdx := Fin 4 ⊕ RootIdx

def eMatZ (p q : Idx) : Matrix Idx Idx ℤ :=
  Matrix.of fun a b => if a = p ∧ b = q then 1 else 0

def cartanZ (i : Fin 4) : Matrix Idx Idx ℤ :=
  eMatZ (Sum.inl i) (Sum.inl i) - eMatZ (Sum.inr i) (Sum.inr i)

def diffRootZ (i j : Fin 4) : Matrix Idx Idx ℤ :=
  eMatZ (Sum.inl i) (Sum.inl j) - eMatZ (Sum.inr j) (Sum.inr i)

def sumPosZ (i j : Fin 4) : Matrix Idx Idx ℤ :=
  eMatZ (Sum.inl i) (Sum.inr j) + eMatZ (Sum.inl j) (Sum.inr i)

def sumNegZ (i j : Fin 4) : Matrix Idx Idx ℤ :=
  eMatZ (Sum.inr i) (Sum.inl j) + eMatZ (Sum.inr j) (Sum.inl i)

def longPosZ (i : Fin 4) : Matrix Idx Idx ℤ := eMatZ (Sum.inl i) (Sum.inr i)
def longNegZ (i : Fin 4) : Matrix Idx Idx ℤ := eMatZ (Sum.inr i) (Sum.inl i)

def posRootZ : PosRootIdx → Matrix Idx Idx ℤ
  | Sum.inl p => diffRootZ (upperPairs p).1 (upperPairs p).2
  | Sum.inr (Sum.inl p) => sumPosZ (upperPairs p).1 (upperPairs p).2
  | Sum.inr (Sum.inr i) => longPosZ i

def negRootZ (r : PosRootIdx) : Matrix Idx Idx ℤ := (posRootZ r).transpose

def rootZ : RootIdx → Matrix Idx Idx ℤ
  | Sum.inl r => posRootZ r
  | Sum.inr r => negRootZ r

def spBasisZ : SpBasisIdx → Matrix Idx Idx ℤ
  | Sum.inl i => cartanZ i
  | Sum.inr k => rootZ k

def spTranspose : SpBasisIdx → SpBasisIdx
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl r) => Sum.inr (Sum.inr r)
  | Sum.inr (Sum.inr r) => Sum.inr (Sum.inl r)

lemma spBasisZ_transpose : ∀ s : SpBasisIdx, (spBasisZ s).transpose = spBasisZ (spTranspose s) := by
  decide

noncomputable def toMatC : Matrix Idx Idx ℤ →+* Matrix Idx Idx ℂ :=
  RingHom.mapMatrix (Int.castRingHom ℂ)

lemma toMatC_zsmul (c : ℤ) (M : Matrix Idx Idx ℤ) : toMatC (c • M) = (c : ℂ) • toMatC M := by
  ext a b; simp only [toMatC, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
  change ((c * M a b : ℤ) : ℂ) = (c : ℂ) * (M a b : ℂ); push_cast; rfl

lemma toMatC_J : toMatC (Matrix.J (Fin 4) ℤ) = Matrix.J (Fin 4) ℂ := by
  ext a b
  cases a with
  | inl i => cases b with
    | inl j => simp [toMatC, Matrix.J]
    | inr j => by_cases h : i = j <;> simp [toMatC, Matrix.J, h]
  | inr i => cases b with
    | inl j => by_cases h : i = j <;> simp [toMatC, Matrix.J, h]
    | inr j => simp [toMatC, Matrix.J]

lemma toMatC_transpose (M : Matrix Idx Idx ℤ) : (toMatC M).transpose = toMatC M.transpose := by
  ext a b; rfl

lemma rootZ_sq_zero : ∀ k : RootIdx, rootZ k * rootZ k = 0 := by decide
lemma spBasisZ_symplectic :
    ∀ s : SpBasisIdx,
      spBasisZ s * Matrix.J (Fin 4) ℤ + Matrix.J (Fin 4) ℤ * (spBasisZ s).transpose = 0 := by decide
lemma spBasisZ_symplectic_left :
    ∀ s : SpBasisIdx,
      Matrix.J (Fin 4) ℤ * spBasisZ s + (spBasisZ s).transpose * Matrix.J (Fin 4) ℤ = 0 := by decide
lemma cartan_eq_comm_long :
    ∀ i : Fin 4, cartanZ i = longPosZ i * longNegZ i - longNegZ i * longPosZ i := by decide
lemma J_mul_J_Z : Matrix.J (Fin 4) ℤ * Matrix.J (Fin 4) ℤ = -1 := by decide

lemma exists_rootZ_diff : ∀ i j : Fin 4, i ≠ j → ∃ r : RootIdx, rootZ r = diffRootZ i j := by decide
lemma exists_rootZ_sumPos : ∀ i j : Fin 4, i ≠ j → ∃ r : RootIdx, rootZ r = sumPosZ i j := by decide
lemma exists_rootZ_sumNeg : ∀ i j : Fin 4, i ≠ j → ∃ r : RootIdx, rootZ r = sumNegZ i j := by decide
lemma exists_rootZ_longPos : ∀ i : Fin 4, ∃ r : RootIdx, rootZ r = longPosZ i := by decide
lemma exists_rootZ_longNeg : ∀ i : Fin 4, ∃ r : RootIdx, rootZ r = longNegZ i := by decide

noncomputable def eMatC (p q : Idx) : Matrix Idx Idx ℂ := toMatC (eMatZ p q)
noncomputable def posRootC (r : PosRootIdx) : Matrix Idx Idx ℂ := toMatC (posRootZ r)
noncomputable def negRootC (r : PosRootIdx) : Matrix Idx Idx ℂ := toMatC (negRootZ r)
noncomputable def rootC (k : RootIdx) : Matrix Idx Idx ℂ := toMatC (rootZ k)
noncomputable def spBasisC (s : SpBasisIdx) : Matrix Idx Idx ℂ := toMatC (spBasisZ s)
noncomputable def cartanC (i : Fin 4) : Matrix Idx Idx ℂ := toMatC (cartanZ i)
noncomputable def diffRootC (i j : Fin 4) : Matrix Idx Idx ℂ := toMatC (diffRootZ i j)
noncomputable def sumPosC (i j : Fin 4) : Matrix Idx Idx ℂ := toMatC (sumPosZ i j)
noncomputable def sumNegC (i j : Fin 4) : Matrix Idx Idx ℂ := toMatC (sumNegZ i j)
noncomputable def longPosC (i : Fin 4) : Matrix Idx Idx ℂ := toMatC (longPosZ i)
noncomputable def longNegC (i : Fin 4) : Matrix Idx Idx ℂ := toMatC (longNegZ i)

lemma eMatC_mul_apply (u v : Idx) (B : Matrix Idx Idx ℂ) (p q : Idx) :
    (eMatC u v * B) p q = if p = u then B v q else 0 := by
  simp only [eMatC, toMatC, RingHom.mapMatrix_apply, Matrix.map_apply, eMatZ, Matrix.of_apply,
    Matrix.mul_apply]
  have h : ∀ s : Idx, ((Int.castRingHom ℂ) (if p = u ∧ s = v then 1 else 0)) * B s q =
      if s = v then (if p = u then B v q else 0) else 0 := by
    intro s; by_cases hs : s = v <;> by_cases hp : p = u <;> simp [hs, hp]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]

lemma diffRootC_eq (i j : Fin 4) : diffRootC i j = eMatC (Sum.inl i) (Sum.inl j) - eMatC (Sum.inr j) (Sum.inr i) :=
  map_sub toMatC _ _
lemma sumPosC_eq (i j : Fin 4) : sumPosC i j = eMatC (Sum.inl i) (Sum.inr j) + eMatC (Sum.inl j) (Sum.inr i) :=
  map_add toMatC _ _
lemma sumNegC_eq (i j : Fin 4) : sumNegC i j = eMatC (Sum.inr i) (Sum.inl j) + eMatC (Sum.inr j) (Sum.inl i) :=
  map_add toMatC _ _
lemma longPosC_eq (i : Fin 4) : longPosC i = eMatC (Sum.inl i) (Sum.inr i) := rfl
lemma longNegC_eq (i : Fin 4) : longNegC i = eMatC (Sum.inr i) (Sum.inl i) := rfl

lemma J_mul_J_C : Matrix.J (Fin 4) ℂ * Matrix.J (Fin 4) ℂ = -1 := by
  have h := congrArg toMatC J_mul_J_Z
  simpa [map_mul, map_neg, map_one, toMatC_J] using h

lemma rootC_sq_zero (k : RootIdx) : rootC k * rootC k = 0 := by
  unfold rootC; rw [← map_mul, rootZ_sq_zero k, map_zero]

lemma transvection_mem_symplectic (k : RootIdx) (t : ℂ) :
    (1 + t • rootC k) ∈ Matrix.symplecticGroup (Fin 4) ℂ := by
  change (1 + t • rootC k) * Matrix.J (Fin 4) ℂ * (1 + t • rootC k).transpose = Matrix.J (Fin 4) ℂ
  have hsymp : rootC k * Matrix.J (Fin 4) ℂ + Matrix.J (Fin 4) ℂ * (rootC k).transpose = 0 := by
    have hz := congrArg toMatC (spBasisZ_symplectic (Sum.inr k))
    simp only [spBasisZ, map_add, map_mul, map_zero, toMatC_J, ← toMatC_transpose] at hz
    exact hz
  have hsq := rootC_sq_zero k
  have hJ : rootC k * Matrix.J (Fin 4) ℂ * (rootC k).transpose = 0 := by
    have h1 : Matrix.J (Fin 4) ℂ * (rootC k).transpose = -(rootC k * Matrix.J (Fin 4) ℂ) :=
      eq_neg_of_add_eq_zero_right hsymp
    calc rootC k * Matrix.J (Fin 4) ℂ * (rootC k).transpose
        = rootC k * (Matrix.J (Fin 4) ℂ * (rootC k).transpose) := by rw [Matrix.mul_assoc]
      _ = -(rootC k * (rootC k * Matrix.J (Fin 4) ℂ)) := by rw [h1, Matrix.mul_neg]
      _ = -((rootC k * rootC k) * Matrix.J (Fin 4) ℂ) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hsq, Matrix.zero_mul, neg_zero]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  calc (1 + t • rootC k) * Matrix.J (Fin 4) ℂ * (1 + t • (rootC k).transpose)
      = Matrix.J (Fin 4) ℂ + t • (rootC k * Matrix.J (Fin 4) ℂ + Matrix.J (Fin 4) ℂ * (rootC k).transpose) +
        (t * t) • (rootC k * Matrix.J (Fin 4) ℂ * (rootC k).transpose) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
          abel
    _ = Matrix.J (Fin 4) ℂ := by rw [hsymp, hJ, smul_zero, smul_zero, add_zero, add_zero]

lemma transvection_mul_neg (k : RootIdx) (t : ℂ) :
    (1 - t • rootC k) * (1 + t • rootC k) = 1 := by
  ext p q
  have h0 : (rootC k * rootC k) p q = 0 := by rw [rootC_sq_zero]; rfl
  have hexp : ((1 - t • rootC k) * (1 + t • rootC k)) p q =
      (1 : Matrix Idx Idx ℂ) p q - (t * t) * (rootC k * rootC k) p q := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, h0, mul_zero, sub_zero]

noncomputable def slotAct (m : ℕ) (r : Fin m) (X : Matrix Idx Idx ℂ) : Module.End ℂ (TSpace m) where
  toFun F f := ∑ b : Idx, X (f r) b * F (Function.update f r b)
  map_add' F G := by funext f; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

noncomputable def lieAct (m : ℕ) (X : Matrix Idx Idx ℂ) : Module.End ℂ (TSpace m) :=
  ∑ r : Fin m, slotAct m r X

lemma slotAct_zero (m : ℕ) (r : Fin m) : slotAct m r 0 = 0 := by
  refine LinearMap.ext fun F => funext fun f => ?_; simp [slotAct]

lemma slotAct_one (m : ℕ) (r : Fin m) : slotAct m r 1 = 1 := by
  refine LinearMap.ext fun F => funext fun f => ?_
  simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, Matrix.one_apply]
  have h : ∀ b : Idx, (if f r = b then (1 : ℂ) else 0) * F (Function.update f r b) =
      if b = f r then F f else 0 := by
    intro b; by_cases hb : b = f r
    · subst hb; simp
    · rw [if_neg (Ne.symm hb), if_neg hb, zero_mul]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]

lemma slotAct_add (m : ℕ) (r : Fin m) (X Y : Matrix Idx Idx ℂ) :
    slotAct m r (X + Y) = slotAct m r X + slotAct m r Y := by
  refine LinearMap.ext fun F => funext fun f => ?_; simp [slotAct, add_mul, Finset.sum_add_distrib]

lemma slotAct_sub (m : ℕ) (r : Fin m) (X Y : Matrix Idx Idx ℂ) :
    slotAct m r (X - Y) = slotAct m r X - slotAct m r Y := by
  refine LinearMap.ext fun F => funext fun f => ?_; simp [slotAct, sub_mul, Finset.sum_sub_distrib]

lemma slotAct_smul (m : ℕ) (r : Fin m) (c : ℂ) (X : Matrix Idx Idx ℂ) :
    slotAct m r (c • X) = c • slotAct m r X := by
  refine LinearMap.ext fun F => funext fun f => ?_
  simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma slotAct_mul (m : ℕ) (r : Fin m) (X Y : Matrix Idx Idx ℂ) :
    slotAct m r (X * Y) = slotAct m r X * slotAct m r Y := by
  refine LinearMap.ext fun F => funext fun f => ?_
  simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Function.update_self, Function.update_idem]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring

lemma slotAct_comm (m : ℕ) {r s : Fin m} (hne : r ≠ s) (X Y : Matrix Idx Idx ℂ) :
    Commute (slotAct m r X) (slotAct m s Y) := by
  refine LinearMap.ext fun F => funext fun f => ?_
  change ((slotAct m r X) ((slotAct m s Y) F)) f = ((slotAct m s Y) ((slotAct m r X) F)) f
  simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, Function.update_of_ne hne, Function.update_of_ne hne.symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_comm hne]; ring

lemma lieAct_add (m : ℕ) (X Y : Matrix Idx Idx ℂ) : lieAct m (X + Y) = lieAct m X + lieAct m Y := by
  refine LinearMap.ext fun F => funext fun f => by simp [lieAct, slotAct, add_mul, Finset.sum_add_distrib]

lemma lieAct_sub (m : ℕ) (X Y : Matrix Idx Idx ℂ) : lieAct m (X - Y) = lieAct m X - lieAct m Y := by
  refine LinearMap.ext fun F => funext fun f => by simp [lieAct, slotAct, sub_mul, Finset.sum_sub_distrib]

lemma lieAct_smul (m : ℕ) (c : ℂ) (X : Matrix Idx Idx ℂ) : lieAct m (c • X) = c • lieAct m X := by
  refine LinearMap.ext fun F => funext fun f => ?_
  have hsum : ∀ (S : Finset (Fin m)) (H : Fin m → TSpace m), (∑ r ∈ S, H r) f = ∑ r ∈ S, H r f := by
    intro S H; induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih => rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]
  unfold lieAct
  rw [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, hsum, hsum,
      smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma lieAct_finset_sum {ι : Type*} (m : ℕ) (S : Finset ι) (g : ι → Matrix Idx Idx ℂ) :
    lieAct m (∑ i ∈ S, g i) = ∑ i ∈ S, lieAct m (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => refine LinearMap.ext fun F => funext fun f => by simp [lieAct, slotAct]
  | @insert a S ha ih => rw [Finset.sum_insert ha, lieAct_add, ih, Finset.sum_insert ha]

lemma lieAct_bracket (m : ℕ) (X Y : Matrix Idx Idx ℂ) :
    lieAct m (X * Y - Y * X) = lieAct m X * lieAct m Y - lieAct m Y * lieAct m X := by
  have h1 : lieAct m X * lieAct m Y = ∑ r : Fin m, ∑ s : Fin m, slotAct m r X * slotAct m s Y := by
    unfold lieAct; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  have h2 : lieAct m Y * lieAct m X = ∑ r : Fin m, ∑ s : Fin m, slotAct m s Y * slotAct m r X := by
    unfold lieAct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  unfold lieAct
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hoff : ∑ s ∈ Finset.univ.erase r,
      (slotAct m r X * slotAct m s Y - slotAct m s Y * slotAct m r X) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hne : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    rw [(slotAct_comm m hne X Y).eq, sub_self]
  rw [hoff, add_zero, slotAct_sub, slotAct_mul, slotAct_mul]

lemma list_prod_slotAct_aux (m : ℕ) (A : Matrix Idx Idx ℂ) :
    ∀ (L : List (Fin m)) (_ : L.Nodup) (F : TSpace m) (f : Fin m → Idx),
      (((L.map fun r => slotAct m r A).prod) F) f =
        ∑ g ∈ Fintype.piFinset (fun r : Fin m => if r ∈ L then Finset.univ else {f r}),
          (∏ r ∈ L.toFinset, A (f r) (g r)) * F g := by
  intro L hnodup
  induction L with
  | nil =>
    intro F f
    simp only [List.map_nil, List.prod_nil, Module.End.one_apply, List.not_mem_nil, if_false,
      List.toFinset_nil, Finset.prod_empty, one_mul]
    have huniq : Fintype.piFinset (fun r : Fin m => ({f r} : Finset Idx)) = {f} := by
      ext g; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h r => by rw [h]⟩
    rw [huniq, Finset.sum_singleton]
  | cons a L ih =>
    obtain ⟨ha, hnodL⟩ := List.nodup_cons.mp hnodup
    intro F f
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    change ∑ b : Idx, A (f a) b * (((L.map fun r => slotAct m r A).prod) F (Function.update f a b)) = _
    rw [Finset.sum_congr rfl fun b _ => congrArg (fun z => A (f a) b * z) (ih hnodL F (Function.update f a b))]
    simp only [Finset.mul_sum]
    let S (b : Idx) := Fintype.piFinset (fun r : Fin m => if r ∈ L then Finset.univ else {Function.update f a b r})
    have hLHS : (∑ b : Idx, ∑ g ∈ S b,
        A (f a) b * ((∏ r ∈ L.toFinset, A (Function.update f a b r) (g r)) * F g)) =
        ∑ p ∈ (Finset.univ.sigma fun b : Idx => (S b).attach),
          A (f a) p.1 * ((∏ r ∈ L.toFinset, A (Function.update f a p.1 r) (p.2.1 r)) * F p.2.1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_attach (S b)]
    rw [hLHS]
    refine Finset.sum_nbij (fun (p : Σ b : Idx, {g // g ∈ S b}) => p.2.1) ?_ ?_ ?_ ?_
    · rintro ⟨b, g, hg⟩ _
      rw [Fintype.mem_piFinset] at hg ⊢
      intro r
      by_cases hr : r ∈ a :: L
      · simp [hr]
      · have hra : r ≠ a := fun h => hr (by simp [h])
        have hrL : r ∉ L := fun h => hr (List.mem_cons_of_mem a h)
        have hgr := hg r
        simp only [hrL, if_false, Function.update_of_ne hra] at hgr
        simp only [hr, if_false]; exact hgr
    · rintro ⟨b1, g1, hg1⟩ _ ⟨b2, g2, hg2⟩ _ heq
      dsimp at heq; subst heq
      have hb1 : g1 a = b1 := by
        have hmem := (Fintype.mem_piFinset.mp hg1) a
        simp only [ha, if_false, Function.update_self, Finset.mem_singleton] at hmem; exact hmem
      have hb2 : g1 a = b2 := by
        have hmem := (Fintype.mem_piFinset.mp hg2) a
        simp only [ha, if_false, Function.update_self, Finset.mem_singleton] at hmem; exact hmem
      have hb : b1 = b2 := hb1.symm.trans hb2
      subst hb; rfl
    · intro g hg
      have hmemS : g ∈ S (g a) := by
        rw [Fintype.mem_piFinset]
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hg
        intro r
        by_cases hrL : r ∈ L
        · simp [hrL]
        · by_cases hra : r = a
          · subst hra; simp [ha]
          · have hnot : r ∉ a :: L := by simp [hra, hrL]
            have hgr := hg r
            simp only [hnot, if_false] at hgr
            simp only [hrL, if_false, Function.update_of_ne hra]; exact hgr
      exact ⟨⟨g a, ⟨g, hmemS⟩⟩,
        Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩), rfl⟩
    · rintro ⟨b, g, hg⟩ _
      dsimp
      have hga : g a = b := by
        have hmem := (Fintype.mem_piFinset.mp hg) a
        simp only [ha, if_false, Function.update_self, Finset.mem_singleton] at hmem; exact hmem
      have ha_not : a ∉ L.toFinset := by simpa using ha
      rw [List.toFinset_cons, Finset.prod_insert ha_not, hga]
      have hprod : ∏ r ∈ L.toFinset, A (Function.update f a b r) (g r) =
          ∏ r ∈ L.toFinset, A (f r) (g r) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : r ≠ a := fun h => ha_not (h ▸ hr)
        rw [Function.update_of_ne hne]
      rw [hprod]; ring

lemma list_prod_slotAct (m : ℕ) (A : Matrix Idx Idx ℂ) :
    ((List.finRange m).map fun r => slotAct m r A).prod = matAct m A := by
  refine LinearMap.ext fun F => funext fun f => ?_
  rw [list_prod_slotAct_aux m A (List.finRange m) (List.nodup_finRange m)]
  simp only [List.mem_finRange, if_true, Fintype.piFinset_univ, List.toFinset_finRange, matAct,
    LinearMap.coe_mk, AddHom.coe_mk]

lemma matAct_one (m : ℕ) : matAct m 1 = 1 := by
  rw [← list_prod_slotAct]
  simp_rw [slotAct_one]
  induction (List.finRange m) with
  | nil => rfl
  | cons _ rest ih => rw [List.map_cons, List.prod_cons, ih, one_mul]

lemma comm_slotAct_list_sum (m : ℕ) (N : Matrix Idx Idx ℂ) (a : Fin m) :
    ∀ (L : List (Fin m)), a ∉ L →
      Commute (slotAct m a N) ((L.map fun r => slotAct m r N).sum) := by
  intro L ha
  induction L with
  | nil => simp
  | cons b L' ih =>
    have hab : a ≠ b := fun h => ha (by simp [h])
    have ha' : a ∉ L' := fun h => ha (List.mem_cons_of_mem b h)
    simp only [List.map_cons, List.sum_cons]
    exact (slotAct_comm m hab N N).add_right (ih ha')

lemma nilpotent_slot_exp_aux (m : ℕ) (N : Matrix Idx Idx ℂ) (hN : N * N = 0) (t : ℂ) :
    ∀ (L : List (Fin m)), L.Nodup →
      (((L.map fun r => slotAct m r N).sum) ^ (L.length + 1) = 0) ∧
      (((L.map fun r => 1 + t • slotAct m r N).prod) =
        ∑ k ∈ Finset.range (L.length + 1),
          ((t ^ k / (k.factorial : ℂ)) • (((L.map fun r => slotAct m r N).sum) ^ k))) := by
  have hcast : ∀ (n : ℕ) (E : Module.End ℂ (TSpace m)), E * (n : Module.End ℂ (TSpace m)) = (n : ℂ) • E := by
    intro n E
    have hc : (n : Module.End ℂ (TSpace m)) = (n : ℂ) • (1 : Module.End ℂ (TSpace m)) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_one]
    rw [hc, Algebra.mul_smul_comm, mul_one]
  intro L hnodup
  induction L with
  | nil => simp [Finset.range_one]
  | cons a L ih =>
    obtain ⟨ha, hnodL⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hpow_zero, hexp⟩ := ih hnodL
    set Da := slotAct m a N
    set SL := (L.map fun r => slotAct m r N).sum
    have hDa_sq : Da * Da = 0 := by dsimp [Da]; rw [← slotAct_mul, hN, slotAct_zero]
    have hDa_pow : ∀ i : ℕ, 2 ≤ i → Da ^ i = 0 := by
      intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [pow_add, show Da ^ 2 = Da * Da from sq Da, hDa_sq, zero_mul]
    have hcomm : Commute Da SL := comm_slotAct_list_sum m N a L ha
    have hadd_pow : ∀ k : ℕ, 1 ≤ k →
        (Da + SL) ^ k = SL ^ k + (k : ℂ) • (Da * SL ^ (k - 1)) := by
      intro k hk
      rw [hcomm.add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero, Nat.cast_one, mul_one]
      cases k with
      | zero => omega
      | succ k' =>
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, hcast]
        have hc1 : (k' + 1).choose 1 = k' + 1 := Nat.choose_one_right (k' + 1)
        rw [show 0 + 1 = 1 from rfl, pow_one, hc1]
        have hrest : ∑ x ∈ Finset.range k',
            (((k' + 1).choose (x + 1 + 1) : ℕ) : ℂ) • (Da ^ (x + 1 + 1) * SL ^ (k' + 1 - (x + 1 + 1))) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hDa_pow (x + 2) (by omega), zero_mul, smul_zero]
        rw [hrest, zero_add, Nat.cast_add, Nat.cast_one, add_comm]
    have hvan : (Da + SL) ^ (L.length + 2) = 0 := by
      rw [hadd_pow (L.length + 2) (by omega)]
      have hSL2 : SL ^ (L.length + 2) = 0 := by
        rw [show L.length + 2 = (L.length + 1) + 1 by omega, pow_succ, hpow_zero, zero_mul]
      have hsub : L.length + 2 - 1 = L.length + 1 := by omega
      rw [hSL2, hsub, hpow_zero, mul_zero, smul_zero, add_zero]
    refine ⟨?_, ?_⟩
    · simpa [List.map_cons, List.sum_cons, List.length_cons, Da, SL] using hvan
    · simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      change (1 + t • Da) * ((L.map fun r => 1 + t • slotAct m r N).prod) =
        ∑ k ∈ Finset.range (L.length + 1 + 1), ((t ^ k / (k.factorial : ℂ)) • ((Da + SL) ^ k))
      conv_rhs => rw [Finset.sum_range_succ']
      rw [hexp]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
      have hsum_split : ∑ j ∈ Finset.range (L.length + 1),
          ((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • ((Da + SL) ^ (j + 1))) =
          (∑ j ∈ Finset.range (L.length + 1), ((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • (SL ^ (j + 1)))) +
          (t • Da) * ∑ j ∈ Finset.range (L.length + 1), ((t ^ j / (j.factorial : ℂ)) • (SL ^ j)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hadd_pow (j + 1) (by omega), Nat.add_sub_cancel, smul_add,
            smul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        congr 2
        have hfac : ((j + 1).factorial : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
        have hne2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
        rw [pow_succ, hfac]; field_simp
      rw [hsum_split]
      have hfirst : (∑ j ∈ Finset.range (L.length + 1), ((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • (SL ^ (j + 1)))) +
          (1 : Module.End ℂ (TSpace m)) =
          ∑ k ∈ Finset.range (L.length + 1), ((t ^ k / (k.factorial : ℂ)) • (SL ^ k)) := by
        calc (∑ j ∈ Finset.range (L.length + 1), ((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • (SL ^ (j + 1)))) + 1
            = (∑ j ∈ Finset.range L.length, ((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • (SL ^ (j + 1))) +
                ((t ^ (L.length + 1) / ((L.length + 1).factorial : ℂ)) • (SL ^ (L.length + 1)))) + 1 := by
                  rw [Finset.sum_range_succ]
          _ = (∑ j ∈ Finset.range L.length, ((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • (SL ^ (j + 1)))) +
                ((t ^ 0 / ((Nat.factorial 0) : ℂ)) • (SL ^ 0)) := by
                  rw [hpow_zero, smul_zero, add_zero]
                  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
          _ = ∑ k ∈ Finset.range (L.length + 1), ((t ^ k / (k.factorial : ℂ)) • (SL ^ k)) :=
                (Finset.sum_range_succ' (fun k => (t ^ k / (k.factorial : ℂ)) • (SL ^ k)) L.length).symm
      rw [add_mul, one_mul]
      calc (∑ k ∈ Finset.range (L.length + 1), ((t ^ k / (k.factorial : ℂ)) • (SL ^ k))) +
            t • Da * ∑ k ∈ Finset.range (L.length + 1), ((t ^ k / (k.factorial : ℂ)) • (SL ^ k))
          = ((∑ j ∈ Finset.range (L.length + 1), ((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • (SL ^ (j + 1)))) + 1) +
            t • Da * ∑ k ∈ Finset.range (L.length + 1), ((t ^ k / (k.factorial : ℂ)) • (SL ^ k)) := by
              rw [hfirst]
        _ = _ := by abel

lemma matAct_transvection_exp (m : ℕ) (k : RootIdx) (t : ℂ) :
    matAct m (1 + t • rootC k) =
      ∑ d ∈ Finset.range (m + 1), ((t ^ d / (d.factorial : ℂ)) • ((lieAct m (rootC k)) ^ d)) := by
  have hslots : ∀ r : Fin m, 1 + t • slotAct m r (rootC k) = slotAct m r (1 + t • rootC k) := by
    intro r; rw [slotAct_add, slotAct_one, slotAct_smul]
  have hprod := (nilpotent_slot_exp_aux m (rootC k) (rootC_sq_zero k) t (List.finRange m) (List.nodup_finRange m)).2
  simp_rw [hslots] at hprod
  rw [list_prod_slotAct] at hprod
  have hsum : ((List.finRange m).map fun r => slotAct m r (rootC k)).sum = lieAct m (rootC k) := by
    unfold lieAct; rw [← Fin.sum_univ_def]
  simpa [List.length_finRange, hsum] using hprod

noncomputable def lieInvariants (m : ℕ) : Submodule ℂ (TSpace m) :=
  ⨅ s : SpBasisIdx, LinearMap.ker (lieAct m (spBasisC s))

lemma matInvariants_le_lieInvariants (m : ℕ) : matInvariants m ≤ lieInvariants m := by
  intro F hF
  simp only [matInvariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply] at hF
  have hroot : ∀ k : RootIdx, lieAct m (rootC k) F = 0 := by
    intro k
    cases m with
    | zero => funext f; simp [lieAct]
    | succ m' =>
      funext f
      let P : Polynomial ℂ :=
        ∑ d ∈ Finset.range (m' + 1 + 1),
          Polynomial.C (((((lieAct (m' + 1) (rootC k)) ^ d) F) f) / (d.factorial : ℂ)) * Polynomial.X ^ d
      have hP_eval : P = Polynomial.C (F f) := by
        apply Polynomial.funext; intro t
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have htrans := hF (1 + t • rootC k) (transvection_mem_symplectic k t)
        have hf := congrFun (congrArg (fun E : Module.End ℂ (TSpace (m' + 1)) => E F)
          (matAct_transvection_exp (m' + 1) k t)) f
        rw [htrans] at hf
        have hsum_app : ∀ (S : Finset ℕ) (g : ℕ → TSpace (m' + 1)), (∑ d ∈ S, g d) f = ∑ d ∈ S, g d f := by
          intro S g; induction S using Finset.induction_on with
          | empty => rfl
          | @insert a S ha ih => rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]
        rw [LinearMap.sum_apply, hsum_app] at hf
        rw [hf]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) hP_eval
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Polynomial.coeff_C_succ] at hc
      have h1mem : (1 : ℕ) ∈ Finset.range (m' + 1 + 1) := by simp
      rw [Finset.sum_ite_eq (Finset.range (m' + 1 + 1)) 1, if_pos h1mem] at hc
      simpa using hc
  rw [lieInvariants, Submodule.mem_iInf]
  intro s; rw [LinearMap.mem_ker]
  cases s with
  | inr k => exact hroot k
  | inl i =>
    change lieAct m (cartanC i) F = 0
    have hcomm : cartanC i = longPosC i * longNegC i - longNegC i * longPosC i := by
      have hz := congrArg toMatC (cartan_eq_comm_long i)
      simpa [cartanC, longPosC, longNegC, map_sub, map_mul] using hz
    obtain ⟨rP, hrP⟩ := exists_rootZ_longPos i
    obtain ⟨rN, hrN⟩ := exists_rootZ_longNeg i
    have hP : lieAct m (longPosC i) F = 0 := by
      rw [show longPosC i = rootC rP from congrArg toMatC hrP.symm]; exact hroot rP
    have hN : lieAct m (longNegC i) F = 0 := by
      rw [show longNegC i = rootC rN from congrArg toMatC hrN.symm]; exact hroot rN
    rw [hcomm, lieAct_bracket, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        hN, hP, map_zero, map_zero, sub_self]

lemma symplectic_transpose_mul (A : Matrix Idx Idx ℂ) (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) :
    A.transpose * Matrix.J (Fin 4) ℂ * A = Matrix.J (Fin 4) ℂ ∧
    ((-Matrix.J (Fin 4) ℂ * A.transpose * Matrix.J (Fin 4) ℂ) * A = 1) := by
  change A * Matrix.J (Fin 4) ℂ * A.transpose = Matrix.J (Fin 4) ℂ at hA
  set J := Matrix.J (Fin 4) ℂ
  have hJJ : J * J = -1 := J_mul_J_C
  have hright : A * (-J * A.transpose * J) = 1 := by
    calc A * (-J * A.transpose * J)
        = -((A * J * A.transpose) * J) := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(J * J) := by rw [hA]
      _ = 1 := by rw [hJJ, neg_neg]
  have hleft : (-J * A.transpose * J) * A = 1 := mul_eq_one_comm.mp hright
  refine ⟨?_, hleft⟩
  have hmul := congrArg (fun M => J * M) hleft
  have hlhs : J * ((-J * A.transpose * J) * A) = A.transpose * J * A := by
    calc J * ((-J * A.transpose * J) * A)
        = (-(J * J)) * (A.transpose * J * A) := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = A.transpose * J * A := by rw [hJJ, neg_neg, Matrix.one_mul]
  rw [hlhs, Matrix.mul_one] at hmul
  exact hmul

def idxOf : Idx → Fin 4 | Sum.inl i => i | Sum.inr i => i

def FixedBefore (k : ℕ) (A : Matrix Idx Idx ℂ) : Prop :=
  ∀ p q : Idx, ((idxOf p).val < k ∨ (idxOf q).val < k) → A p q = (1 : Matrix Idx Idx ℂ) p q

def SuppFrom (k : ℕ) (N : Matrix Idx Idx ℂ) : Prop :=
  ∀ p q : Idx, ((idxOf p).val < k ∨ (idxOf q).val < k) → N p q = 0

lemma fixedBefore_mul_transvection {k : ℕ} {N A : Matrix Idx Idx ℂ}
    (hN : SuppFrom k N) (hA : FixedBefore k A) (t : ℂ) :
    FixedBefore k ((1 + t • N) * A) := by
  intro p q hpq
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [hA p q hpq]
  have hsum : ∑ s : Idx, N p s * A s q = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases hpq with hp | hq
    · rw [hN p s (Or.inl hp), zero_mul]
    · by_cases hs : (idxOf s).val < k
      · rw [hN p s (Or.inr hs), zero_mul]
      · have hsq : s ≠ q := fun heq => hs (heq ▸ hq)
        rw [hA s q (Or.inr hq), Matrix.one_apply_ne hsq, mul_zero]
  rw [hsum, mul_zero, add_zero]

def FixesAll (A : Matrix Idx Idx ℂ) : Prop :=
  ∀ (m : ℕ) (F : TSpace m), F ∈ lieInvariants m → matAct m A F = F

lemma fixesAll_one : FixesAll 1 := fun m _ _ => by rw [matAct_one]; rfl

lemma fixesAll_transvection (k : RootIdx) (t : ℂ) : FixesAll (1 + t • rootC k) := by
  intro m F hF
  rw [lieInvariants, Submodule.mem_iInf] at hF
  have hk : lieAct m (rootC k) F = 0 := LinearMap.mem_ker.mp (hF (Sum.inr k))
  rw [matAct_transvection_exp, LinearMap.sum_apply, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Module.End.one_apply]
  have hzero : ∑ j ∈ Finset.range m,
      (((t ^ (j + 1) / ((j + 1).factorial : ℂ)) • ((lieAct m (rootC k)) ^ (j + 1))) F) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hpow : ((lieAct m (rootC k)) ^ (j + 1)) F = 0 := by
      rw [pow_succ, Module.End.mul_apply, hk, map_zero]
    rw [LinearMap.smul_apply, hpow, smul_zero]
  rw [hzero, zero_add]

def ValidStep (k : ℕ) (A B : Matrix Idx Idx ℂ) : Prop :=
  B ∈ Matrix.symplecticGroup (Fin 4) ℂ ∧ FixedBefore k B ∧ (FixesAll B → FixesAll A)

lemma validStep_refl {k : ℕ} {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore k A) : ValidStep k A A :=
  ⟨hA, hf, id⟩

lemma validStep_trans {k : ℕ} {A B C : Matrix Idx Idx ℂ}
    (h1 : ValidStep k A B) (h2 : ValidStep k B C) : ValidStep k A C :=
  ⟨h2.1, h2.2.1, fun hC => h1.2.2 (h2.2.2 hC)⟩

lemma validStep_root {k : ℕ} {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore k A)
    (r : RootIdx) (hr : SuppFrom k (rootC r)) (t : ℂ) :
    ValidStep k A ((1 + t • rootC r) * A) := by
  refine ⟨Submonoid.mul_mem _ (transvection_mem_symplectic r t) hA,
    fixedBefore_mul_transvection hr hf t, ?_⟩
  intro hB m F hF
  have hinv : A = (1 - t • rootC r) * ((1 + t • rootC r) * A) := by
    rw [← Matrix.mul_assoc, transvection_mul_neg, Matrix.one_mul]
  have heq : (1 - t • rootC r) = (1 + (-t) • rootC r) := by rw [sub_eq_add_neg, neg_smul]
  rw [hinv, matAct_mul, Module.End.mul_apply, hB m F hF, heq]
  exact fixesAll_transvection r (-t) m F hF

lemma suppFrom_Z_to_C {k : ℕ} {M : Matrix Idx Idx ℤ}
    (h : ∀ p q : Fin 4 ⊕ Fin 4,
      (!(decide ((idxOf p).val < k || (idxOf q).val < k)) || decide (M p q = 0)) = true) :
    SuppFrom k (toMatC M) := by
  intro p q hpq
  change (Int.castRingHom ℂ) (M p q) = 0
  have hb : (decide ((idxOf p).val < k || (idxOf q).val < k)) = true := by
    simp only [decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq]; exact hpq
  have hm := h p q
  rw [hb] at hm
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
  rw [hm, map_zero]

lemma suppZ_diff1 : ∀ (i j : Fin 4), i < j → ∀ p q : Fin 4 ⊕ Fin 4,
    (!(decide ((idxOf p).val < i.val || (idxOf q).val < i.val)) || decide (diffRootZ i j p q = 0)) = true := by decide
lemma suppZ_diff2 : ∀ (i j : Fin 4), i < j → ∀ p q : Fin 4 ⊕ Fin 4,
    (!(decide ((idxOf p).val < i.val || (idxOf q).val < i.val)) || decide (diffRootZ j i p q = 0)) = true := by decide
lemma suppZ_sumPos : ∀ (i j : Fin 4), i < j → ∀ p q : Fin 4 ⊕ Fin 4,
    (!(decide ((idxOf p).val < i.val || (idxOf q).val < i.val)) || decide (sumPosZ i j p q = 0)) = true := by decide
lemma suppZ_sumNeg : ∀ (i j : Fin 4), i < j → ∀ p q : Fin 4 ⊕ Fin 4,
    (!(decide ((idxOf p).val < i.val || (idxOf q).val < i.val)) || decide (sumNegZ i j p q = 0)) = true := by decide
lemma suppZ_longPos : ∀ (i : Fin 4) (p q : Fin 4 ⊕ Fin 4),
    (!(decide ((idxOf p).val < i.val || (idxOf q).val < i.val)) || decide (longPosZ i p q = 0)) = true := by decide
lemma suppZ_longNeg : ∀ (i : Fin 4) (p q : Fin 4 ⊕ Fin 4),
    (!(decide ((idxOf p).val < i.val || (idxOf q).val < i.val)) || decide (longNegZ i p q = 0)) = true := by decide

lemma validStep_diff1 {i j : Fin 4} (hij : i < j) {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore i.val A) (t : ℂ) :
    ValidStep i.val A ((1 + t • diffRootC i j) * A) := by
  obtain ⟨r, hr⟩ := exists_rootZ_diff i j (ne_of_lt hij)
  have heq : diffRootC i j = rootC r := congrArg toMatC hr.symm
  rw [heq]; exact validStep_root hA hf r (heq ▸ suppFrom_Z_to_C (suppZ_diff1 i j hij)) t

lemma validStep_diff2 {i j : Fin 4} (hij : i < j) {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore i.val A) (t : ℂ) :
    ValidStep i.val A ((1 + t • diffRootC j i) * A) := by
  obtain ⟨r, hr⟩ := exists_rootZ_diff j i (ne_of_gt hij)
  have heq : diffRootC j i = rootC r := congrArg toMatC hr.symm
  rw [heq]; exact validStep_root hA hf r (heq ▸ suppFrom_Z_to_C (suppZ_diff2 i j hij)) t

lemma validStep_sumPos {i j : Fin 4} (hij : i < j) {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore i.val A) (t : ℂ) :
    ValidStep i.val A ((1 + t • sumPosC i j) * A) := by
  obtain ⟨r, hr⟩ := exists_rootZ_sumPos i j (ne_of_lt hij)
  have heq : sumPosC i j = rootC r := congrArg toMatC hr.symm
  rw [heq]; exact validStep_root hA hf r (heq ▸ suppFrom_Z_to_C (suppZ_sumPos i j hij)) t

lemma validStep_sumNeg {i j : Fin 4} (hij : i < j) {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore i.val A) (t : ℂ) :
    ValidStep i.val A ((1 + t • sumNegC i j) * A) := by
  obtain ⟨r, hr⟩ := exists_rootZ_sumNeg i j (ne_of_lt hij)
  have heq : sumNegC i j = rootC r := congrArg toMatC hr.symm
  rw [heq]; exact validStep_root hA hf r (heq ▸ suppFrom_Z_to_C (suppZ_sumNeg i j hij)) t

lemma validStep_longPos (i : Fin 4) {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore i.val A) (t : ℂ) :
    ValidStep i.val A ((1 + t • longPosC i) * A) := by
  obtain ⟨r, hr⟩ := exists_rootZ_longPos i
  have heq : longPosC i = rootC r := congrArg toMatC hr.symm
  rw [heq]; exact validStep_root hA hf r (heq ▸ suppFrom_Z_to_C (suppZ_longPos i)) t

lemma validStep_longNeg (i : Fin 4) {A : Matrix Idx Idx ℂ}
    (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf : FixedBefore i.val A) (t : ℂ) :
    ValidStep i.val A ((1 + t • longNegC i) * A) := by
  obtain ⟨r, hr⟩ := exists_rootZ_longNeg i
  have heq : longNegC i = rootC r := congrArg toMatC hr.symm
  rw [heq]; exact validStep_root hA hf r (heq ▸ suppFrom_Z_to_C (suppZ_longNeg i)) t

lemma col_one_symplectic_row {B : Matrix Idx Idx ℂ}
    (hsym : B.transpose * Matrix.J (Fin 4) ℂ * B = Matrix.J (Fin 4) ℂ)
    (p p' : Idx) (c : ℂ) (hc : c ≠ 0)
    (hcol : ∀ a : Idx, B a p = (1 : Matrix Idx Idx ℂ) a p)
    (hJ : ∀ b : Idx, Matrix.J (Fin 4) ℂ p b = c * (1 : Matrix Idx Idx ℂ) p' b)
    (q : Idx) :
    B p' q = (1 : Matrix Idx Idx ℂ) p' q := by
  have hentry := congrFun (congrFun hsym p) q
  rw [Matrix.mul_apply] at hentry
  have hinner : ∀ b : Idx, (B.transpose * Matrix.J (Fin 4) ℂ) p b = c * (1 : Matrix Idx Idx ℂ) p' b := by
    intro b
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have h0 : ∑ a ∈ Finset.univ.erase p, B.transpose p a * Matrix.J (Fin 4) ℂ a b = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [Matrix.transpose_apply, hcol a, Matrix.one_apply_ne (Finset.ne_of_mem_erase ha), zero_mul]
    rw [h0, add_zero, Matrix.transpose_apply, hcol p, Matrix.one_apply_eq, one_mul, hJ b]
  rw [Finset.sum_congr rfl fun b _ => congrArg (fun z => z * B b q) (hinner b),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p')] at hentry
  have h0' : ∑ b ∈ Finset.univ.erase p', (c * (1 : Matrix Idx Idx ℂ) p' b) * B b q = 0 :=
    Finset.sum_eq_zero fun b hb => by
      rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hb).symm, mul_zero, zero_mul]
  rw [h0', add_zero, Matrix.one_apply_eq, mul_one, hJ q] at hentry
  exact mul_left_cancel₀ hc hentry

lemma stage_eliminate (i : Fin 4) (A0 : Matrix Idx Idx ℂ)
    (hA0 : A0 ∈ Matrix.symplecticGroup (Fin 4) ℂ) (hf0 : FixedBefore i.val A0) :
    ∃ B : Matrix Idx Idx ℂ, ValidStep i.val A0 B ∧ FixedBefore (i.val + 1) B := by
  have hinr_ne_inl : ∀ a b : Fin 4, (Sum.inr a : Idx) ≠ Sum.inl b := by simp
  have hinl_ne_inr : ∀ a b : Fin 4, (Sum.inl a : Idx) ≠ Sum.inr b := by simp
  have hstep1 : ∃ A1, ValidStep i.val A0 A1 ∧ A1 (Sum.inl i) (Sum.inl i) ≠ 0 := by
    by_cases h0 : A0 (Sum.inl i) (Sum.inl i) ≠ 0
    · exact ⟨A0, validStep_refl hA0 hf0, h0⟩
    · push Not at h0
      by_cases h1 : ∃ j : Fin 4, i < j ∧ A0 (Sum.inl j) (Sum.inl i) ≠ 0
      · obtain ⟨j, hij, hj⟩ := h1
        refine ⟨(1 + (1 : ℂ) • diffRootC i j) * A0, validStep_diff1 hij hA0 hf0 1, ?_⟩
        rw [one_smul, diffRootC_eq, Matrix.add_mul, Matrix.one_mul, Matrix.sub_mul,
          Matrix.add_apply, Matrix.sub_apply, eMatC_mul_apply, eMatC_mul_apply,
          if_pos rfl, if_neg (hinl_ne_inr i j), sub_zero, h0, zero_add]
        exact hj
      · push Not at h1
        by_cases h2 : ∃ j : Fin 4, i < j ∧ A0 (Sum.inr j) (Sum.inl i) ≠ 0
        · obtain ⟨j, hij, hj⟩ := h2
          have hne : (Sum.inl i : Idx) ≠ Sum.inl j := fun h => (ne_of_lt hij) (Sum.inl.inj h)
          refine ⟨(1 + (1 : ℂ) • sumPosC i j) * A0, validStep_sumPos hij hA0 hf0 1, ?_⟩
          rw [one_smul, sumPosC_eq, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul,
            Matrix.add_apply, Matrix.add_apply, eMatC_mul_apply, eMatC_mul_apply,
            if_pos rfl, if_neg hne, add_zero, h0, zero_add]
          exact hj
        · push Not at h2
          have hinri : A0 (Sum.inr i) (Sum.inl i) ≠ 0 := by
            intro hzero
            have hcol : ∀ p : Idx, A0 p (Sum.inl i) = 0 := by
              intro p; cases p with
              | inl j =>
                rcases lt_trichotomy j i with hlt | rfl | hgt
                · have hne : (Sum.inl j : Idx) ≠ Sum.inl i := fun h => (ne_of_lt hlt) (Sum.inl.inj h)
                  rw [hf0 (Sum.inl j) (Sum.inl i) (Or.inl hlt), Matrix.one_apply_ne hne]
                · exact h0
                · exact h1 j hgt
              | inr j =>
                rcases lt_trichotomy j i with hlt | rfl | hgt
                · rw [hf0 (Sum.inr j) (Sum.inl i) (Or.inl hlt), Matrix.one_apply_ne (hinr_ne_inl j i)]
                · exact hzero
                · exact h2 j hgt
            have hleft := (symplectic_transpose_mul A0 hA0).2
            have h11 := congrFun (congrFun hleft (Sum.inl i)) (Sum.inl i)
            simp only [Matrix.mul_apply, hcol, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq] at h11
            exact zero_ne_one h11
          refine ⟨(1 + (1 : ℂ) • longPosC i) * A0, validStep_longPos i hA0 hf0 1, ?_⟩
          rw [one_smul, longPosC_eq, Matrix.add_mul, Matrix.one_mul,
            Matrix.add_apply, eMatC_mul_apply, if_pos rfl, h0, zero_add]
          exact hinri
  obtain ⟨A1, hv1, ha1⟩ := hstep1
  have hstep2 : ∃ A2, ValidStep i.val A0 A2 ∧ A2 (Sum.inl i) (Sum.inl i) = 1 := by
    let a := A1 (Sum.inl i) (Sum.inl i)
    let b := A1 (Sum.inr i) (Sum.inl i)
    let B1 := (1 + ((1 - b) / a) • longNegC i) * A1
    have hvB1 : ValidStep i.val A0 B1 :=
      validStep_trans hv1 (validStep_longNeg i hv1.1 hv1.2.1 ((1 - b) / a))
    have hB1_a : B1 (Sum.inl i) (Sum.inl i) = a := by
      simp [B1, longNegC_eq, Matrix.add_mul, eMatC_mul_apply, a]
    have hB1_b : B1 (Sum.inr i) (Sum.inl i) = 1 := by
      rw [show B1 = (1 + ((1 - b) / a) • longNegC i) * A1 from rfl,
          Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, longNegC_eq, eMatC_mul_apply, if_pos rfl]
      change b + (1 - b) / a * a = 1
      rw [div_mul_cancel₀ _ ha1]; ring
    let A2 := (1 + (1 - a) • longPosC i) * B1
    have hvA2 : ValidStep i.val A0 A2 :=
      validStep_trans hvB1 (validStep_longPos i hvB1.1 hvB1.2.1 (1 - a))
    refine ⟨A2, hvA2, ?_⟩
    rw [show A2 = (1 + (1 - a) • longPosC i) * B1 from rfl,
        Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, longPosC_eq, eMatC_mul_apply,
        if_pos rfl, hB1_a, hB1_b]
    ring
  obtain ⟨A2, hv2, ha2⟩ := hstep2
  have clear_inl : ∀ (L : List (Fin 4)),
      ∃ A3, ValidStep i.val A0 A3 ∧ A3 (Sum.inl i) (Sum.inl i) = 1 ∧
        ∀ j ∈ L, i < j → A3 (Sum.inl j) (Sum.inl i) = 0 := by
    intro L; induction L with
    | nil => exact ⟨A2, hv2, ha2, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons j L' ih =>
      obtain ⟨B, hvB, hBi, hBL⟩ := ih
      by_cases hij : i < j
      · let B' := (1 + (-B (Sum.inl j) (Sum.inl i)) • diffRootC j i) * B
        have hvB' : ValidStep i.val A0 B' :=
          validStep_trans hvB (validStep_diff2 hij hvB.1 hvB.2.1 (-B (Sum.inl j) (Sum.inl i)))
        have hji : (Sum.inl i : Idx) ≠ Sum.inl j := fun h => (ne_of_lt hij) (Sum.inl.inj h)
        refine ⟨B', hvB', ?_, ?_⟩
        · simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hji, hBi]
        · intro l hl hil
          rcases List.mem_cons.mp hl with rfl | hl'
          · simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hBi]
          · by_cases hlj : l = j
            · subst hlj; simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hBi]
            · have hne : (Sum.inl l : Idx) ≠ Sum.inl j := fun h => hlj (Sum.inl.inj h)
              simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hne, hBL l hl' hil]
      · refine ⟨B, hvB, hBi, fun l hl hil => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact False.elim (hij hil)
        · exact hBL l hl' hil
  obtain ⟨A3, hv3, ha3_i, ha3_above⟩ := clear_inl (List.finRange 4)
  let A4 := (1 + (-A3 (Sum.inr i) (Sum.inl i)) • longNegC i) * A3
  have hv4 : ValidStep i.val A0 A4 :=
    validStep_trans hv3 (validStep_longNeg i hv3.1 hv3.2.1 (-A3 (Sum.inr i) (Sum.inl i)))
  have ha4_inli : A4 (Sum.inl i) (Sum.inl i) = 1 := by
    simp [A4, longNegC_eq, Matrix.add_mul, eMatC_mul_apply, ha3_i]
  have ha4_inri : A4 (Sum.inr i) (Sum.inl i) = 0 := by
    simp [A4, longNegC_eq, Matrix.add_mul, eMatC_mul_apply, ha3_i]
  have ha4_inl_above : ∀ j : Fin 4, i < j → A4 (Sum.inl j) (Sum.inl i) = 0 := by
    intro j hij; simp [A4, longNegC_eq, Matrix.add_mul, eMatC_mul_apply, ha3_above j (List.mem_finRange j) hij]
  have clear_inr1 : ∀ (L : List (Fin 4)),
      ∃ A5, ValidStep i.val A0 A5 ∧
        A5 (Sum.inl i) (Sum.inl i) = 1 ∧
        A5 (Sum.inr i) (Sum.inl i) = 0 ∧
        (∀ j : Fin 4, i < j → A5 (Sum.inl j) (Sum.inl i) = 0) ∧
        (∀ j ∈ L, i < j → A5 (Sum.inr j) (Sum.inl i) = 0) := by
    intro L; induction L with
    | nil => exact ⟨A4, hv4, ha4_inli, ha4_inri, ha4_inl_above, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons j L' ih =>
      obtain ⟨B, hvB, h1, h2, h3, h4⟩ := ih
      by_cases hij : i < j
      · let B' := (1 + (-B (Sum.inr j) (Sum.inl i)) • sumNegC i j) * B
        have hvB' : ValidStep i.val A0 B' :=
          validStep_trans hvB (validStep_sumNeg hij hvB.1 hvB.2.1 (-B (Sum.inr j) (Sum.inl i)))
        have hij_ne : (Sum.inr i : Idx) ≠ Sum.inr j := fun h => (ne_of_lt hij) (Sum.inr.inj h)
        refine ⟨B', hvB', ?_, ?_, ?_, ?_⟩
        · simp [B', sumNegC_eq, Matrix.add_mul, eMatC_mul_apply, h1]
        · simp [B', sumNegC_eq, Matrix.add_mul, eMatC_mul_apply, hij_ne, h2, h3 j hij]
        · intro l hil; simp [B', sumNegC_eq, Matrix.add_mul, eMatC_mul_apply, h3 l hil]
        · intro l hl hil
          have hli_ne : (Sum.inr l : Idx) ≠ Sum.inr i := fun h => (ne_of_gt hil) (Sum.inr.inj h)
          rcases List.mem_cons.mp hl with rfl | hl'
          · simp [B', sumNegC_eq, Matrix.add_mul, eMatC_mul_apply, hli_ne, h1]
          · by_cases hlj : l = j
            · subst hlj; simp [B', sumNegC_eq, Matrix.add_mul, eMatC_mul_apply, hli_ne, h1]
            · have hlj_ne : (Sum.inr l : Idx) ≠ Sum.inr j := fun h => hlj (Sum.inr.inj h)
              simp [B', sumNegC_eq, Matrix.add_mul, eMatC_mul_apply, hli_ne, hlj_ne, h4 l hl' hil]
      · refine ⟨B, hvB, h1, h2, h3, fun l hl hil => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact False.elim (hij hil)
        · exact h4 l hl' hil
  obtain ⟨A5, hv5, h5_1, h5_2, h5_3, h5_4⟩ := clear_inr1 (List.finRange 4)
  have hcol_inl_A5 : ∀ p : Idx, A5 p (Sum.inl i) = (1 : Matrix Idx Idx ℂ) p (Sum.inl i) := by
    intro p; cases p with
    | inl j =>
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact hv5.2.1 (Sum.inl j) (Sum.inl i) (Or.inl hlt)
      · rw [h5_1, Matrix.one_apply_eq]
      · have hne : (Sum.inl j : Idx) ≠ Sum.inl i := fun h => (ne_of_gt hgt) (Sum.inl.inj h)
        rw [h5_3 j hgt, Matrix.one_apply_ne hne]
    | inr j =>
      rw [Matrix.one_apply_ne (hinr_ne_inl j i)]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hprev := hv5.2.1 (Sum.inr j) (Sum.inl i) (Or.inl hlt)
        rw [Matrix.one_apply_ne (hinr_ne_inl j i)] at hprev; exact hprev
      · exact h5_2
      · exact h5_4 j (List.mem_finRange j) hgt
  have hJ_inl : ∀ b : Idx, (Matrix.J (Fin 4) ℂ) (Sum.inl i) b = -(1 : Matrix Idx Idx ℂ) (Sum.inr i) b := by
    intro b; cases b with
    | inl j => simp [Matrix.J]
    | inr j => by_cases h : i = j <;> simp [Matrix.J, Matrix.one_apply, h]
  have hJ_inr : ∀ b : Idx, (Matrix.J (Fin 4) ℂ) (Sum.inr i) b = (1 : Matrix Idx Idx ℂ) (Sum.inl i) b := by
    intro b; cases b with
    | inl j => by_cases h : i = j <;> simp [Matrix.J, Matrix.one_apply, h]
    | inr j => simp [Matrix.J]
  have h5_inri_inri : A5 (Sum.inr i) (Sum.inr i) = 1 := by
    have hr := col_one_symplectic_row (symplectic_transpose_mul A5 hv5.1).1
      (Sum.inl i) (Sum.inr i) (-1) (by norm_num) hcol_inl_A5
      (fun b => by rw [hJ_inl b, neg_one_mul]) (Sum.inr i)
    rw [Matrix.one_apply_eq] at hr; exact hr
  have clear_col2_inl : ∀ (L : List (Fin 4)),
      ∃ A6, ValidStep i.val A0 A6 ∧
        (∀ p : Idx, A6 p (Sum.inl i) = (1 : Matrix Idx Idx ℂ) p (Sum.inl i)) ∧
        A6 (Sum.inr i) (Sum.inr i) = 1 ∧
        (∀ j ∈ L, i < j → A6 (Sum.inl j) (Sum.inr i) = 0) := by
    intro L; induction L with
    | nil => exact ⟨A5, hv5, hcol_inl_A5, h5_inri_inri, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons j L' ih =>
      obtain ⟨B, hvB, hcol1, hinr, hL'⟩ := ih
      by_cases hij : i < j
      · let B' := (1 + (-B (Sum.inl j) (Sum.inr i)) • sumPosC i j) * B
        have hvB' : ValidStep i.val A0 B' :=
          validStep_trans hvB (validStep_sumPos hij hvB.1 hvB.2.1 (-B (Sum.inl j) (Sum.inr i)))
        refine ⟨B', hvB', ?_, ?_, ?_⟩
        · intro p
          have h0i : B (Sum.inr i) (Sum.inl i) = 0 := by rw [hcol1, Matrix.one_apply_ne (hinr_ne_inl i i)]
          have h0j : B (Sum.inr j) (Sum.inl i) = 0 := by rw [hcol1, Matrix.one_apply_ne (hinr_ne_inl j i)]
          simp [B', sumPosC_eq, Matrix.add_mul, eMatC_mul_apply, h0i, h0j, hcol1 p]
        · simp [B', sumPosC_eq, Matrix.add_mul, eMatC_mul_apply, hinr]
        · intro l hl hil
          have hli_ne : (Sum.inl l : Idx) ≠ Sum.inl i := fun h => (ne_of_gt hil) (Sum.inl.inj h)
          rcases List.mem_cons.mp hl with rfl | hl'
          · simp [B', sumPosC_eq, Matrix.add_mul, eMatC_mul_apply, hli_ne, hinr]
          · by_cases hlj : l = j
            · subst hlj; simp [B', sumPosC_eq, Matrix.add_mul, eMatC_mul_apply, hli_ne, hinr]
            · have hlj_ne : (Sum.inl l : Idx) ≠ Sum.inl j := fun h => hlj (Sum.inl.inj h)
              simp [B', sumPosC_eq, Matrix.add_mul, eMatC_mul_apply, hli_ne, hlj_ne, hL' l hl' hil]
      · refine ⟨B, hvB, hcol1, hinr, fun l hl hil => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact False.elim (hij hil)
        · exact hL' l hl' hil
  obtain ⟨A6, hv6, hcol1_6, hinr_6, hinl_above_6⟩ := clear_col2_inl (List.finRange 4)
  have clear_col2_inr : ∀ (L : List (Fin 4)),
      ∃ A7, ValidStep i.val A0 A7 ∧
        (∀ p : Idx, A7 p (Sum.inl i) = (1 : Matrix Idx Idx ℂ) p (Sum.inl i)) ∧
        A7 (Sum.inr i) (Sum.inr i) = 1 ∧
        (∀ j : Fin 4, i < j → A7 (Sum.inl j) (Sum.inr i) = 0) ∧
        (∀ j ∈ L, i < j → A7 (Sum.inr j) (Sum.inr i) = 0) := by
    intro L; induction L with
    | nil =>
      exact ⟨A6, hv6, hcol1_6, hinr_6,
        fun j hij => hinl_above_6 j (List.mem_finRange j) hij,
        fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons j L' ih =>
      obtain ⟨B, hvB, hcol1, hinr, hinl2, hinr2⟩ := ih
      by_cases hij : i < j
      · let B' := (1 + (B (Sum.inr j) (Sum.inr i)) • diffRootC i j) * B
        have hvB' : ValidStep i.val A0 B' :=
          validStep_trans hvB (validStep_diff1 hij hvB.1 hvB.2.1 (B (Sum.inr j) (Sum.inr i)))
        have hji_ne : (Sum.inl j : Idx) ≠ Sum.inl i := fun h => (ne_of_gt hij) (Sum.inl.inj h)
        have hji_inr : (Sum.inr i : Idx) ≠ Sum.inr j := fun h => (ne_of_lt hij) (Sum.inr.inj h)
        refine ⟨B', hvB', ?_, ?_, ?_, ?_⟩
        · intro p
          have h01 : B (Sum.inl j) (Sum.inl i) = 0 := by rw [hcol1, Matrix.one_apply_ne hji_ne]
          have h02 : B (Sum.inr i) (Sum.inl i) = 0 := by rw [hcol1, Matrix.one_apply_ne (hinr_ne_inl i i)]
          simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, h01, h02, hcol1 p]
        · simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hji_inr, hinr]
        · intro l hil
          have hli_ne : (Sum.inl l : Idx) ≠ Sum.inl i := fun h => (ne_of_gt hil) (Sum.inl.inj h)
          simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hli_ne, hinl2 l hil]
        · intro l hl hil
          rcases List.mem_cons.mp hl with rfl | hl'
          · simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hinr]
          · by_cases hlj : l = j
            · subst hlj; simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hinr]
            · have hlj_ne : (Sum.inr l : Idx) ≠ Sum.inr j := fun h => hlj (Sum.inr.inj h)
              simp [B', diffRootC_eq, Matrix.add_mul, Matrix.sub_mul, eMatC_mul_apply, hlj_ne, hinr2 l hl' hil]
      · refine ⟨B, hvB, hcol1, hinr, hinl2, fun l hl hil => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact False.elim (hij hil)
        · exact hinr2 l hl' hil
  obtain ⟨A7, hv7, hcol1_7, hinr_7, hinl2_7, hinr2_7⟩ := clear_col2_inr (List.finRange 4)
  let B := (1 + (-A7 (Sum.inl i) (Sum.inr i)) • longPosC i) * A7
  have hvB : ValidStep i.val A0 B :=
    validStep_trans hv7 (validStep_longPos i hv7.1 hv7.2.1 (-A7 (Sum.inl i) (Sum.inr i)))
  have hcol1_B : ∀ p : Idx, B p (Sum.inl i) = (1 : Matrix Idx Idx ℂ) p (Sum.inl i) := by
    intro p
    have h0 : A7 (Sum.inr i) (Sum.inl i) = 0 := by rw [hcol1_7, Matrix.one_apply_ne (hinr_ne_inl i i)]
    simp [B, longPosC_eq, Matrix.add_mul, eMatC_mul_apply, h0, hcol1_7 p]
  have hcol2_B : ∀ p : Idx, B p (Sum.inr i) = (1 : Matrix Idx Idx ℂ) p (Sum.inr i) := by
    intro p; cases p with
    | inl j =>
      rw [Matrix.one_apply_ne (hinl_ne_inr j i)]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hprev := hvB.2.1 (Sum.inl j) (Sum.inr i) (Or.inl hlt)
        rw [Matrix.one_apply_ne (hinl_ne_inr j i)] at hprev; exact hprev
      · simp [B, longPosC_eq, Matrix.add_mul, eMatC_mul_apply, hinr_7]
      · have hne : (Sum.inl j : Idx) ≠ Sum.inl i := fun h => (ne_of_gt hgt) (Sum.inl.inj h)
        simp [B, longPosC_eq, Matrix.add_mul, eMatC_mul_apply, hne, hinl2_7 j hgt]
    | inr j =>
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact hvB.2.1 (Sum.inr j) (Sum.inr i) (Or.inl hlt)
      · rw [Matrix.one_apply_eq]; simp [B, longPosC_eq, Matrix.add_mul, eMatC_mul_apply, hinr_7]
      · have hne : (Sum.inr j : Idx) ≠ Sum.inr i := fun h => (ne_of_gt hgt) (Sum.inr.inj h)
        rw [Matrix.one_apply_ne hne]
        simp [B, longPosC_eq, Matrix.add_mul, eMatC_mul_apply, hinr2_7 j (List.mem_finRange j) hgt]
  have hsymB := (symplectic_transpose_mul B hvB.1).1
  have hrow_inr_B : ∀ q : Idx, B (Sum.inr i) q = (1 : Matrix Idx Idx ℂ) (Sum.inr i) q :=
    col_one_symplectic_row hsymB (Sum.inl i) (Sum.inr i) (-1) (by norm_num) hcol1_B
      (fun b => by rw [hJ_inl b, neg_one_mul])
  have hrow_inl_B : ∀ q : Idx, B (Sum.inl i) q = (1 : Matrix Idx Idx ℂ) (Sum.inl i) q :=
    col_one_symplectic_row hsymB (Sum.inr i) (Sum.inl i) 1 one_ne_zero hcol2_B
      (fun b => by rw [hJ_inr b, one_mul])
  refine ⟨B, hvB, ?_⟩
  intro p q hpq
  rcases hpq with hp | hq
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
    · exact hvB.2.1 p q (Or.inl hlt)
    · cases p with
      | inl j => have : j = i := Fin.ext heq; subst this; exact hrow_inl_B q
      | inr j => have : j = i := Fin.ext heq; subst this; exact hrow_inr_B q
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
    · exact hvB.2.1 p q (Or.inr hlt)
    · cases q with
      | inl j => have : j = i := Fin.ext heq; subst this; exact hcol1_B p
      | inr j => have : j = i := Fin.ext heq; subst this; exact hcol2_B p

lemma fixesAll_of_symplectic (A : Matrix Idx Idx ℂ) (hA : A ∈ Matrix.symplecticGroup (Fin 4) ℂ) :
    FixesAll A := by
  have hstages : ∀ k : ℕ, k ≤ 4 →
      ∀ B ∈ Matrix.symplecticGroup (Fin 4) ℂ, FixedBefore (4 - k) B → FixesAll B := by
    intro k hk; induction k with
    | zero =>
      intro B _ hf
      have hB1 : B = 1 := by ext p q; exact hf p q (Or.inl (idxOf p).isLt)
      rw [hB1]; exact fixesAll_one
    | succ k' ih =>
      intro B hB hf
      let i : Fin 4 := ⟨3 - k', by omega⟩
      have hi : 4 - (k' + 1) = i.val := by dsimp [i]; omega
      have hi1 : i.val + 1 = 4 - k' := by dsimp [i]; omega
      rw [hi] at hf
      obtain ⟨C, hvC, hfC⟩ := stage_eliminate i B hB hf
      rw [hi1] at hfC
      exact hvC.2.2 (ih (by omega) C hvC.1 hfC)
  have hf0 : FixedBefore (4 - 4) A := fun _ _ hpq => False.elim (by omega)
  exact hstages 4 (le_refl 4) A hA hf0

lemma matInvariants_eq_lieInvariants (m : ℕ) : matInvariants m = lieInvariants m := by
  apply le_antisymm (matInvariants_le_lieInvariants m)
  intro F hF
  simp only [matInvariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]
  intro A hA; exact fixesAll_of_symplectic A hA m F hF

/-! ### Part 3: Four-Variable Laurent Algebra `LaurentK K` and Kostant-Freudenthal -/

def rhoWt : Wt := ![4, 3, 2, 1]

def posRootWt : PosRootIdx → Wt
  | Sum.inl p => Pi.single (upperPairs p).1 1 - Pi.single (upperPairs p).2 1
  | Sum.inr (Sum.inl p) => Pi.single (upperPairs p).1 1 + Pi.single (upperPairs p).2 1
  | Sum.inr (Sum.inr i) => Pi.single i 2

def casimirWt : PosRootIdx → ℤ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

lemma sum_posRootWt (j : Fin 4) : ∑ r : PosRootIdx, posRootWt r j = 2 * rhoWt j := by
  revert j; decide

lemma rhoWt_pos : ∀ l : Fin 4, 0 < rhoWt l := by decide
lemma rhoWt_inj : ∀ a b : Fin 4, rhoWt a = rhoWt b → a = b := by decide

abbrev LaurentK (K : Type*) [CommRing K] := AddMonoidAlgebra K Wt

lemma laurentK_ext {K : Type*} [CommRing K] {p q : LaurentK K} (h : ∀ e : Wt, p.coeff e = q.coeff e) : p = q := by
  cases p; cases q; congr 1; ext e; exact h e

lemma coeffK_zero {K : Type*} [CommRing K] (e : Wt) : (0 : LaurentK K).coeff e = 0 := rfl
lemma coeffK_add {K : Type*} [CommRing K] (e : Wt) (p q : LaurentK K) : (p + q).coeff e = p.coeff e + q.coeff e := rfl
lemma coeffK_sub {K : Type*} [CommRing K] (e : Wt) (p q : LaurentK K) : (p - q).coeff e = p.coeff e - q.coeff e := rfl
lemma coeffK_smul {K : Type*} [CommRing K] (e : Wt) (c : K) (p : LaurentK K) : (c • p).coeff e = c * p.coeff e := rfl
lemma coeffK_zsmul {K : Type*} [CommRing K] (e : Wt) (c : ℤ) (p : LaurentK K) :
    (c • p).coeff e = (c : K) * p.coeff e := by
  change (c • p.coeff) e = _; simp [zsmul_eq_mul]

lemma coeffK_finset_sum {K : Type*} [CommRing K] {ι : Type*} (e : Wt) (S : Finset ι) (f : ι → LaurentK K) :
    (∑ i ∈ S, f i).coeff e = ∑ i ∈ S, (f i).coeff e := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih => rw [Finset.sum_insert ha, coeffK_add, ih, Finset.sum_insert ha]

lemma coeffK_single {K : Type*} [CommRing K] (e e' : Wt) (c : K) :
    (AddMonoidAlgebra.single e' c : LaurentK K).coeff e = if e' = e then c else 0 := by
  change (Finsupp.single e' c) e = _
  by_cases h : e' = e
  · subst h; rw [if_pos rfl]; exact @Finsupp.single_eq_same Wt K _ e' c
  · rw [if_neg h]; exact Finsupp.single_eq_of_ne (Ne.symm h)

lemma smul_singleK {K : Type*} [CommRing K] (r : K) (e : Wt) (c : K) :
    r • (AddMonoidAlgebra.single e c : LaurentK K) = AddMonoidAlgebra.single e (r * c) := by
  apply laurentK_ext; intro e'
  rw [coeffK_smul, coeffK_single, coeffK_single]
  by_cases h : e = e' <;> simp [h]

noncomputable def zMonoK (K : Type*) [CommRing K] (e : Wt) : LaurentK K := AddMonoidAlgebra.single e 1
noncomputable def zVarK (K : Type*) [CommRing K] (j : Fin 4) (d : ℤ) : LaurentK K := zMonoK K (Pi.single j d)
noncomputable def xVarK (K : Type*) [CommRing K] (j : Fin 4) : LaurentK K := zVarK K j 1 + zVarK K j (-1)
noncomputable def yVarK (K : Type*) [CommRing K] (j : Fin 4) : LaurentK K := zVarK K j 1 - zVarK K j (-1)
noncomputable def sPoly : LaurentK ℚ := ∑ j : Fin 4, xVarK ℚ j

lemma zMonoK_zero (K : Type*) [CommRing K] : zMonoK K 0 = 1 := rfl
lemma zMonoK_add {K : Type*} [CommRing K] (e1 e2 : Wt) : zMonoK K (e1 + e2) = zMonoK K e1 * zMonoK K e2 := by
  simp [zMonoK, AddMonoidAlgebra.single_mul_single]
lemma zMonoK_finset_sum {K : Type*} [CommRing K] {ι : Type*} (S : Finset ι) (g : ι → Wt) :
    zMonoK K (∑ i ∈ S, g i) = ∏ i ∈ S, zMonoK K (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zMonoK_zero]
  | @insert a S ha ih => rw [Finset.sum_insert ha, zMonoK_add, ih, Finset.prod_insert ha]
lemma zVarK_add {K : Type*} [CommRing K] (j : Fin 4) (a b : ℤ) : zVarK K j (a + b) = zVarK K j a * zVarK K j b := by
  simp [zVarK, ← zMonoK_add, Pi.single_add]
lemma zVarK_zero {K : Type*} [CommRing K] (j : Fin 4) : zVarK K j 0 = 1 := by
  simp [zVarK, Pi.single_zero, zMonoK_zero]
lemma zVarK_mul_inv {K : Type*} [CommRing K] (j : Fin 4) : zVarK K j 1 * zVarK K j (-1) = 1 := by
  rw [← zVarK_add, add_neg_cancel, zVarK_zero]

noncomputable def deltaProdK (K : Type*) [CommRing K] : LaurentK K :=
  zMonoK K (-rhoWt) * ∏ r : PosRootIdx, (zMonoK K (posRootWt r) - 1)

noncomputable def deltaQuotK (K : Type*) [CommRing K] (r : PosRootIdx) : LaurentK K :=
  zMonoK K (-rhoWt) * ∏ s ∈ Finset.univ.erase r, (zMonoK K (posRootWt s) - 1)

lemma deltaProdK_eq_mul_quot {K : Type*} [CommRing K] (r : PosRootIdx) :
    deltaProdK K = (zMonoK K (posRootWt r) - 1) * deltaQuotK K r := by
  unfold deltaProdK deltaQuotK
  have h := Finset.mul_prod_erase Finset.univ (fun s => zMonoK K (posRootWt s) - 1) (Finset.mem_univ r)
  rw [← h]; ring

noncomputable def deltaDetK (K : Type*) [CommRing K] : LaurentK K :=
  Matrix.det (Matrix.of fun j l : Fin 4 => zVarK K j (rhoWt l) - zVarK K j (-rhoWt l))

lemma zVarK_two {K : Type*} [CommRing K] (j : Fin 4) : zVarK K j 2 - zVarK K j (-2) = yVarK K j * xVarK K j := by
  have h2 : zVarK K j 2 = zVarK K j 1 * zVarK K j 1 := by rw [← zVarK_add]; norm_num
  have hm2 : zVarK K j (-2) = zVarK K j (-1) * zVarK K j (-1) := by rw [← zVarK_add]; norm_num
  unfold xVarK yVarK; rw [h2, hm2]; ring

lemma zVarK_three {K : Type*} [CommRing K] (j : Fin 4) :
    zVarK K j 3 - zVarK K j (-3) = yVarK K j * (xVarK K j ^ 2 - 1) := by
  have h3 : zVarK K j 3 = (zVarK K j 1) ^ 3 := by
    rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, zVarK_add, zVarK_add]; ring
  have hm3 : zVarK K j (-3) = (zVarK K j (-1)) ^ 3 := by
    rw [show (-3 : ℤ) = -1 + -1 + -1 from rfl, zVarK_add, zVarK_add]; ring
  have h1 := zVarK_mul_inv (K := K) j
  unfold xVarK yVarK; rw [h3, hm3]
  calc zVarK K j 1 ^ 3 - zVarK K j (-1) ^ 3
      = (zVarK K j 1 - zVarK K j (-1)) * ((zVarK K j 1 + zVarK K j (-1)) ^ 2 - 1) -
        (zVarK K j 1 - zVarK K j (-1)) * (zVarK K j 1 * zVarK K j (-1) - 1) := by ring
    _ = (zVarK K j 1 - zVarK K j (-1)) * ((zVarK K j 1 + zVarK K j (-1)) ^ 2 - 1) := by rw [h1]; ring

lemma zVarK_four {K : Type*} [CommRing K] (j : Fin 4) :
    zVarK K j 4 - zVarK K j (-4) = yVarK K j * (xVarK K j ^ 3 - 2 * xVarK K j) := by
  have h4 : zVarK K j 4 = (zVarK K j 1) ^ 4 := by
    rw [show (4 : ℤ) = (1 + 1) + (1 + 1) from rfl, zVarK_add, zVarK_add]; ring
  have hm4 : zVarK K j (-4) = (zVarK K j (-1)) ^ 4 := by
    rw [show (-4 : ℤ) = (-1 + -1) + (-1 + -1) from rfl, zVarK_add, zVarK_add]; ring
  have h1 := zVarK_mul_inv (K := K) j
  unfold xVarK yVarK; rw [h4, hm4]
  calc zVarK K j 1 ^ 4 - zVarK K j (-1) ^ 4
      = (zVarK K j 1 - zVarK K j (-1)) * ((zVarK K j 1 + zVarK K j (-1)) ^ 3 - 2 * (zVarK K j 1 + zVarK K j (-1))) -
        2 * (zVarK K j 1 ^ 2 - zVarK K j (-1) ^ 2) * (zVarK K j 1 * zVarK K j (-1) - 1) := by ring
    _ = (zVarK K j 1 - zVarK K j (-1)) * ((zVarK K j 1 + zVarK K j (-1)) ^ 3 - 2 * (zVarK K j 1 + zVarK K j (-1))) := by
        rw [h1]; ring

lemma root_pair_factor {K : Type*} [CommRing K] (i k : Fin 4) :
    (zMonoK K (Pi.single i 1 - Pi.single k 1) - 1) *
      (zMonoK K (Pi.single i 1 + Pi.single k 1) - 1) * zVarK K i (-1) = xVarK K i - xVarK K k := by
  have hsub : zMonoK K (Pi.single i 1 - Pi.single k 1) = zVarK K i 1 * zVarK K k (-1) := by
    rw [sub_eq_add_neg, zMonoK_add]; congr 1; simp [zVarK, Pi.single_neg]
  have hadd : zMonoK K (Pi.single i 1 + Pi.single k 1) = zVarK K i 1 * zVarK K k 1 := by
    rw [zMonoK_add]; rfl
  rw [hsub, hadd]
  have hi := zVarK_mul_inv (K := K) i
  have hk := zVarK_mul_inv (K := K) k
  unfold xVarK
  calc (zVarK K i 1 * zVarK K k (-1) - 1) * (zVarK K i 1 * zVarK K k 1 - 1) * zVarK K i (-1)
      = (zVarK K i 1 + zVarK K i (-1)) - (zVarK K k 1 + zVarK K k (-1)) +
        zVarK K i 1 * (zVarK K i 1 * zVarK K i (-1)) * (zVarK K k 1 * zVarK K k (-1) - 1) +
        (zVarK K i 1 * zVarK K i (-1) - 1) * (zVarK K i 1 - zVarK K k 1 - zVarK K k (-1)) := by ring
    _ = (zVarK K i 1 + zVarK K i (-1)) - (zVarK K k 1 + zVarK K k (-1)) := by rw [hi, hk]; ring

lemma root_long_factor {K : Type*} [CommRing K] (i : Fin 4) :
    (zMonoK K (Pi.single i 2) - 1) * zVarK K i (-1) = yVarK K i := by
  have h2 : zMonoK K (Pi.single i 2) = zVarK K i 1 * zVarK K i 1 := by
    change zVarK K i 2 = _; rw [show (2 : ℤ) = 1 + 1 from rfl, zVarK_add]
  rw [h2]; unfold yVarK
  have hi := zVarK_mul_inv (K := K) i
  calc (zVarK K i 1 * zVarK K i 1 - 1) * zVarK K i (-1)
      = zVarK K i 1 - zVarK K i (-1) + zVarK K i 1 * (zVarK K i 1 * zVarK K i (-1) - 1) := by ring
    _ = zVarK K i 1 - zVarK K i (-1) := by rw [hi]; ring

lemma neg_rho_factor (K : Type*) [CommRing K] :
    zMonoK K (-rhoWt) =
      zVarK K 0 (-1) ^ 4 * zVarK K 1 (-1) ^ 3 * zVarK K 2 (-1) ^ 2 * zVarK K 3 (-1) := by
  have heq : (-rhoWt : Wt) =
      Pi.single 0 (-4) + Pi.single 1 (-3) + Pi.single 2 (-2) + Pi.single 3 (-1) := by
    ext j; fin_cases j <;> simp [rhoWt]
  rw [heq, zMonoK_add, zMonoK_add, zMonoK_add]
  have h0 : zMonoK K (Pi.single 0 (-4)) = zVarK K 0 (-1) ^ 4 := by
    change zVarK K 0 (-4) = _; rw [show (-4 : ℤ) = (-1 + -1) + (-1 + -1) from rfl, zVarK_add, zVarK_add]; ring
  have h1 : zMonoK K (Pi.single 1 (-3)) = zVarK K 1 (-1) ^ 3 := by
    change zVarK K 1 (-3) = _; rw [show (-3 : ℤ) = -1 + -1 + -1 from rfl, zVarK_add, zVarK_add]; ring
  have h2 : zMonoK K (Pi.single 2 (-2)) = zVarK K 2 (-1) ^ 2 := by
    change zVarK K 2 (-2) = _; rw [show (-2 : ℤ) = -1 + -1 from rfl, zVarK_add]; ring
  rw [h0, h1, h2]; rfl

lemma rearrange_20 {R : Type*} [CommRing R]
    (v0 v1 v2 v3 d0 d1 d2 d3 d4 d5 s0 s1 s2 s3 s4 s5 l0 l1 l2 l3 : R) :
    (v0 ^ 4 * v1 ^ 3 * v2 ^ 2 * v3) *
      ((d0 * d1 * d2 * d3 * d4 * d5) * ((s0 * s1 * s2 * s3 * s4 * s5) * (l0 * l1 * l2 * l3))) =
    (l0 * v0) * (l1 * v1) * (l2 * v2) * (l3 * v3) *
      (d0 * s0 * v0) * (d1 * s1 * v0) * (d2 * s2 * v0) *
      (d3 * s3 * v1) * (d4 * s4 * v1) * (d5 * s5 * v2) := by ring

lemma vandermonde_cheb4 {R : Type*} [CommRing R] (y x : Fin 4 → R) :
    Matrix.det (Matrix.of fun j l : Fin 4 => y j *
      match l with
      | 0 => x j ^ 3 - 2 * x j
      | 1 => x j ^ 2 - 1
      | 2 => x j
      | 3 => 1) =
    (y 0 * y 1 * y 2 * y 3) *
      ((x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3) *
       (x 1 - x 2) * (x 1 - x 3) * (x 2 - x 3)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four,
      Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  dsimp [Matrix.submatrix, Fin.succAbove]; norm_num; ring

lemma deltaProdK_eq_deltaDetK (K : Type*) [CommRing K] : deltaProdK K = deltaDetK K := by
  have hprod : deltaProdK K =
      (yVarK K 0 * yVarK K 1 * yVarK K 2 * yVarK K 3) *
      ((xVarK K 0 - xVarK K 1) * (xVarK K 0 - xVarK K 2) * (xVarK K 0 - xVarK K 3) *
       (xVarK K 1 - xVarK K 2) * (xVarK K 1 - xVarK K 3) * (xVarK K 2 - xVarK K 3)) := by
    unfold deltaProdK
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_six, Fin.prod_univ_six,
      Fin.prod_univ_four, neg_rho_factor]
    dsimp only [posRootWt, upperPairs]
    rw [rearrange_20,
        root_long_factor 0, root_long_factor 1, root_long_factor 2, root_long_factor 3,
        root_pair_factor 0 1, root_pair_factor 0 2, root_pair_factor 0 3,
        root_pair_factor 1 2, root_pair_factor 1 3, root_pair_factor 2 3]
    ring
  unfold deltaDetK
  have hmat : (Matrix.of fun j l : Fin 4 => zVarK K j (rhoWt l) - zVarK K j (-rhoWt l)) =
      Matrix.of fun j l : Fin 4 => yVarK K j *
        (match l with
         | 0 => xVarK K j ^ 3 - 2 * xVarK K j
         | 1 => xVarK K j ^ 2 - 1
         | 2 => xVarK K j
         | 3 => 1) := by
    refine Matrix.ext fun j l => ?_
    simp only [Matrix.of_apply]
    fin_cases l
    · exact zVarK_four j
    · exact zVarK_three j
    · exact zVarK_two j
    · change zVarK K j 1 - zVarK K j (-1) = yVarK K j * 1; rw [mul_one]; rfl
  rw [hprod, hmat, vandermonde_cheb4]

noncomputable def derivLK (K : Type*) [CommRing K] (j : Fin 4) : LaurentK K →ₗ[K] LaurentK K where
  toFun p := p.coeff.sum fun e c => AddMonoidAlgebra.single e ((e j : K) * c)
  map_add' p q := by
    change (p.coeff + q.coeff).sum _ = _
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun e c1 c2 => by
      rw [mul_add, AddMonoidAlgebra.single_add])
  map_smul' r p := by
    simp only [RingHom.id_apply]
    change (r • p.coeff).sum _ = r • (p.coeff.sum _)
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    change AddMonoidAlgebra.single e ((e j : K) * (r * p.coeff e)) =
      r • AddMonoidAlgebra.single e ((e j : K) * p.coeff e)
    rw [smul_singleK]; congr 1; ring

lemma derivLK_single {K : Type*} [CommRing K] (j : Fin 4) (e : Wt) (c : K) :
    derivLK K j (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single e ((e j : K) * c) := by
  change (Finsupp.single e c).sum (fun e' c' => AddMonoidAlgebra.single e' ((e' j : K) * c')) = _
  exact Finsupp.sum_single_index (by simp)

lemma coeff_derivLK {K : Type*} [CommRing K] (j : Fin 4) (p : LaurentK K) (e : Wt) :
    (derivLK K j p).coeff e = (e j : K) * p.coeff e := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, coeffK_add, hf, hg, mul_add]
  | single e' c =>
    rw [derivLK_single, coeffK_single, coeffK_single]
    by_cases h : e' = e <;> simp [h]

lemma derivLK_zMono {K : Type*} [CommRing K] (j : Fin 4) (e : Wt) :
    derivLK K j (zMonoK K e) = (e j : K) • zMonoK K e := by
  unfold zMonoK; rw [derivLK_single, smul_singleK, mul_one]

lemma derivLK_one {K : Type*} [CommRing K] (j : Fin 4) : derivLK K j 1 = 0 := by
  change derivLK K j (zMonoK K 0) = 0; rw [derivLK_zMono]; simp

lemma derivLK_mul {K : Type*} [CommRing K] (j : Fin 4) (p q : LaurentK K) :
    derivLK K j (p * q) = derivLK K j p * q + p * derivLK K j q := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p1 p2 h1 h2 => simp only [add_mul, map_add, h1, h2]; abel
  | single e1 c1 =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add q1 q2 h1 h2 => simp only [mul_add, map_add, h1, h2]; abel
    | single e2 c2 =>
      simp only [AddMonoidAlgebra.single_mul_single, derivLK_single, Pi.add_apply, Int.cast_add]
      rw [← AddMonoidAlgebra.single_add]; congr 1; ring

lemma derivLK_finset_prod {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (j : Fin 4) (S : Finset ι) (f : ι → LaurentK K) :
    derivLK K j (∏ s ∈ S, f s) = ∑ r ∈ S, (derivLK K j (f r)) * ∏ s ∈ S.erase r, f s := by
  induction S using Finset.induction_on with
  | empty => simp [derivLK_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, derivLK_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : a ≠ r := fun h => ha (h ▸ hr)
    have hmem : a ∉ S.erase r := fun h => ha (Finset.mem_of_mem_erase h)
    have heq : (insert a S).erase r = insert a (S.erase r) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hxr, h⟩ => h.elim Or.inl (fun hx => Or.inr ⟨hxr, hx⟩),
             fun h => h.elim (fun hxa => ⟨hxa ▸ hne, Or.inl hxa⟩) (fun ⟨hxr, hx⟩ => ⟨hxr, Or.inr hx⟩)⟩
    rw [heq, Finset.prod_insert hmem]; ring

lemma two_derivLK_deltaProd {K : Type*} [CommRing K] (j : Fin 4) :
    (2 : K) • derivLK K j (deltaProdK K) =
      ∑ r : PosRootIdx, (posRootWt r j : K) • ((zMonoK K (posRootWt r) + 1) * deltaQuotK K r) := by
  have hd : derivLK K j (deltaProdK K) =
      (-(rhoWt j : K)) • deltaProdK K +
      ∑ r : PosRootIdx, (posRootWt r j : K) • (zMonoK K (posRootWt r) * deltaQuotK K r) := by
    unfold deltaProdK
    rw [derivLK_mul, derivLK_zMono, derivLK_finset_prod, Finset.mul_sum]
    congr 1
    · simp [Algebra.smul_mul_assoc]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sub, derivLK_zMono, derivLK_one, sub_zero]
      unfold deltaQuotK
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      congr 1; ring
  rw [hd, smul_add, smul_smul, Finset.smul_sum]
  have hsum : (((2 : K) * -(rhoWt j : K)) • deltaProdK K) =
      -(∑ r : PosRootIdx, (posRootWt r j : K) • deltaProdK K) := by
    rw [← Finset.sum_smul]
    have hz := congrArg (fun x : ℤ => (x : K)) (sum_posRootWt j)
    push_cast at hz
    rw [show (2 : K) * -(rhoWt j : K) = -(2 * (rhoWt j : K)) by ring, ← hz, neg_smul]
  rw [hsum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul, show (2 : K) * (posRootWt r j : K) = (posRootWt r j : K) * 2 by ring, ← smul_smul,
      ← smul_sub, deltaProdK_eq_mul_quot r, two_smul]
  congr 1; ring

lemma prod_zVarK_sub_perm {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin 4)) :
    (∏ i : Fin 4, (zVarK K (σ i) (rhoWt i) - zVarK K (σ i) (-rhoWt i))) =
      ∑ ε : Fin 4 → Bool,
        (∏ j : Fin 4, if ε j then (1 : K) else -1) •
          zMonoK K (fun j => (if ε j then (1 : ℤ) else -1) * rhoWt (σ.symm j)) := by
  have hcomp := Equiv.Perm.prod_comp σ Finset.univ
    (fun j => zVarK K j (rhoWt (σ.symm j)) - zVarK K j (-rhoWt (σ.symm j))) (by simp)
  have hcomp' : (∏ i : Fin 4, (zVarK K (σ i) (rhoWt i) - zVarK K (σ i) (-rhoWt i))) =
      ∏ j : Fin 4, (zVarK K j (rhoWt (σ.symm j)) - zVarK K j (-rhoWt (σ.symm j))) := by
    simpa [Equiv.symm_apply_apply] using hcomp
  rw [hcomp']
  have hterm : ∀ j : Fin 4, zVarK K j (rhoWt (σ.symm j)) - zVarK K j (-rhoWt (σ.symm j)) =
      ∑ b : Bool, (if b then (1 : K) else -1) •
        zMonoK K (Pi.single j ((if b then (1 : ℤ) else -1) * rhoWt (σ.symm j))) := by
    intro j; rw [Fintype.sum_bool]; simp [zVarK, sub_eq_add_neg]
  simp_rw [hterm]; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← zMonoK_add]
  congr 1
  · ring
  · congr 1; ext j; fin_cases j <;> simp

noncomputable def laplaceLK (K : Type*) [CommRing K] : LaurentK K →ₗ[K] LaurentK K :=
  ∑ j : Fin 4, (derivLK K j).comp (derivLK K j)

lemma coeff_laplaceLK {K : Type*} [CommRing K] (p : LaurentK K) (e : Wt) :
    (laplaceLK K p).coeff e = (∑ j : Fin 4, (e j : K) ^ 2) * p.coeff e := by
  unfold laplaceLK
  rw [LinearMap.sum_apply, coeffK_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply, coeff_derivLK, coeff_derivLK]; ring

lemma laplaceLK_zMono {K : Type*} [CommRing K] (e : Wt) :
    laplaceLK K (zMonoK K e) = (∑ j : Fin 4, (e j : K) ^ 2) • zMonoK K e := by
  apply laurentK_ext; intro e'
  rw [coeff_laplaceLK, coeffK_smul]; unfold zMonoK; rw [coeffK_single]
  by_cases h : e = e'
  · subst h; rfl
  · simp [h]

lemma laplaceLK_deltaDet (K : Type*) [CommRing K] :
    laplaceLK K (deltaDetK K) = (30 : K) • deltaDetK K := by
  unfold deltaDetK
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hz : ∀ (z : ℤ) (p : LaurentK K), laplaceLK K (z • p) = z • laplaceLK K p :=
    map_zsmul (laplaceLK K).toAddMonoidHom
  rw [Units.smul_def, hz, smul_comm (30 : K)]
  congr 1
  rw [prod_zVarK_sub_perm σ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_smul, laplaceLK_zMono, smul_comm (30 : K)]
  congr 2
  have hsq : ∀ j : Fin 4, (((if ε j then (1 : ℤ) else -1) * rhoWt (σ.symm j) : ℤ) : K) ^ 2 =
      (rhoWt (σ.symm j) : K) ^ 2 := by intro j; cases ε j <;> simp
  simp_rw [hsq]
  rw [Equiv.Perm.sum_comp σ.symm Finset.univ (fun l => (rhoWt l : K) ^ 2) (by simp)]
  simp [Fin.sum_univ_four, rhoWt]; norm_num

lemma deltaDetQ_rhoWt : (deltaDetK ℚ).coeff rhoWt = 1 := by
  unfold deltaDetK
  rw [Matrix.det_apply, coeffK_finset_sum]
  simp only [Matrix.of_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ • ∏ i : Fin 4,
        (zVarK ℚ (σ i) (rhoWt i) - zVarK ℚ (σ i) (-rhoWt i)))).coeff rhoWt =
        if σ = 1 then 1 else 0 := by
    intro σ
    rw [Units.smul_def, coeffK_zsmul, prod_zVarK_sub_perm σ, coeffK_finset_sum]
    by_cases hσ : σ = 1
    · subst hσ
      rw [if_pos rfl]
      have hsymm1 : (1 : Equiv.Perm (Fin 4)).symm = 1 := rfl
      rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hsymm1]
      have heps : ∀ ε : Fin 4 → Bool,
          (((∏ j : Fin 4, if ε j then (1 : ℚ) else -1) •
            zMonoK ℚ (fun j => (if ε j then (1 : ℤ) else -1) * rhoWt ((1 : Equiv.Perm (Fin 4)) j)))).coeff rhoWt =
          if ε = (fun _ => true) then 1 else 0 := by
        intro ε
        rw [coeffK_smul, zMonoK, coeffK_single]
        by_cases hε : ε = fun _ => true
        · subst hε; simp
        · rw [if_neg hε]
          have hne : (fun j => (if ε j then (1 : ℤ) else -1) * rhoWt ((1 : Equiv.Perm (Fin 4)) j)) ≠ rhoWt := by
            intro heq; apply hε; ext j
            have hj := congrFun heq j
            have hpos := rhoWt_pos j
            cases hbool : ε j
            · rw [hbool] at hj; dsimp at hj; omega
            · rfl
          rw [if_neg hne, mul_zero]
      simp_rw [heps, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
    · rw [if_neg hσ]
      have hzero : ∀ ε : Fin 4 → Bool,
          (((∏ j : Fin 4, if ε j then (1 : ℚ) else -1) •
            zMonoK ℚ (fun j => (if ε j then (1 : ℤ) else -1) * rhoWt (σ.symm j)))).coeff rhoWt = 0 := by
        intro ε
        rw [coeffK_smul, zMonoK, coeffK_single]
        have hne : (fun j => (if ε j then (1 : ℤ) else -1) * rhoWt (σ.symm j)) ≠ rhoWt := by
          intro heq; apply hσ; apply Equiv.ext; intro j
          have hj := congrFun heq (σ j)
          rw [Equiv.symm_apply_apply] at hj
          have hpos1 := rhoWt_pos j
          have hpos2 := rhoWt_pos (σ j)
          have hval : rhoWt j = rhoWt (σ j) := by
            cases hbool : ε (σ j) <;> (rw [hbool] at hj; dsimp at hj; omega)
          exact (rhoWt_inj j (σ j) hval).symm
        rw [if_neg hne, mul_zero]
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]

lemma kostant_freudenthal_zero {K : Type*} [CommRing K] (chi : LaurentK K)
    (T : PosRootIdx → LaurentK K) (c : K)
    (hT : ∀ r : PosRootIdx,
      (casimirWt r : K) • ((zMonoK K (posRootWt r) - 1) * T r) =
        ∑ j : Fin 4, (posRootWt r j : K) • derivLK K j chi)
    (hc : c • chi = laplaceLK K chi +
      ∑ r : PosRootIdx, (casimirWt r : K) • ((zMonoK K (posRootWt r) + 1) * T r)) :
    c * (deltaProdK K * chi).coeff rhoWt = 0 := by
  have hlap : laplaceLK K (deltaProdK K * chi) = (30 + c) • (deltaProdK K * chi) := by
    have hprod_leib : laplaceLK K (deltaProdK K * chi) =
        laplaceLK K (deltaProdK K) * chi +
        (∑ j : Fin 4, ((2 : K) • derivLK K j (deltaProdK K)) * derivLK K j chi) +
        deltaProdK K * laplaceLK K chi := by
      unfold laplaceLK
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      have hstep : ∀ x : Fin 4,
          derivLK K x (derivLK K x (deltaProdK K * chi)) =
            derivLK K x (derivLK K x (deltaProdK K)) * chi +
            ((2 : K) • derivLK K x (deltaProdK K)) * derivLK K x chi +
            deltaProdK K * derivLK K x (derivLK K x chi) := by
        intro x
        rw [derivLK_mul, map_add, derivLK_mul, derivLK_mul, Algebra.smul_mul_assoc, two_smul]
        abel
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hprod_leib]
    have hld : laplaceLK K (deltaProdK K) = (30 : K) • deltaProdK K := by
      rw [deltaProdK_eq_deltaDetK, laplaceLK_deltaDet]
    have hcross : (∑ j : Fin 4, ((2 : K) • derivLK K j (deltaProdK K)) * derivLK K j chi) =
        deltaProdK K * ∑ r : PosRootIdx, (casimirWt r : K) • ((zMonoK K (posRootWt r) + 1) * T r) := by
      simp_rw [two_derivLK_deltaProd, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hfactor : (∑ y : Fin 4, ((posRootWt r y : K) • ((zMonoK K (posRootWt r) + 1) * deltaQuotK K r)) * derivLK K y chi) =
          ((zMonoK K (posRootWt r) + 1) * deltaQuotK K r) * ∑ y : Fin 4, (posRootWt r y : K) • derivLK K y chi := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      rw [hfactor, ← hT r, Algebra.mul_smul_comm, Algebra.mul_smul_comm, deltaProdK_eq_mul_quot r]
      congr 1; ring
    rw [hld, hcross, Algebra.smul_mul_assoc]
    calc (30 : K) • (deltaProdK K * chi) +
          deltaProdK K * ∑ r : PosRootIdx, (casimirWt r : K) • ((zMonoK K (posRootWt r) + 1) * T r) +
          deltaProdK K * laplaceLK K chi
        = (30 : K) • (deltaProdK K * chi) +
          deltaProdK K * (laplaceLK K chi + ∑ r : PosRootIdx, (casimirWt r : K) • ((zMonoK K (posRootWt r) + 1) * T r)) := by
            rw [mul_add]; abel
      _ = (30 : K) • (deltaProdK K * chi) + deltaProdK K * (c • chi) := by rw [← hc]
      _ = (30 + c) • (deltaProdK K * chi) := by rw [Algebra.mul_smul_comm, add_smul]
  have heval := congrArg (fun p : LaurentK K => p.coeff rhoWt) hlap
  rw [coeff_laplaceLK, coeffK_smul] at heval
  have hrho30 : (∑ j : Fin 4, (rhoWt j : K) ^ 2) = 30 := by
    simp [Fin.sum_univ_four, rhoWt]; norm_num
  rw [hrho30] at heval
  calc c * (deltaProdK K * chi).coeff rhoWt
      = (30 + c) * (deltaProdK K * chi).coeff rhoWt - 30 * (deltaProdK K * chi).coeff rhoWt := by ring
    _ = 0 := by rw [← heval, sub_self]

noncomputable def mapQtoC_addHom : LaurentK ℚ →+ LaurentK ℂ where
  toFun p := p.coeff.sum fun e c => (AddMonoidAlgebra.single e (c : ℂ) : LaurentK ℂ)
  map_zero' := @Finsupp.sum_zero_index Wt ℚ (LaurentK ℂ) _ _ _
  map_add' p q := by
    change (p.coeff + q.coeff).sum _ = _
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun e c1 c2 => by
      rw [Rat.cast_add, AddMonoidAlgebra.single_add])

lemma mapQtoC_addHom_single (e : Wt) (c : ℚ) :
    mapQtoC_addHom (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single e (c : ℂ) := by
  change (Finsupp.single e c).sum (fun e' c' => (AddMonoidAlgebra.single e' (c' : ℂ) : LaurentK ℂ)) = _
  exact Finsupp.sum_single_index (by simp)

noncomputable def mapQtoC : LaurentK ℚ →+* LaurentK ℂ where
  toFun := mapQtoC_addHom
  map_zero' := mapQtoC_addHom.map_zero
  map_one' := by
    change mapQtoC_addHom (AddMonoidAlgebra.single 0 1) = AddMonoidAlgebra.single 0 1
    rw [mapQtoC_addHom_single, Rat.cast_one]
  map_add' := mapQtoC_addHom.map_add
  map_mul' p q := by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p1 p2 h1 h2 => rw [add_mul, map_add, map_add, add_mul, h1, h2]
    | single e1 c1 =>
      induction q using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add q1 q2 h1 h2 => rw [mul_add, map_add, map_add, mul_add, h1, h2]
      | single e2 c2 =>
        rw [AddMonoidAlgebra.single_mul_single, mapQtoC_addHom_single, mapQtoC_addHom_single,
            mapQtoC_addHom_single, AddMonoidAlgebra.single_mul_single, Rat.cast_mul]

lemma mapQtoC_single (e : Wt) (c : ℚ) :
    mapQtoC (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single e (c : ℂ) :=
  mapQtoC_addHom_single e c

lemma coeff_mapQtoC (p : LaurentK ℚ) (e : Wt) :
    (mapQtoC p).coeff e = ((p.coeff e : ℚ) : ℂ) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, coeffK_zero, coeffK_zero, Rat.cast_zero]
  | add f g hf hg => rw [map_add, coeffK_add, coeffK_add, hf, hg, Rat.cast_add]
  | single e' c =>
    rw [mapQtoC_single, coeffK_single, coeffK_single]
    by_cases h : e' = e <;> simp [h]

lemma mapQtoC_zMono (e : Wt) : mapQtoC (zMonoK ℚ e) = zMonoK ℂ e := by
  unfold zMonoK; rw [mapQtoC_single, Rat.cast_one]

lemma mapQtoC_deltaProd : mapQtoC (deltaProdK ℚ) = deltaProdK ℂ := by
  have hprod : ∀ (S : Finset PosRootIdx),
      mapQtoC (∏ r ∈ S, (zMonoK ℚ (posRootWt r) - 1)) = ∏ r ∈ S, (zMonoK ℂ (posRootWt r) - 1) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, map_one]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, map_mul, map_sub, mapQtoC_zMono, map_one, ih, Finset.prod_insert ha]
  unfold deltaProdK
  rw [map_mul, mapQtoC_zMono, hprod]

/-! ### Part 4: Complete Reducibility, Weight Spaces, Casimir Eigenvalue, and Character Bridge -/

def IsSpSub (m : ℕ) (W : Submodule ℂ (TSpace m)) : Prop :=
  ∀ (s : SpBasisIdx) {F : TSpace m}, F ∈ W → lieAct m (spBasisC s) F ∈ W

noncomputable def tInner (m : ℕ) (F G : TSpace m) : ℂ :=
  ∑ f : Fin m → Idx, star (F f) * G f

lemma tInner_self_eq_zero (m : ℕ) (F : TSpace m) : tInner m F F = 0 ↔ F = 0 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp only [tInner, Complex.re_sum, Complex.zero_re] at hre
    have hnorm : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
      intro z; simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]; ring
    simp_rw [hnorm] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => Complex.normSq_nonneg (F f))).mp hre
    funext f; exact Complex.normSq_eq_zero.mp (hall f (Finset.mem_univ f))
  · rintro rfl; simp [tInner]

noncomputable def orthComp (m : ℕ) (U : Submodule ℂ (TSpace m)) : Submodule ℂ (TSpace m) where
  carrier := { G | ∀ F ∈ U, tInner m F G = 0 }
  zero_mem' := by intro F _; simp [tInner]
  add_mem' := by
    intro G1 G2 h1 h2 F hF
    change tInner m F (G1 + G2) = 0
    have : tInner m F (G1 + G2) = tInner m F G1 + tInner m F G2 := by
      simp only [tInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [this, h1 F hF, h2 F hF, add_zero]
  smul_mem' := by
    intro c G hG F hF
    change tInner m F (c • G) = 0
    have : tInner m F (c • G) = c * tInner m F G := by
      simp only [tInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [this, hG F hF, mul_zero]

lemma inf_orthComp_eq_bot (m : ℕ) (U : Submodule ℂ (TSpace m)) : U ⊓ orthComp m U = ⊥ := by
  ext F; simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hU, hO⟩ => (tInner_self_eq_zero m F).mp (hO F hU), ?_⟩
  rintro rfl; exact ⟨U.zero_mem, (orthComp m U).zero_mem⟩

lemma sup_orthComp_eq_top (m : ℕ) (U : Submodule ℂ (TSpace m)) : U ⊔ orthComp m U = ⊤ := by
  let b := Module.finBasis ℂ U
  let Φ : TSpace m →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun G i => tInner m (b i).1 G
      map_add' := fun G1 G2 => by funext i; simp [tInner, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c G => by
        funext i; simp only [tInner, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by ring }
  have hker : LinearMap.ker Φ = orthComp m U := by
    ext G; rw [LinearMap.mem_ker]
    constructor
    · intro hG F hF
      have hrepr : (⟨F, hF⟩ : U) = ∑ i : Fin (Module.finrank ℂ U), (b.repr ⟨F, hF⟩ i) • b i :=
        (b.sum_repr ⟨F, hF⟩).symm
      have hF_eq : F = ∑ i : Fin (Module.finrank ℂ U), (b.repr ⟨F, hF⟩ i) • (b i).1 := by
        have hv := congrArg Subtype.val hrepr; dsimp only at hv
        rw [AddSubmonoidClass.coe_finsetSum] at hv; exact hv
      rw [hF_eq]
      have hlinL : ∀ (S : Finset (Fin (Module.finrank ℂ U))) (c : Fin (Module.finrank ℂ U) → ℂ),
          tInner m (∑ i ∈ S, c i • (b i).1) G = ∑ i ∈ S, star (c i) * tInner m (b i).1 G := by
        intro S c; induction S using Finset.induction_on with
        | empty => simp [tInner]
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha]
          have hstep : tInner m (c a • (b a).1 + ∑ i ∈ S, c i • (b i).1) G =
              star (c a) * tInner m (b a).1 G + tInner m (∑ i ∈ S, c i • (b i).1) G := by
            simp only [tInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
              add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun f _ => by ring
          rw [hstep, ih, Finset.sum_insert ha]
      rw [hlinL]; refine Finset.sum_eq_zero fun i _ => ?_
      have hi : Φ G i = 0 := congrFun hG i
      change star _ * Φ G i = 0; rw [hi, mul_zero]
    · intro hO; funext i; exact hO (b i).1 (b i).2
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at hrk
  have hle_range : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ U := by
    calc Module.finrank ℂ (LinearMap.range Φ)
        ≤ Module.finrank ℂ (Fin (Module.finrank ℂ U) → ℂ) := Submodule.finrank_le _
      _ = Module.finrank ℂ U := by simp
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (orthComp m U)
  rw [inf_orthComp_eq_bot, finrank_bot, add_zero] at hsup
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _); omega

lemma tInner_slotAct_int (m : ℕ) (r : Fin m) (M : Matrix Idx Idx ℤ) (F G : TSpace m) :
    tInner m (slotAct m r (toMatC M) F) G = tInner m F (slotAct m r (toMatC M.transpose) G) := by
  simp only [tInner, slotAct, LinearMap.coe_mk, AddHom.coe_mk, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let σ : Equiv.Perm ((Fin m → Idx) × Idx) :=
    { toFun := fun p => (Function.update p.1 r p.2, p.1 r)
      invFun := fun p => (Function.update p.1 r p.2, p.1 r)
      left_inv := fun ⟨f, b⟩ => by
        dsimp
        have h1 : Function.update (Function.update f r b) r (f r) = f := by
          rw [Function.update_idem, Function.update_eq_self]
        rw [h1, Function.update_self]
      right_inv := fun ⟨f, b⟩ => by
        dsimp
        have h1 : Function.update (Function.update f r b) r (f r) = f := by
          rw [Function.update_idem, Function.update_eq_self]
        rw [h1, Function.update_self] }
  rw [← Equiv.Perm.sum_comp σ Finset.univ _ (by simp)]
  refine Finset.sum_congr rfl fun ⟨f, b⟩ _ => ?_
  dsimp only [σ, Equiv.coe_fn_mk]
  have h1 : Function.update (Function.update f r b) r (f r) = f := by
    rw [Function.update_idem, Function.update_eq_self]
  rw [Function.update_self, h1, star_mul']
  have hM : toMatC M b (f r) = ((M b (f r) : ℤ) : ℂ) := rfl
  have hMt : toMatC M.transpose (f r) b = ((M b (f r) : ℤ) : ℂ) := rfl
  rw [hM, hMt]
  have hint : star ((M b (f r) : ℤ) : ℂ) = ((M b (f r) : ℤ) : ℂ) := star_intCast _
  rw [hint]; ring

lemma tInner_lieAct_int (m : ℕ) (M : Matrix Idx Idx ℤ) (F G : TSpace m) :
    tInner m (lieAct m (toMatC M) F) G = tInner m F (lieAct m (toMatC M.transpose) G) := by
  have hsumL : ∀ (S : Finset (Fin m)) (H : Fin m → TSpace m),
      tInner m (∑ r ∈ S, H r) G = ∑ r ∈ S, tInner m (H r) G := by
    intro S H; induction S using Finset.induction_on with
    | empty => simp [tInner]
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha, tInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib] at ih ⊢
      rw [ih]
  have hsumR : ∀ (S : Finset (Fin m)) (H : Fin m → TSpace m),
      tInner m F (∑ r ∈ S, H r) = ∑ r ∈ S, tInner m F (H r) := by
    intro S H; induction S using Finset.induction_on with
    | empty => simp [tInner]
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha, tInner, Pi.add_apply, mul_add, Finset.sum_add_distrib] at ih ⊢
      rw [ih]
  unfold lieAct
  rw [LinearMap.sum_apply, LinearMap.sum_apply, hsumL, hsumR]
  refine Finset.sum_congr rfl fun r _ => tInner_slotAct_int m r M F G

lemma isSpSub_orthComp {m : ℕ} {U : Submodule ℂ (TSpace m)} (hU : IsSpSub m U) :
    IsSpSub m (orthComp m U) := by
  intro s G hG F hF
  have h2 : spTranspose (spTranspose s) = s := by cases s with | inl _ => rfl | inr k => cases k <;> rfl
  have hmat : spBasisC s = toMatC (spBasisZ (spTranspose s)).transpose := by
    unfold spBasisC; rw [spBasisZ_transpose, h2]
  change tInner m F (lieAct m (spBasisC s) G) = 0
  rw [hmat, ← tInner_lieAct_int]
  exact hG _ (hU (spTranspose s) hF)

lemma isSpSub_inf {m : ℕ} {U W : Submodule ℂ (TSpace m)} (hU : IsSpSub m U) (hW : IsSpSub m W) :
    IsSpSub m (U ⊓ W) :=
  fun s _ ⟨h1, h2⟩ => ⟨hU s h1, hW s h2⟩

def coordWt (i : Fin 4) : Idx → ℤ
  | Sum.inl j => if j = i then 1 else 0
  | Sum.inr j => if j = i then -1 else 0

def wtOf {m : ℕ} (f : Fin m → Idx) : Wt := fun i => ∑ r : Fin m, coordWt i (f r)

lemma cartanZ_apply_bool : ∀ (i : Fin 4) (a b : Fin 4 ⊕ Fin 4),
    decide (cartanZ i a b = if a = b then coordWt i a else 0) = true := by decide

lemma cartanZ_apply (i : Fin 4) (a b : Idx) :
    cartanZ i a b = if a = b then coordWt i a else 0 :=
  of_decide_eq_true (cartanZ_apply_bool i a b)

lemma lieAct_cartan_apply (m : ℕ) (i : Fin 4) (F : TSpace m) (f : Fin m → Idx) :
    (lieAct m (cartanC i) F) f = (wtOf f i : ℂ) * F f := by
  unfold lieAct
  have hsum : ∀ (S : Finset (Fin m)) (H : Fin m → TSpace m), (∑ r ∈ S, H r) f = ∑ r ∈ S, H r f := by
    intro S H; induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih => rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [LinearMap.sum_apply, hsum]
  have hslot : ∀ r : Fin m, (slotAct m r (cartanC i) F) f = (coordWt i (f r) : ℂ) * F f := by
    intro r
    simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk, cartanC, toMatC, RingHom.mapMatrix_apply,
      Matrix.map_apply, cartanZ_apply]
    have hterm : ∀ b : Idx, ((Int.castRingHom ℂ) (if f r = b then coordWt i (f r) else 0)) *
        F (Function.update f r b) = if b = f r then (coordWt i (f r) : ℂ) * F f else 0 := by
      intro b; by_cases hb : b = f r
      · subst hb; simp
      · rw [if_neg (Ne.symm hb), if_neg hb, map_zero, zero_mul]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
  simp_rw [hslot, ← Finset.sum_mul, wtOf, Int.cast_sum]

def wtRange (m : ℕ) : List ℤ :=
  (List.range (2 * m + 1)).map fun u : ℕ => (u : ℤ) - (m : ℤ)

lemma wtOf_mem_wtRange {m : ℕ} (f : Fin m → Idx) (i : Fin 4) : wtOf f i ∈ wtRange m := by
  have h1 : ∀ r : Fin m, -(1 : ℤ) ≤ coordWt i (f r) ∧ coordWt i (f r) ≤ 1 := by
    intro r; cases f r <;> (dsimp [coordWt]; split_ifs <;> omega)
  have hlow : -(m : ℤ) ≤ wtOf f i := by
    unfold wtOf
    calc -(m : ℤ) = ∑ _ : Fin m, (-(1 : ℤ)) := by simp
      _ ≤ ∑ r : Fin m, coordWt i (f r) := Finset.sum_le_sum fun r _ => (h1 r).1
  have hhigh : wtOf f i ≤ (m : ℤ) := by
    unfold wtOf
    calc ∑ r : Fin m, coordWt i (f r) ≤ ∑ _ : Fin m, (1 : ℤ) := Finset.sum_le_sum fun r _ => (h1 r).2
      _ = (m : ℤ) := by simp
  rw [wtRange, List.mem_map]
  refine ⟨(wtOf f i + (m : ℤ)).toNat, by rw [List.mem_range]; omega, by omega⟩

noncomputable def projCoord (m : ℕ) (i : Fin 4) (k : ℤ) : Module.End ℂ (TSpace m) :=
  ((((wtRange m).filter (fun c => decide (c ≠ k))).map fun c : ℤ =>
    ((1 / ((k : ℂ) - (c : ℂ))) • (lieAct m (cartanC i) - (c : ℂ) • (1 : Module.End ℂ (TSpace m))))).prod)

lemma projCoord_apply (m : ℕ) (i : Fin 4) (k : ℤ) (F : TSpace m) (f : Fin m → Idx) :
    (projCoord m i k F) f = if wtOf f i = k then F f else 0 := by
  have hlist : ∀ (L : List ℤ) (G : TSpace m),
      ((((L.map fun c : ℤ =>
        ((1 / ((k : ℂ) - (c : ℂ))) • (lieAct m (cartanC i) - (c : ℂ) • (1 : Module.End ℂ (TSpace m))))).prod) G) f) =
        ((L.map fun c : ℤ => (((wtOf f i : ℂ) - (c : ℂ)) / ((k : ℂ) - (c : ℂ)))).prod) * G f := by
    intro L; induction L with
    | nil => intro G; simp
    | cons c L' ih =>
      intro G
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.smul_apply,
        LinearMap.sub_apply, Module.End.one_apply, Pi.smul_apply, Pi.sub_apply, lieAct_cartan_apply,
        ih, smul_eq_mul]; ring
  unfold projCoord; rw [hlist]
  by_cases hwk : wtOf f i = k
  · rw [if_pos hwk]
    have hprod1 : ((List.filter (fun c => decide (c ≠ k)) (wtRange m)).map fun c : ℤ =>
        (((wtOf f i : ℂ) - (c : ℂ)) / ((k : ℂ) - (c : ℂ)))).prod = 1 := by
      rw [hwk]; apply List.prod_eq_one; intro x hx
      rw [List.mem_map] at hx; obtain ⟨c, hc, rfl⟩ := hx
      rw [List.mem_filter, decide_eq_true_eq] at hc
      have hne : (k : ℂ) - (c : ℂ) ≠ 0 := sub_ne_zero.mpr fun h => hc.2 (Int.cast_injective h.symm)
      exact div_self hne
    rw [hprod1, one_mul]
  · rw [if_neg hwk]
    have hmem0 : (0 : ℂ) ∈ ((List.filter (fun c => decide (c ≠ k)) (wtRange m)).map fun c : ℤ =>
        (((wtOf f i : ℂ) - (c : ℂ)) / ((k : ℂ) - (c : ℂ)))) := by
      rw [List.mem_map]; refine ⟨wtOf f i, ?_, by simp⟩
      rw [List.mem_filter, decide_eq_true_eq]; exact ⟨wtOf_mem_wtRange f i, hwk⟩
    rw [List.prod_eq_zero hmem0, zero_mul]

lemma projCoord_mem {m : ℕ} {W : Submodule ℂ (TSpace m)} (hW : IsSpSub m W)
    (i : Fin 4) (k : ℤ) {F : TSpace m} (hF : F ∈ W) : projCoord m i k F ∈ W := by
  have hlist : ∀ (L : List ℤ) {G : TSpace m}, G ∈ W →
      (((L.map fun c : ℤ =>
        ((1 / ((k : ℂ) - (c : ℂ))) • (lieAct m (cartanC i) - (c : ℂ) • (1 : Module.End ℂ (TSpace m))))).prod) G) ∈ W := by
    intro L; induction L with
    | nil => intro G hG; simpa using hG
    | cons c L' ih =>
      intro G hG
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.smul_apply,
        LinearMap.sub_apply, Module.End.one_apply]
      exact W.smul_mem _ (W.sub_mem (hW (Sum.inl i) (ih hG)) (W.smul_mem _ (ih hG)))
  exact hlist _ hF

noncomputable def projWt (m : ℕ) (μ : Wt) : Module.End ℂ (TSpace m) :=
  projCoord m 0 (μ 0) * projCoord m 1 (μ 1) * projCoord m 2 (μ 2) * projCoord m 3 (μ 3)

lemma projWt_apply (m : ℕ) (μ : Wt) (F : TSpace m) (f : Fin m → Idx) :
    (projWt m μ F) f = if wtOf f = μ then F f else 0 := by
  unfold projWt; simp only [Module.End.mul_apply, projCoord_apply]
  by_cases h : wtOf f = μ
  · rw [if_pos h, if_pos (congrFun h 0), if_pos (congrFun h 1), if_pos (congrFun h 2), if_pos (congrFun h 3)]
  · rw [if_neg h]
    by_cases h0 : wtOf f 0 = μ 0
    · rw [if_pos h0]
      by_cases h1 : wtOf f 1 = μ 1
      · rw [if_pos h1]
        by_cases h2 : wtOf f 2 = μ 2
        · rw [if_pos h2]
          have h3 : wtOf f 3 ≠ μ 3 := by intro h3; apply h; ext j; fin_cases j <;> assumption
          rw [if_neg h3]
        · rw [if_neg h2]
      · rw [if_neg h1]
    · rw [if_neg h0]

lemma projWt_mem {m : ℕ} {W : Submodule ℂ (TSpace m)} (hW : IsSpSub m W)
    (μ : Wt) {F : TSpace m} (hF : F ∈ W) : projWt m μ F ∈ W := by
  unfold projWt; simp only [Module.End.mul_apply]
  exact projCoord_mem hW 0 _ (projCoord_mem hW 1 _ (projCoord_mem hW 2 _ (projCoord_mem hW 3 _ hF)))

noncomputable def WeightSpace (m : ℕ) (μ : Wt) : Submodule ℂ (TSpace m) where
  carrier := { F | ∀ f : Fin m → Idx, wtOf f ≠ μ → F f = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {F G} hF hG f hf => by simp [hF f hf, hG f hf]
  smul_mem' := fun c {F} hF f hf => by simp [hF f hf]

lemma mem_weightSpace_iff (m : ℕ) (μ : Wt) (F : TSpace m) :
    F ∈ WeightSpace m μ ↔ projWt m μ F = F := by
  constructor
  · intro hF; funext f; rw [projWt_apply]
    by_cases h : wtOf f = μ <;> [rw [if_pos h]; rw [if_neg h, hF f h]]
  · intro hproj f hf; rw [← hproj, projWt_apply, if_neg hf]

lemma projWt_mem_weightSpace (m : ℕ) (μ : Wt) (F : TSpace m) :
    projWt m μ F ∈ WeightSpace m μ := fun f hf => by rw [projWt_apply, if_neg hf]

lemma lieAct_cartan_on_weightSpace {m : ℕ} {μ : Wt} {F : TSpace m}
    (hF : F ∈ WeightSpace m μ) (i : Fin 4) :
    lieAct m (cartanC i) F = (μ i : ℂ) • F := by
  funext f; rw [lieAct_cartan_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : wtOf f = μ <;> [rw [h]; rw [hF f h, mul_zero, mul_zero]]

lemma weightSpace_disjoint {m : ℕ} {μ ν : Wt} (hne : μ ≠ ν) :
    WeightSpace m μ ⊓ WeightSpace m ν = ⊥ := by
  ext F; simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨h1, h2⟩ => funext fun f => ?_, fun h => by subst h; exact ⟨(WeightSpace m μ).zero_mem, (WeightSpace m ν).zero_mem⟩⟩
  by_cases hf : wtOf f = μ <;> [exact h2 f (hf ▸ hne); exact h1 f hf]

noncomputable def boxWt (m : ℕ) : Finset Wt :=
  Fintype.piFinset fun _ : Fin 4 => (wtRange m).toFinset

lemma wtOf_mem_boxWt {m : ℕ} (f : Fin m → Idx) : wtOf f ∈ boxWt m := by
  rw [boxWt, Fintype.mem_piFinset]; intro i; rw [List.mem_toFinset]; exact wtOf_mem_wtRange f i

lemma zero_mem_boxWt (m : ℕ) : (0 : Wt) ∈ boxWt m := by
  rw [boxWt, Fintype.mem_piFinset]; intro i; rw [List.mem_toFinset, wtRange, List.mem_map]
  exact ⟨m, by rw [List.mem_range]; omega, by simp⟩

lemma weightSpace_eq_bot_of_not_mem {m : ℕ} {μ : Wt} (hμ : μ ∉ boxWt m) :
    WeightSpace m μ = ⊥ := by
  ext F; simp only [Submodule.mem_bot]
  refine ⟨fun hF => funext fun f => hF f (fun heq => hμ (heq ▸ wtOf_mem_boxWt f)), ?_⟩
  rintro rfl; exact (WeightSpace m μ).zero_mem

lemma sum_projWt_boxWt (m : ℕ) (F : TSpace m) :
    ∑ μ ∈ boxWt m, projWt m μ F = F := by
  classical
  funext f
  have hsum : ∀ (S : Finset Wt) (H : Wt → TSpace m), (∑ μ ∈ S, H μ) f = ∑ μ ∈ S, H μ f := by
    intro S H; induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih => rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]; simp_rw [projWt_apply]
  rw [Finset.sum_ite_eq (boxWt m) (wtOf f), if_pos (wtOf_mem_boxWt f)]

/-! ### Casimir Commutativity and Root / Reflection Weight Shifts -/

def sympPairZ (p q : Idx) : Matrix Idx Idx ℤ :=
  eMatZ p q + Matrix.J (Fin 4) ℤ * eMatZ q p * Matrix.J (Fin 4) ℤ

noncomputable def sympPairC (p q : Idx) : Matrix Idx Idx ℂ := toMatC (sympPairZ p q)

lemma sympPair_inl_inl : ∀ i j : Fin 4, sympPairZ (Sum.inl i) (Sum.inl j) = diffRootZ i j := by decide
lemma sympPair_inr_inr : ∀ i j : Fin 4, sympPairZ (Sum.inr j) (Sum.inr i) = -diffRootZ i j := by decide
lemma sympPair_inl_inr : ∀ i j : Fin 4, sympPairZ (Sum.inl i) (Sum.inr j) = sumPosZ i j := by decide
lemma sympPair_inr_inl : ∀ i j : Fin 4, sympPairZ (Sum.inr i) (Sum.inl j) = sumNegZ i j := by decide
lemma diffRoot_diag : ∀ i : Fin 4, diffRootZ i i = cartanZ i := by decide
lemma sumPos_diag : ∀ i : Fin 4, sumPosZ i i = (2 : ℤ) • longPosZ i := by decide
lemma sumNeg_diag : ∀ i : Fin 4, sumNegZ i i = (2 : ℤ) • longNegZ i := by decide
lemma sumPos_comm : ∀ i j : Fin 4, sumPosZ i j = sumPosZ j i := by decide
lemma sumNeg_comm : ∀ i j : Fin 4, sumNegZ i j = sumNegZ j i := by decide
lemma negRoot_diff : ∀ p : Fin 6, negRootZ (Sum.inl p) = diffRootZ (upperPairs p).2 (upperPairs p).1 := by decide
lemma negRoot_sum : ∀ p : Fin 6, negRootZ (Sum.inr (Sum.inl p)) = sumNegZ (upperPairs p).1 (upperPairs p).2 := by decide
lemma negRoot_long : ∀ i : Fin 4, negRootZ (Sum.inr (Sum.inr i)) = longNegZ i := by decide
lemma casimirWt_comm_pos_neg :
    ∀ r : PosRootIdx,
      casimirWt r • (posRootZ r * negRootZ r - negRootZ r * posRootZ r) =
        ∑ j : Fin 4, (posRootWt r j) • cartanZ j := by decide

lemma mul_eMatZ (Y : Matrix Idx Idx ℤ) (p q : Idx) :
    Y * eMatZ p q = ∑ u : Idx, (Y u p) • eMatZ u q := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have h1 : ∑ x ∈ Finset.univ.erase p, Y a x * eMatZ p q x b = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [eMatZ, Finset.ne_of_mem_erase hx]
  have h2 : ∑ u ∈ Finset.univ.erase a, ((Y u p) • eMatZ u q) a b = 0 :=
    Finset.sum_eq_zero fun u hu => by
      rw [Matrix.smul_apply]; simp [eMatZ, (Finset.ne_of_mem_erase hu).symm]
  rw [h1, h2, add_zero, add_zero, Matrix.smul_apply, zsmul_eq_mul]
  by_cases hbq : b = q <;> simp [eMatZ, hbq]

lemma eMatZ_mul (Y : Matrix Idx Idx ℤ) (p q : Idx) :
    eMatZ p q * Y = ∑ v : Idx, (Y q v) • eMatZ p v := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  have h1 : ∑ x ∈ Finset.univ.erase q, eMatZ p q a x * Y x b = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [eMatZ, Finset.ne_of_mem_erase hx]
  have h2 : ∑ v ∈ Finset.univ.erase b, ((Y q v) • eMatZ p v) a b = 0 :=
    Finset.sum_eq_zero fun v hv => by
      rw [Matrix.smul_apply]; simp [eMatZ, (Finset.ne_of_mem_erase hv).symm]
  rw [h1, h2, add_zero, add_zero, Matrix.smul_apply, zsmul_eq_mul]
  by_cases hap : a = p <;> simp [eMatZ, hap]

lemma bracket_sympPairZ (s : SpBasisIdx) (p q : Idx) :
    spBasisZ s * sympPairZ p q - sympPairZ p q * spBasisZ s =
      (∑ u : Idx, (spBasisZ s u p) • sympPairZ u q) -
      (∑ v : Idx, (spBasisZ s q v) • sympPairZ p v) := by
  set Y := spBasisZ s
  set J := Matrix.J (Fin 4) ℤ
  have hYJ : Y * J = -(J * Y.transpose) := eq_neg_of_add_eq_zero_left (spBasisZ_symplectic s)
  have hJY : J * Y = -(Y.transpose * J) := eq_neg_of_add_eq_zero_left (spBasisZ_symplectic_left s)
  have h2 : Y * (J * eMatZ q p * J) - (J * eMatZ q p * J) * Y =
      J * (eMatZ q p * Y.transpose - Y.transpose * eMatZ q p) * J := by
    calc Y * (J * eMatZ q p * J) - (J * eMatZ q p * J) * Y
        = (Y * J) * eMatZ q p * J - J * eMatZ q p * (J * Y) := by simp only [Matrix.mul_assoc]
      _ = -(J * Y.transpose * eMatZ q p * J) - -(J * eMatZ q p * Y.transpose * J) := by
            rw [hYJ, hJY]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = J * (eMatZ q p * Y.transpose - Y.transpose * eMatZ q p) * J := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  unfold sympPairZ
  calc Y * (eMatZ p q + J * eMatZ q p * J) - (eMatZ p q + J * eMatZ q p * J) * Y
      = (Y * eMatZ p q - eMatZ p q * Y) + (Y * (J * eMatZ q p * J) - (J * eMatZ q p * J) * Y) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
    _ = (∑ u : Idx, (Y u p) • eMatZ u q - ∑ v : Idx, (Y q v) • eMatZ p v) +
        J * (∑ u : Idx, (Y.transpose p u) • eMatZ q u - ∑ v : Idx, (Y.transpose v q) • eMatZ v p) * J := by
          rw [mul_eMatZ Y p q, eMatZ_mul Y p q, h2, eMatZ_mul Y.transpose q p, mul_eMatZ Y.transpose q p]
    _ = (∑ u : Idx, (Y u p) • (eMatZ u q + J * eMatZ q u * J)) -
        (∑ v : Idx, (Y q v) • (eMatZ p v + J * eMatZ v p * J)) := by
          simp only [Matrix.transpose_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_add, Finset.sum_add_distrib]; abel

noncomputable def casimirOp (m : ℕ) : Module.End ℂ (TSpace m) :=
  (∑ j : Fin 4, lieAct m (cartanC j) * lieAct m (cartanC j)) +
  (∑ r : PosRootIdx, (casimirWt r : ℂ) •
    (lieAct m (posRootC r) * lieAct m (negRootC r) + lieAct m (negRootC r) * lieAct m (posRootC r)))

lemma sum_fin4_pairs {M : Type*} [AddCommMonoid M] (g : Fin 4 → Fin 4 → M) :
    (∑ i : Fin 4, ∑ j : Fin 4, g i j) =
      (∑ i : Fin 4, g i i) +
      (∑ p : Fin 6, g (upperPairs p).1 (upperPairs p).2) +
      (∑ p : Fin 6, g (upperPairs p).2 (upperPairs p).1) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, upperPairs]; abel

lemma two_casimirOp_eq_sympPair (m : ℕ) :
    (2 : ℂ) • casimirOp m =
      ∑ p : Idx, ∑ q : Idx, lieAct m (sympPairC p q) * lieAct m (sympPairC q p) := by
  let φ : Matrix Idx Idx ℤ → Matrix Idx Idx ℤ → Module.End ℂ (TSpace m) :=
    fun U V => lieAct m (toMatC U) * lieAct m (toMatC V)
  have hL : ∀ (c : ℤ) X Y, φ (c • X) Y = (c : ℂ) • φ X Y := by
    intro c X Y; dsimp [φ]; rw [toMatC_zsmul, lieAct_smul, Algebra.smul_mul_assoc]
  have hR : ∀ (c : ℤ) X Y, φ X (c • Y) = (c : ℂ) • φ X Y := by
    intro c X Y; dsimp [φ]; rw [toMatC_zsmul, lieAct_smul, Algebra.mul_smul_comm]
  have hneg : ∀ X Y, φ (-X) (-Y) = φ X Y := by
    intro X Y
    have h1 : (-X : Matrix Idx Idx ℤ) = (-1 : ℤ) • X := by simp
    have h2 : (-Y : Matrix Idx Idx ℤ) = (-1 : ℤ) • Y := by simp
    rw [h1, h2, hL, hR, smul_smul]; norm_num
  change (2 : ℂ) • casimirOp m = ∑ p : Idx, ∑ q : Idx, φ (sympPairZ p q) (sympPairZ q p)
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib,
    sympPair_inl_inl, sympPair_inl_inr, sympPair_inr_inl]
  have hinr : ∀ i j : Fin 4, φ (sympPairZ (Sum.inr i) (Sum.inr j)) (sympPairZ (Sum.inr j) (Sum.inr i)) =
      φ (diffRootZ j i) (diffRootZ i j) := by
    intro i j; rw [sympPair_inr_inr j i, sympPair_inr_inr i j, hneg]
  simp_rw [hinr]
  rw [sum_fin4_pairs (fun i j => φ (diffRootZ i j) (diffRootZ j i)),
      sum_fin4_pairs (fun i j => φ (sumPosZ i j) (sumNegZ j i)),
      sum_fin4_pairs (fun i j => φ (sumNegZ i j) (sumPosZ j i)),
      sum_fin4_pairs (fun i j => φ (diffRootZ j i) (diffRootZ i j))]
  simp only [diffRoot_diag, sumPos_diag, sumNeg_diag, sumPos_comm, sumNeg_comm, hL, hR, smul_smul,
    ← Finset.smul_sum]
  unfold casimirOp
  simp only [Fintype.sum_sum_type, posRootC, negRootC, cartanC, posRootZ, casimirWt,
    negRoot_diff, negRoot_sum, negRoot_long, Int.cast_one, Int.cast_ofNat, one_smul]
  dsimp [φ]
  simp only [Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_smul]
  norm_num; module

lemma casimirOp_comm (m : ℕ) (s : SpBasisIdx) :
    Commute (casimirOp m) (lieAct m (spBasisC s)) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  suffices h2 : (2 : ℂ) • (lieAct m (spBasisC s) * casimirOp m - casimirOp m * lieAct m (spBasisC s)) = 0 by
    have hne : (2 : ℂ) ≠ 0 := by norm_num
    have h0 := (smul_eq_zero.mp h2).resolve_left hne
    rw [← neg_eq_zero, neg_sub]; exact h0
  rw [smul_sub, ← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, two_casimirOp_eq_sympPair]
  set Y := lieAct m (spBasisC s)
  set L : Idx → Idx → Module.End ℂ (TSpace m) := fun p q => lieAct m (sympPairC p q)
  have hbr : ∀ p q : Idx, Y * L p q - L p q * Y =
      (∑ u : Idx, (spBasisZ s u p : ℂ) • L u q) -
      (∑ v : Idx, (spBasisZ s q v : ℂ) • L p v) := by
    intro p q; dsimp [Y, L, spBasisC, sympPairC]
    rw [← lieAct_bracket, ← map_mul, ← map_mul, ← map_sub, bracket_sympPairZ s p q,
        map_sub, map_sum, map_sum, lieAct_sub, lieAct_finset_sum, lieAct_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by rw [toMatC_zsmul, lieAct_smul]
    · refine Finset.sum_congr rfl fun v _ => by rw [toMatC_zsmul, lieAct_smul]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hprod : ∀ p q : Idx, Y * (L p q * L q p) - (L p q * L q p) * Y =
      (Y * L p q - L p q * Y) * L q p + L p q * (Y * L q p - L q p * Y) := by
    intro p q; simp only [sub_mul, mul_sub, mul_assoc]; abel
  change (∑ p : Idx, ∑ q : Idx, (Y * (L p q * L q p) - (L p q * L q p) * Y)) = 0
  simp_rw [hprod, hbr, sub_mul, Finset.sum_mul, mul_sub, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have eq1 : (∑ p : Idx, ∑ q : Idx, ∑ u : Idx, (spBasisZ s u p : ℂ) • (L u q * L q p)) =
      (∑ p : Idx, ∑ q : Idx, ∑ v : Idx, (spBasisZ s p v : ℂ) • (L p q * L q v)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have eq2 : (∑ p : Idx, ∑ q : Idx, ∑ v : Idx, (spBasisZ s q v : ℂ) • (L p v * L q p)) =
      (∑ p : Idx, ∑ q : Idx, ∑ u : Idx, (spBasisZ s u q : ℂ) • (L p q * L u p)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [eq1, eq2]; abel

lemma posRootZ_wt_bool :
    ∀ (r : Fin 6 ⊕ Fin 6 ⊕ Fin 4) (a b : Fin 4 ⊕ Fin 4) (l : Fin 4),
      (decide (posRootZ r a b = 0) || decide (coordWt l a - coordWt l b = posRootWt r l)) = true := by
  decide

lemma posRootZ_wt (r : PosRootIdx) (a b : Idx) (hnz : posRootZ r a b ≠ 0) (l : Fin 4) :
    coordWt l a - coordWt l b = posRootWt r l := by
  have hb := posRootZ_wt_bool r a b l
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
  exact hb.resolve_left hnz

lemma lieAct_posRoot_weightSpace {m : ℕ} {μ : Wt} (r : PosRootIdx) {F : TSpace m}
    (hF : F ∈ WeightSpace m μ) :
    lieAct m (posRootC r) F ∈ WeightSpace m (μ + posRootWt r) := by
  intro f hf
  have hsum : ∀ (S : Finset (Fin m)) (H : Fin m → TSpace m), (∑ s ∈ S, H s) f = ∑ s ∈ S, H s f := by
    intro S H; induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih => rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]
  unfold lieAct; rw [LinearMap.sum_apply, hsum]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hnz : posRootZ r (f s) b = 0
  · have h0 : posRootC r (f s) b = 0 := by change ((posRootZ r (f s) b : ℤ) : ℂ) = 0; rw [hnz, Int.cast_zero]
    rw [h0, zero_mul]
  · have hwt : wtOf (Function.update f s b) ≠ μ := by
      intro hmu; apply hf; ext l
      have hdiff : wtOf f l - wtOf (Function.update f s b) l = coordWt l (f s) - coordWt l b := by
        unfold wtOf
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have heq : ∑ x ∈ Finset.univ.erase s, coordWt l (Function.update f s b x) =
            ∑ x ∈ Finset.univ.erase s, coordWt l (f x) :=
          Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [heq, Function.update_self]; ring
      have hsh := posRootZ_wt r (f s) b hnz l
      have hml := congrFun hmu l; dsimp at hml ⊢; omega
    rw [hF _ hwt, mul_zero]

lemma lieAct_negRoot_weightSpace {m : ℕ} {μ : Wt} (r : PosRootIdx) {F : TSpace m}
    (hF : F ∈ WeightSpace m μ) :
    lieAct m (negRootC r) F ∈ WeightSpace m (μ - posRootWt r) := by
  intro f hf
  have hsum : ∀ (S : Finset (Fin m)) (H : Fin m → TSpace m), (∑ s ∈ S, H s) f = ∑ s ∈ S, H s f := by
    intro S H; induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih => rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]
  unfold lieAct; rw [LinearMap.sum_apply, hsum]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [slotAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hnz : posRootZ r b (f s) = 0
  · have h0 : negRootC r (f s) b = 0 := by change ((posRootZ r b (f s) : ℤ) : ℂ) = 0; rw [hnz, Int.cast_zero]
    rw [h0, zero_mul]
  · have hwt : wtOf (Function.update f s b) ≠ μ := by
      intro hmu; apply hf; ext l
      have hdiff : wtOf f l - wtOf (Function.update f s b) l = coordWt l (f s) - coordWt l b := by
        unfold wtOf
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have heq : ∑ x ∈ Finset.univ.erase s, coordWt l (Function.update f s b x) =
            ∑ x ∈ Finset.univ.erase s, coordWt l (f x) :=
          Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [heq, Function.update_self]; ring
      have hsh := posRootZ_wt r b (f s) hnz l
      have hml := congrFun hmu l; dsimp at hml ⊢; omega
    rw [hF _ hwt, mul_zero]

def reflZ (i : Fin 4) : Matrix Idx Idx ℤ :=
  (1 + longPosZ i) * (1 - longNegZ i) * (1 + longPosZ i)

def reflInvZ (i : Fin 4) : Matrix Idx Idx ℤ :=
  (1 - longPosZ i) * (1 + longNegZ i) * (1 - longPosZ i)

lemma reflZ_mul_inv : ∀ i : Fin 4, reflInvZ i * reflZ i = 1 := by decide

lemma reflZ_wt_bool :
    ∀ (i : Fin 4) (a b : Fin 4 ⊕ Fin 4) (l : Fin 4),
      (decide (reflZ i a b = 0) || decide (coordWt l a = (if l = i then -1 else 1) * coordWt l b)) = true := by
  decide

lemma reflZ_wt (i : Fin 4) (a b : Idx) (hnz : reflZ i a b ≠ 0) (l : Fin 4) :
    coordWt l a = (if l = i then -1 else 1) * coordWt l b := by
  have hb := reflZ_wt_bool i a b l
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
  exact hb.resolve_left hnz

lemma matAct_transvection_mem {m : ℕ} {W : Submodule ℂ (TSpace m)} (hW : IsSpSub m W)
    (k : RootIdx) (t : ℂ) {F : TSpace m} (hF : F ∈ W) :
    matAct m (1 + t • rootC k) F ∈ W := by
  rw [matAct_transvection_exp, LinearMap.sum_apply]
  have hpow : ∀ d : ℕ, (lieAct m (rootC k) ^ d) F ∈ W := by
    intro d; induction d with
    | zero => simpa using hF
    | succ d' ih => rw [pow_succ', Module.End.mul_apply]; exact hW (Sum.inr k) ih
  refine Submodule.sum_mem W fun d _ => ?_
  rw [LinearMap.smul_apply]
  exact W.smul_mem _ (hpow d)

lemma matAct_refl_mem {m : ℕ} {W : Submodule ℂ (TSpace m)} (hW : IsSpSub m W)
    (i : Fin 4) {F : TSpace m} (hF : F ∈ W) :
    matAct m (toMatC (reflZ i)) F ∈ W := by
  obtain ⟨rP, hrP⟩ := exists_rootZ_longPos i
  obtain ⟨rN, hrN⟩ := exists_rootZ_longNeg i
  have hfac : toMatC (reflZ i) =
      (1 + (1 : ℂ) • rootC rP) * (1 + (-1 : ℂ) • rootC rN) * (1 + (1 : ℂ) • rootC rP) := by
    unfold reflZ rootC
    rw [← hrP, ← hrN]
    simp only [map_mul, map_add, map_sub, map_one, one_smul, neg_smul]
    rw [← sub_eq_add_neg]
  rw [hfac, matAct_mul, matAct_mul, Module.End.mul_apply, Module.End.mul_apply]
  exact matAct_transvection_mem hW rP 1 (matAct_transvection_mem hW rN (-1) (matAct_transvection_mem hW rP 1 hF))

lemma matAct_refl_weightSpace (m : ℕ) (i : Fin 4) (μ : Wt) {F : TSpace m}
    (hF : F ∈ WeightSpace m μ) :
    matAct m (toMatC (reflZ i)) F ∈ WeightSpace m (Function.update μ i (-μ i)) := by
  intro f hf
  simp only [matAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hFg : F g = 0
  · rw [hFg, mul_zero]
  · have hmu : wtOf g = μ := by by_contra hne; exact hFg (hF g hne)
    have hprod0 : ∏ r : Fin m, toMatC (reflZ i) (f r) (g r) = 0 := by
      by_contra hpnz
      apply hf; ext l
      have hall : ∀ r : Fin m, reflZ i (f r) (g r) ≠ 0 := by
        intro r hr0; apply hpnz
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        change ((reflZ i (f r) (g r) : ℤ) : ℂ) = 0; rw [hr0, Int.cast_zero]
      have hwl : wtOf f l = (if l = i then -1 else 1) * wtOf g l := by
        unfold wtOf; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => reflZ_wt i (f r) (g r) (hall r) l
      rw [hwl, hmu]
      by_cases hli : l = i
      · subst hli; simp
      · rw [if_neg hli, Function.update_of_ne hli, one_mul]
    rw [hprod0, zero_mul]

lemma weightSpace_refl_ne_bot {m : ℕ} {W : Submodule ℂ (TSpace m)} (hW : IsSpSub m W)
    (i : Fin 4) {μ : Wt} (hne : W ⊓ WeightSpace m μ ≠ ⊥) :
    W ⊓ WeightSpace m (Function.update μ i (-μ i)) ≠ ⊥ := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro hbot
  have hw_mem : matAct m (toMatC (reflZ i)) v ∈ W ⊓ WeightSpace m (Function.update μ i (-μ i)) :=
    ⟨matAct_refl_mem hW i hv_mem.1, matAct_refl_weightSpace m i μ hv_mem.2⟩
  rw [hbot, Submodule.mem_bot] at hw_mem
  have hback : matAct m (toMatC (reflInvZ i)) (matAct m (toMatC (reflZ i)) v) = v := by
    rw [← Module.End.mul_apply, ← matAct_mul, ← map_mul, reflZ_mul_inv, map_one, matAct_one, Module.End.one_apply]
  rw [hw_mem, map_zero] at hback
  exact hv_ne hback.symm

/-! ### Formal Character, Highest Weight, Trace Identity, and Strong Induction -/

noncomputable def ch (m : ℕ) (W : Submodule ℂ (TSpace m)) : LaurentK ℚ :=
  ∑ μ ∈ boxWt m, (Module.finrank ℂ ↥(W ⊓ WeightSpace m μ) : ℚ) • zMonoK ℚ μ

lemma ch_bot (m : ℕ) : ch m ⊥ = 0 := by
  unfold ch; refine Finset.sum_eq_zero fun μ _ => by rw [bot_inf_eq, finrank_bot, Nat.cast_zero, zero_smul]

lemma inf_weightSpace_sup {m : ℕ} {U V : Submodule ℂ (TSpace m)}
    (hU : IsSpSub m U) (hV : IsSpSub m V) (μ : Wt) :
    (U ⊔ V) ⊓ WeightSpace m μ = (U ⊓ WeightSpace m μ) ⊔ (V ⊓ WeightSpace m μ) := by
  apply le_antisymm
  · rintro x ⟨huv, hx_wt⟩
    rcases Submodule.mem_sup.mp huv with ⟨u, hu, v, hv, rfl⟩
    have hproj := (mem_weightSpace_iff m μ (u + v)).mp hx_wt
    rw [← hproj, map_add]
    exact Submodule.mem_sup.mpr ⟨projWt m μ u, ⟨projWt_mem hU μ hu, projWt_mem_weightSpace m μ u⟩,
      projWt m μ v, ⟨projWt_mem hV μ hv, projWt_mem_weightSpace m μ v⟩, rfl⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

lemma ch_sup_of_disjoint {m : ℕ} {U V : Submodule ℂ (TSpace m)}
    (hU : IsSpSub m U) (hV : IsSpSub m V) (hdisj : U ⊓ V = ⊥) :
    ch m (U ⊔ V) = ch m U + ch m V := by
  unfold ch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [inf_weightSpace_sup hU hV μ]
  have hd : (U ⊓ WeightSpace m μ) ⊓ (V ⊓ WeightSpace m μ) = ⊥ := by
    rw [eq_bot_iff]
    calc (U ⊓ WeightSpace m μ) ⊓ (V ⊓ WeightSpace m μ) ≤ U ⊓ V := inf_le_inf inf_le_left inf_le_left
      _ = ⊥ := hdisj
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ WeightSpace m μ) (V ⊓ WeightSpace m μ)
  rw [hd, finrank_bot, add_zero] at hfr
  rw [hfr, Nat.cast_add, add_smul]

lemma inf_lieInvariants_sup {m : ℕ} {U V : Submodule ℂ (TSpace m)}
    (hU : IsSpSub m U) (hV : IsSpSub m V) (hdisj : U ⊓ V = ⊥) :
    (U ⊔ V) ⊓ lieInvariants m = (U ⊓ lieInvariants m) ⊔ (V ⊓ lieInvariants m) := by
  apply le_antisymm
  · rintro x ⟨huv, hx_inv⟩
    rcases Submodule.mem_sup.mp huv with ⟨u, hu, v, hv, rfl⟩
    have hu_inv : u ∈ lieInvariants m := by
      rw [lieInvariants, Submodule.mem_iInf]; intro s; rw [LinearMap.mem_ker]
      have hs := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx_inv s)
      rw [map_add] at hs
      have hmem : lieAct m (spBasisC s) u ∈ U ⊓ V := by
        refine ⟨hU s hu, ?_⟩
        rw [eq_neg_of_add_eq_zero_left hs]; exact V.neg_mem (hV s hv)
      rw [hdisj, Submodule.mem_bot] at hmem; exact hmem
    have hv_inv : v ∈ lieInvariants m := by
      rw [lieInvariants, Submodule.mem_iInf]; intro s; rw [LinearMap.mem_ker]
      have hs := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx_inv s)
      have hus := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu_inv s)
      rw [map_add, hus, zero_add] at hs; exact hs
    exact Submodule.mem_sup.mpr ⟨u, ⟨hu, hu_inv⟩, v, ⟨hv, hv_inv⟩, rfl⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

lemma finrank_weightSpace (m : ℕ) (μ : Wt) :
    Module.finrank ℂ ↥(WeightSpace m μ) =
      (Finset.univ.filter (fun f : Fin m → Idx => wtOf f = μ)).card := by
  classical
  let e : ↥(WeightSpace m μ) ≃ₗ[ℂ] ({f : Fin m → Idx // wtOf f = μ} → ℂ) :=
    { toFun := fun F p => F.1 p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun f => if h : wtOf f = μ then g ⟨f, h⟩ else 0,
        fun f hf => dif_neg hf⟩
      left_inv := fun F => by
        ext f; dsimp
        by_cases h : wtOf f = μ
        · simp [h]
        · simp [h, F.2 f h]
      right_inv := fun g => by ext ⟨f, hf⟩; dsimp; exact dif_pos hf }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]

lemma ch_top (m : ℕ) : ch m ⊤ = sPoly ^ m := by
  classical
  unfold ch
  have h1 : ∀ μ ∈ boxWt m,
      (Module.finrank ℂ ↥((⊤ : Submodule ℂ (TSpace m)) ⊓ WeightSpace m μ) : ℚ) • zMonoK ℚ μ =
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Idx => wtOf f = μ), zMonoK ℚ (wtOf f) := by
    intro μ _
    rw [top_inf_eq, finrank_weightSpace]
    have hcongr : ∑ f ∈ Finset.univ.filter (fun f : Fin m → Idx => wtOf f = μ), zMonoK ℚ (wtOf f) =
        ∑ _f ∈ Finset.univ.filter (fun f : Fin m → Idx => wtOf f = μ), zMonoK ℚ μ := by
      refine Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [hcongr, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_congr rfl h1, Finset.sum_fiberwise_of_maps_to (fun f _ => wtOf_mem_boxWt f)]
  have hwt_eq : ∀ f : Fin m → Idx, wtOf f = ∑ r : Fin m, (fun i => coordWt i (f r)) := by
    intro f; ext i; simp [wtOf, Finset.sum_apply]
  have hprod : (∑ f : Fin m → Idx, zMonoK ℚ (wtOf f)) =
      ∏ _r : Fin m, (∑ c : Idx, zMonoK ℚ (fun i => coordWt i c)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => by rw [hwt_eq f, zMonoK_finset_sum]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Fintype.sum_sum_type]; unfold sPoly xVarK zVarK; rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => by congr 1; ext i; simp [coordWt, Pi.single_apply, eq_comm]
  · refine Finset.sum_congr rfl fun j _ => by congr 1; ext i; simp [coordWt, Pi.single_apply, eq_comm]

def lexScore (μ : Wt) : ℤ := 8 * μ 0 + 4 * μ 1 + 2 * μ 2 + μ 3

lemma lexScore_add (μ ν : Wt) : lexScore (μ + ν) = lexScore μ + lexScore ν := by
  simp only [lexScore, Pi.add_apply]; ring

lemma lexScore_posRoot_pos : ∀ r : PosRootIdx, 0 < lexScore (posRootWt r) := by decide

lemma lexScore_update_neg {μ : Wt} {i : Fin 4} (hi : μ i < 0) :
    lexScore μ < lexScore (Function.update μ i (-μ i)) := by
  fin_cases i <;>
    (dsimp [lexScore] at hi ⊢;
     simp only [Function.update_self];
     repeat rw [Function.update_of_ne (by decide)];
     omega)

def casimirEig (μ : Wt) : ℤ := ∑ j : Fin 4, (μ j ^ 2 + 2 * rhoWt j * μ j)

lemma casimirEig_pos {μ : Wt} (hnn : ∀ j : Fin 4, 0 ≤ μ j) (hne : μ ≠ 0) :
    0 < casimirEig μ := by
  unfold casimirEig; rw [Fin.sum_univ_four]; dsimp [rhoWt]
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
  have hsum_pos : 0 < μ 0 + μ 1 + μ 2 + μ 3 := by
    by_contra hle; apply hne; ext j; fin_cases j <;> dsimp <;> omega
  have s0 : 0 ≤ μ 0 ^ 2 := sq_nonneg _; have s1 : 0 ≤ μ 1 ^ 2 := sq_nonneg _
  have s2 : 0 ≤ μ 2 ^ 2 := sq_nonneg _; have s3 : 0 ≤ μ 3 ^ 2 := sq_nonneg _
  nlinarith

lemma casimirOp_on_highest_weight {m : ℕ} (lam : Wt) {v : TSpace m}
    (hv_wt : v ∈ WeightSpace m lam)
    (hv_high : ∀ r : PosRootIdx, lieAct m (posRootC r) v = 0) :
    casimirOp m v = (casimirEig lam : ℂ) • v := by
  have hbr_pos_neg : ∀ r : PosRootIdx,
      (casimirWt r : ℂ) • (lieAct m (posRootC r) * lieAct m (negRootC r) -
        lieAct m (negRootC r) * lieAct m (posRootC r)) =
        ∑ j : Fin 4, (posRootWt r j : ℂ) • lieAct m (cartanC j) := by
    intro r
    have hz := congrArg (fun M => lieAct m (toMatC M)) (casimirWt_comm_pos_neg r)
    rw [toMatC_zsmul, lieAct_smul, map_sub, map_mul, map_mul, lieAct_bracket] at hz
    rw [map_sum, lieAct_finset_sum] at hz
    simpa only [posRootC, negRootC, cartanC, toMatC_zsmul, lieAct_smul] using hz
  unfold casimirOp
  rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  have h1 : (∑ j : Fin 4, (lieAct m (cartanC j) * lieAct m (cartanC j)) v) =
      (∑ j : Fin 4, (lam j : ℂ) ^ 2) • v := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.End.mul_apply, lieAct_cartan_on_weightSpace hv_wt j, map_smul,
        lieAct_cartan_on_weightSpace hv_wt j, smul_smul, sq]
  have h2 : (∑ r : PosRootIdx, ((casimirWt r : ℂ) •
      (lieAct m (posRootC r) * lieAct m (negRootC r) + lieAct m (negRootC r) * lieAct m (posRootC r))) v) =
      (∑ j : Fin 4, (2 * rhoWt j * lam j : ℂ)) • v := by
    have hr : ∀ r : PosRootIdx,
        ((casimirWt r : ℂ) • (lieAct m (posRootC r) * lieAct m (negRootC r) +
          lieAct m (negRootC r) * lieAct m (posRootC r))) v =
          (∑ j : Fin 4, (posRootWt r j : ℂ) * (lam j : ℂ)) • v := by
      intro r
      have hsplit : (lieAct m (posRootC r) * lieAct m (negRootC r) +
          lieAct m (negRootC r) * lieAct m (posRootC r)) v =
          (lieAct m (posRootC r) * lieAct m (negRootC r) -
           lieAct m (negRootC r) * lieAct m (posRootC r)) v := by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
          hv_high r, map_zero, add_zero, sub_zero]
      rw [LinearMap.smul_apply, hsplit, ← LinearMap.smul_apply, hbr_pos_neg r,
          LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.smul_apply, lieAct_cartan_on_weightSpace hv_wt j, smul_smul]
    simp_rw [hr, ← Finset.sum_smul]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    have hsum := congrArg (fun z : ℤ => (z : ℂ)) (sum_posRootWt j)
    push_cast at hsum; rw [hsum]
  rw [h1, h2, ← add_smul, ← Finset.sum_add_distrib]
  congr 1; unfold casimirEig; push_cast; rfl

lemma lieInvariants_le_weightSpace_zero (m : ℕ) : lieInvariants m ≤ WeightSpace m 0 := by
  intro F hF f hf
  have hex : ∃ i : Fin 4, wtOf f i ≠ 0 := by
    by_contra h; push Not at h; exact hf (funext h)
  obtain ⟨i, hi⟩ := hex
  have h0 : lieAct m (cartanC i) F = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hF (Sum.inl i))
  have hf0 := congrFun h0 f
  rw [lieAct_cartan_apply] at hf0
  have hcast : (wtOf f i : ℂ) ≠ 0 := fun hc => hi (Int.cast_injective (hc.trans Int.cast_zero.symm))
  exact (mul_eq_zero.mp hf0).resolve_left hcast

lemma irreducible_character_eval {m : ℕ} {W : Submodule ℂ (TSpace m)}
    (hW : IsSpSub m W) (hW_ne : W ≠ ⊥)
    (hirred : ∀ U : Submodule ℂ (TSpace m), U ≤ W → IsSpSub m U → U = ⊥ ∨ U = W) :
    (Module.finrank ℂ ↥(W ⊓ lieInvariants m) : ℚ) = (deltaProdK ℚ * ch m W).coeff rhoWt := by
  classical
  -- Nonempty set of weights of `W`
  have hS_ne : ((boxWt m).filter (fun μ => W ⊓ WeightSpace m μ ≠ ⊥)).Nonempty := by
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv_sum := (sum_projWt_boxWt m v).symm
    have h0 : ∑ μ ∈ boxWt m, projWt m μ v = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hbot : W ⊓ WeightSpace m μ = ⊥ := by
        by_contra hnb
        have : μ ∈ (boxWt m).filter (fun ν => W ⊓ WeightSpace m ν ≠ ⊥) :=
          Finset.mem_filter.mpr ⟨hμ, hnb⟩
        rw [hemp] at this; exact Finset.notMem_empty μ this
      have hmem : projWt m μ v ∈ W ⊓ WeightSpace m μ := ⟨projWt_mem hW μ hvW, projWt_mem_weightSpace m μ v⟩
      rw [hbot, Submodule.mem_bot] at hmem; exact hmem
    exact hv_ne (hv_sum.trans h0)
  obtain ⟨lam, hlam_mem, hlam_max⟩ := Finset.exists_max_image _ lexScore hS_ne
  obtain ⟨hlam_box, hlam_nb⟩ := Finset.mem_filter.mp hlam_mem
  have hmax_all : ∀ μ : Wt, W ⊓ WeightSpace m μ ≠ ⊥ → lexScore μ ≤ lexScore lam := by
    intro μ hnb
    have hmb : μ ∈ boxWt m := by
      by_contra hnot; exact hnb (by rw [weightSpace_eq_bot_of_not_mem hnot, inf_bot_eq])
    exact hlam_max μ (Finset.mem_filter.mpr ⟨hmb, hnb⟩)
  have hlam_nn : ∀ i : Fin 4, 0 ≤ lam i := by
    intro i; by_contra hneg; push Not at hneg
    have hnb' := weightSpace_refl_ne_bot hW i hlam_nb
    have hle := hmax_all _ hnb'
    have hlt := lexScore_update_neg hneg
    omega
  by_cases hlam0 : lam = 0
  · -- Trivial 1-dimensional module case: `lam = 0`
    subst hlam0
    have hW_wt0 : W ≤ WeightSpace m 0 := by
      intro F hF
      rw [← sum_projWt_boxWt m F]
      refine Submodule.sum_mem (WeightSpace m 0) fun μ hμ => ?_
      by_cases hμ0 : μ = 0
      · subst hμ0; exact projWt_mem_weightSpace m 0 F
      · have hbot : W ⊓ WeightSpace m μ = ⊥ := by
          by_contra hnb
          -- Flip negative coordinates of `μ` one by one to make all coordinates `≥ 0`!
          let f0 (ν : Wt) : Wt := if ν 0 < 0 then Function.update ν 0 (-ν 0) else ν
          let f1 (ν : Wt) : Wt := if ν 1 < 0 then Function.update ν 1 (-ν 1) else ν
          let f2 (ν : Wt) : Wt := if ν 2 < 0 then Function.update ν 2 (-ν 2) else ν
          let f3 (ν : Wt) : Wt := if ν 3 < 0 then Function.update ν 3 (-ν 3) else ν
          have hf_step : ∀ (i : Fin 4) (ν : Wt), W ⊓ WeightSpace m ν ≠ ⊥ →
              W ⊓ WeightSpace m (if ν i < 0 then Function.update ν i (-ν i) else ν) ≠ ⊥ := by
            intro i ν h; split_ifs with hlt
            · exact weightSpace_refl_ne_bot hW i h
            · exact h
          let μpos := f3 (f2 (f1 (f0 μ)))
          have hpos_nb : W ⊓ WeightSpace m μpos ≠ ⊥ :=
            hf_step 3 _ (hf_step 2 _ (hf_step 1 _ (hf_step 0 _ hnb)))
          have hf_coord : ∀ (i j : Fin 4) (ν : Wt),
              (if ν i < 0 then Function.update ν i (-ν i) else ν) j =
                if j = i then |ν i| else ν j := by
            intro i j ν
            by_cases hj : j = i
            · subst hj; rw [if_pos rfl]
              split_ifs with hlt
              · rw [Function.update_self, abs_of_neg hlt]
              · exact (abs_of_nonneg (not_lt.mp hlt)).symm
            · rw [if_neg hj]
              split_ifs with hlt
              · exact Function.update_of_ne hj _ _
              · rfl
          have hf0_eq : ∀ k : Fin 4, f0 μ k = if k = 0 then |μ 0| else μ k :=
            fun k => hf_coord 0 k μ
          have hf1_eq : ∀ k : Fin 4, f1 (f0 μ) k = if k = 1 then |f0 μ 1| else f0 μ k :=
            fun k => hf_coord 1 k (f0 μ)
          have hf2_eq : ∀ k : Fin 4, f2 (f1 (f0 μ)) k = if k = 2 then |f1 (f0 μ) 2| else f1 (f0 μ) k :=
            fun k => hf_coord 2 k (f1 (f0 μ))
          have hf3_eq : ∀ k : Fin 4, f3 (f2 (f1 (f0 μ))) k = if k = 3 then |f2 (f1 (f0 μ)) 3| else f2 (f1 (f0 μ)) k :=
            fun k => hf_coord 3 k (f2 (f1 (f0 μ)))
          have hpos_val : ∀ j : Fin 4, μpos j = |μ j| := by
            intro j
            change f3 (f2 (f1 (f0 μ))) j = |μ j|
            rw [hf3_eq]
            simp only [hf2_eq, hf1_eq, hf0_eq]
            fin_cases j <;> rfl
          have hle0 := hmax_all μpos hpos_nb
          have hgt0 : 0 < lexScore μpos := by
            simp only [lexScore, hpos_val]
            have ha0 := abs_nonneg (μ 0); have ha1 := abs_nonneg (μ 1)
            have ha2 := abs_nonneg (μ 2); have ha3 := abs_nonneg (μ 3)
            have hsum_pos : 0 < |μ 0| + |μ 1| + |μ 2| + |μ 3| := by
              by_contra hle; apply hμ0; ext j
              have : |μ j| = 0 := by fin_cases j <;> (dsimp; omega)
              exact abs_eq_zero.mp this
            omega
          have hzero_lex : lexScore 0 = 0 := rfl
          rw [hzero_lex] at hle0
          omega
        have hmem : projWt m μ F ∈ W ⊓ WeightSpace m μ := ⟨projWt_mem hW μ hF, projWt_mem_weightSpace m μ F⟩
        rw [hbot, Submodule.mem_bot] at hmem; rw [hmem]; exact (WeightSpace m 0).zero_mem
    have hW_inv : W ≤ lieInvariants m := by
      intro F hF; rw [lieInvariants, Submodule.mem_iInf]; intro s; rw [LinearMap.mem_ker]
      cases s with
      | inl i =>
        change lieAct m (cartanC i) F = 0
        rw [lieAct_cartan_on_weightSpace (hW_wt0 hF) i, Pi.zero_apply, Int.cast_zero, zero_smul]
      | inr k =>
        cases k with
        | inl r =>
          have h1 : lieAct m (posRootC r) F ∈ WeightSpace m 0 ⊓ WeightSpace m (0 + posRootWt r) :=
            ⟨hW_wt0 (hW (Sum.inr (Sum.inl r)) hF), lieAct_posRoot_weightSpace r (hW_wt0 hF)⟩
          have hne : (0 : Wt) ≠ 0 + posRootWt r := by
            intro heq; have hpos := lexScore_posRoot_pos r
            rw [zero_add] at heq; rw [← heq] at hpos; simp [lexScore] at hpos
          rw [weightSpace_disjoint hne, Submodule.mem_bot] at h1; exact h1
        | inr r =>
          have h1 : lieAct m (negRootC r) F ∈ WeightSpace m 0 ⊓ WeightSpace m (0 - posRootWt r) :=
            ⟨hW_wt0 (hW (Sum.inr (Sum.inr r)) hF), lieAct_negRoot_weightSpace r (hW_wt0 hF)⟩
          have hne : (0 : Wt) ≠ 0 - posRootWt r := by
            intro heq; have hpos := lexScore_posRoot_pos r
            have h0 : posRootWt r = 0 := by ext j; have := congrFun heq j; dsimp at this ⊢; omega
            rw [h0] at hpos; simp [lexScore] at hpos
          rw [weightSpace_disjoint hne, Submodule.mem_bot] at h1; exact h1
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    let U := Submodule.span ℂ ({v} : Set (TSpace m))
    have hUW : U ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
    have hU_sp : IsSpSub m U := by
      intro s x hx
      have hx_inv : x ∈ lieInvariants m := hW_inv (hUW hx)
      have h0 : lieAct m (spBasisC s) x = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx_inv s)
      rw [h0]; exact U.zero_mem
    have hU_ne : U ≠ ⊥ := by
      intro hbot
      have : v ∈ U := Submodule.subset_span (Set.mem_singleton v)
      rw [hbot, Submodule.mem_bot] at this; exact hv_ne this
    have hUW_eq : U = W := (hirred U hUW hU_sp).resolve_left hU_ne
    have hfrW : Module.finrank ℂ W = 1 := by
      rw [← hUW_eq]; exact finrank_span_singleton hv_ne
    have hinf_inv : W ⊓ lieInvariants m = W := inf_eq_left.mpr hW_inv
    have hch1 : ch m W = 1 := by
      unfold ch
      rw [← Finset.add_sum_erase _ _ (zero_mem_boxWt m)]
      have hrest : ∑ μ ∈ (boxWt m).erase 0,
          (Module.finrank ℂ ↥(W ⊓ WeightSpace m μ) : ℚ) • zMonoK ℚ μ = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have hne : (0 : Wt) ≠ μ := (Finset.ne_of_mem_erase hμ).symm
        have hbot : W ⊓ WeightSpace m μ = ⊥ := by
          rw [eq_bot_iff]
          calc W ⊓ WeightSpace m μ ≤ WeightSpace m 0 ⊓ WeightSpace m μ := inf_le_inf_right _ hW_wt0
            _ = ⊥ := weightSpace_disjoint hne
        rw [hbot, finrank_bot, Nat.cast_zero, zero_smul]
      rw [hrest, add_zero, inf_eq_left.mpr hW_wt0, hfrW, Nat.cast_one, one_smul, zMonoK_zero]
    rw [hinf_inv, hfrW, Nat.cast_one, hch1, mul_one, deltaProdK_eq_deltaDetK, deltaDetQ_rhoWt]
  · -- Non-trivial irreducible module case: `lam ≠ 0`
    have hinf_bot : W ⊓ lieInvariants m = ⊥ := by
      have hsub : IsSpSub m (W ⊓ lieInvariants m) := by
        intro s x ⟨hxW, hxI⟩
        have h0 : lieAct m (spBasisC s) x = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hxI s)
        rw [h0]; exact (W ⊓ lieInvariants m).zero_mem
      rcases hirred (W ⊓ lieInvariants m) inf_le_left hsub with hbot | hfull
      · exact hbot
      · exfalso; apply hlam_nb
        have hW_inv : W ≤ lieInvariants m := inf_eq_left.mp hfull
        have hW_wt0 : W ≤ WeightSpace m 0 := le_trans hW_inv (lieInvariants_le_weightSpace_zero m)
        rw [eq_bot_iff]
        calc W ⊓ WeightSpace m lam ≤ WeightSpace m 0 ⊓ WeightSpace m lam := inf_le_inf_right _ hW_wt0
          _ = ⊥ := weightSpace_disjoint (Ne.symm hlam0)
    rw [hinf_bot, finrank_bot, Nat.cast_zero]
    -- Show `casimirOp m` acts by `casimirEig lam` on all of `W`
    obtain ⟨vplus, hvp_mem, hvp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_nb
    have hvp_high : ∀ r : PosRootIdx, lieAct m (posRootC r) vplus = 0 := by
      intro r
      have hw : lieAct m (posRootC r) vplus ∈ W ⊓ WeightSpace m (lam + posRootWt r) :=
        ⟨hW (Sum.inr (Sum.inl r)) hvp_mem.1, lieAct_posRoot_weightSpace r hvp_mem.2⟩
      by_contra hwnz
      have hnb' : W ⊓ WeightSpace m (lam + posRootWt r) ≠ ⊥ := by
        intro hb; rw [hb, Submodule.mem_bot] at hw; exact hwnz hw
      have hle := hmax_all _ hnb'
      rw [lexScore_add] at hle
      have hgt := lexScore_posRoot_pos r
      omega
    have hvp_cas : casimirOp m vplus = (casimirEig lam : ℂ) • vplus :=
      casimirOp_on_highest_weight lam hvp_mem.2 hvp_high
    let E := W ⊓ LinearMap.ker (casimirOp m - (casimirEig lam : ℂ) • (1 : Module.End ℂ (TSpace m)))
    have hE_sp : IsSpSub m E := by
      intro s x hxE
      have hxW : x ∈ W := hxE.1
      have hxK : (casimirOp m - (casimirEig lam : ℂ) • (1 : Module.End ℂ (TSpace m))) x = 0 :=
        LinearMap.mem_ker.mp hxE.2
      refine ⟨hW s hxW, LinearMap.mem_ker.mpr ?_⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hxK ⊢
      have hc := (casimirOp_comm m s).eq
      have happ := congrArg (fun T : Module.End ℂ (TSpace m) => T x) hc
      simp only [Module.End.mul_apply] at happ
      rw [happ, hxK, map_smul]
    have hE_ne : E ≠ ⊥ := by
      intro hb
      have hmem : vplus ∈ E := by
        refine ⟨hvp_mem.1, LinearMap.mem_ker.mpr ?_⟩
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hvp_cas, sub_self]
      rw [hb, Submodule.mem_bot] at hmem; exact hvp_ne hmem
    have hEW : E = W := (hirred E inf_le_left hE_sp).resolve_left hE_ne
    have hW_cas : ∀ x ∈ W, casimirOp m x = (casimirEig lam : ℂ) • x := by
      intro x hxW
      have hxE : x ∈ E := hEW.symm ▸ hxW
      have hk := LinearMap.mem_ker.mp hxE.2
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hk; exact hk
    -- Restrict root and Cartan operators to weight spaces `W ⊓ WeightSpace m μ` and apply `kostant_freudenthal_zero`!
    let resPos (r : PosRootIdx) (μ : Wt) :
        ↥(W ⊓ WeightSpace m μ) →ₗ[ℂ] ↥(W ⊓ WeightSpace m (μ + posRootWt r)) :=
      { toFun := fun x => ⟨lieAct m (posRootC r) x.1, hW (Sum.inr (Sum.inl r)) x.2.1,
          lieAct_posRoot_weightSpace r x.2.2⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
    let resNeg (r : PosRootIdx) (μ : Wt) :
        ↥(W ⊓ WeightSpace m μ) →ₗ[ℂ] ↥(W ⊓ WeightSpace m (μ - posRootWt r)) :=
      { toFun := fun x => ⟨lieAct m (negRootC r) x.1, hW (Sum.inr (Sum.inr r)) x.2.1,
          lieAct_negRoot_weightSpace r x.2.2⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
    let resPosShift (r : PosRootIdx) (μ : Wt) :
        ↥(W ⊓ WeightSpace m (μ - posRootWt r)) →ₗ[ℂ] ↥(W ⊓ WeightSpace m μ) :=
      { toFun := fun x => ⟨lieAct m (posRootC r) x.1, hW (Sum.inr (Sum.inl r)) x.2.1, by
          have := lieAct_posRoot_weightSpace r x.2.2
          rwa [sub_add_cancel] at this⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
    let resNegShift (r : PosRootIdx) (μ : Wt) :
        ↥(W ⊓ WeightSpace m (μ + posRootWt r)) →ₗ[ℂ] ↥(W ⊓ WeightSpace m μ) :=
      { toFun := fun x => ⟨lieAct m (negRootC r) x.1, hW (Sum.inr (Sum.inr r)) x.2.1, by
          have := lieAct_negRoot_weightSpace r x.2.2
          rwa [add_sub_cancel_right] at this⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
    have hshift_aux : ∀ (r : PosRootIdx) (μ : Wt),
        LinearMap.trace ℂ ↥(W ⊓ WeightSpace m (μ + posRootWt r))
          ((resPosShift r (μ + posRootWt r)).comp (resNeg r (μ + posRootWt r))) =
          LinearMap.trace ℂ ↥(W ⊓ WeightSpace m μ)
            ((resNegShift r μ).comp (resPos r μ)) := by
      intro r μ
      have heq1 : (resPosShift r (μ + posRootWt r)).comp (resNeg r (μ + posRootWt r)) =
          (resPos r μ).comp (resNegShift r μ) := by
        refine LinearMap.ext fun x => Subtype.ext rfl
      rw [heq1, LinearMap.trace_comp_comm']
    have hbr_pos_neg : ∀ r : PosRootIdx,
        (casimirWt r : ℂ) • (lieAct m (posRootC r) * lieAct m (negRootC r) -
          lieAct m (negRootC r) * lieAct m (posRootC r)) =
          ∑ j : Fin 4, (posRootWt r j : ℂ) • lieAct m (cartanC j) := by
      intro r
      have hz := congrArg (fun M => lieAct m (toMatC M)) (casimirWt_comm_pos_neg r)
      rw [toMatC_zsmul, lieAct_smul, map_sub, map_mul, map_mul, lieAct_bracket] at hz
      rw [map_sum, lieAct_finset_sum] at hz
      simpa only [posRootC, negRootC, cartanC, toMatC_zsmul, lieAct_smul] using hz
    have hcomm_tr : ∀ (r : PosRootIdx) (ν : Wt),
        (casimirWt r : ℂ) *
          (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resPosShift r ν).comp (resNeg r ν)) -
           LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resNegShift r ν).comp (resPos r ν))) =
          ∑ j : Fin 4, (posRootWt r j : ℂ) * (ν j : ℂ) * (Module.finrank ℂ ↥(W ⊓ WeightSpace m ν) : ℂ) := by
      intro r ν
      have hop : (casimirWt r : ℂ) • ((resPosShift r ν).comp (resNeg r ν) - (resNegShift r ν).comp (resPos r ν)) =
          (∑ j : Fin 4, (posRootWt r j : ℂ) * (ν j : ℂ)) • (LinearMap.id : Module.End ℂ ↥(W ⊓ WeightSpace m ν)) := by
        refine LinearMap.ext fun ⟨x, hxW, hxWt⟩ => Subtype.ext ?_
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
          SetLike.val_smul, Submodule.coe_sub]
        change ((casimirWt r : ℂ) • (lieAct m (posRootC r) * lieAct m (negRootC r) -
          lieAct m (negRootC r) * lieAct m (posRootC r))) x = _
        rw [hbr_pos_neg r, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.smul_apply, lieAct_cartan_on_weightSpace hxWt j, smul_smul]
      have htr := congrArg (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν)) hop
      have hsub_tr :
          LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν)
            ((resPosShift r ν).comp (resNeg r ν) - (resNegShift r ν).comp (resPos r ν)) =
          LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resPosShift r ν).comp (resNeg r ν)) -
          LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resNegShift r ν).comp (resPos r ν)) :=
        map_sub (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν))
          ((resPosShift r ν).comp (resNeg r ν)) ((resNegShift r ν).comp (resPos r ν))
      rw [map_smul, hsub_tr, map_smul, LinearMap.trace_id] at htr
      simp only [smul_eq_mul, Finset.sum_mul] at htr
      exact htr
    have hcas_tr : ∀ ν : Wt,
        (casimirEig lam : ℂ) * (Module.finrank ℂ ↥(W ⊓ WeightSpace m ν) : ℂ) =
          (∑ j : Fin 4, (ν j : ℂ) ^ 2 * (Module.finrank ℂ ↥(W ⊓ WeightSpace m ν) : ℂ)) +
          ∑ r : PosRootIdx, (casimirWt r : ℂ) *
            (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resPosShift r ν).comp (resNeg r ν)) +
             LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resNegShift r ν).comp (resPos r ν))) := by
      intro ν
      have hop : (casimirEig lam : ℂ) • (LinearMap.id : Module.End ℂ ↥(W ⊓ WeightSpace m ν)) =
          (∑ j : Fin 4, (ν j : ℂ) ^ 2) • (LinearMap.id : Module.End ℂ ↥(W ⊓ WeightSpace m ν)) +
          ∑ r : PosRootIdx, (casimirWt r : ℂ) •
            ((resPosShift r ν).comp (resNeg r ν) + (resNegShift r ν).comp (resPos r ν)) := by
        refine LinearMap.ext fun ⟨x, hxW, hxWt⟩ => Subtype.ext ?_
        simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.comp_apply, SetLike.val_smul, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
        rw [← hW_cas x hxW]
        unfold casimirOp
        rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
        congr 1
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Module.End.mul_apply, lieAct_cartan_on_weightSpace hxWt j, map_smul,
            lieAct_cartan_on_weightSpace hxWt j, smul_smul, sq]
      have htr := congrArg (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν)) hop
      rw [map_smul, LinearMap.trace_id, map_add, map_smul, LinearMap.trace_id, map_sum] at htr
      simp only [map_smul, map_add, smul_eq_mul, Finset.sum_mul] at htr
      exact htr
    let chi : LaurentK ℂ := mapQtoC (ch m W)
    let T : PosRootIdx → LaurentK ℂ := fun r =>
      ∑ μ ∈ boxWt m, AddMonoidAlgebra.single μ
        (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m μ) ((resNegShift r μ).comp (resPos r μ)))
    have hchi_eq : chi = ∑ ν ∈ boxWt m, AddMonoidAlgebra.single ν (Module.finrank ℂ ↥(W ⊓ WeightSpace m ν) : ℂ) := by
      dsimp [chi, ch]; rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      unfold zMonoK; rw [smul_singleK, mul_one, mapQtoC_single, Rat.cast_natCast]
    have hmulT : ∀ r : PosRootIdx, zMonoK ℂ (posRootWt r) * T r =
        ∑ ν ∈ boxWt m, AddMonoidAlgebra.single ν
          (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resPosShift r ν).comp (resNeg r ν))) := by
      intro r; dsimp [T, zMonoK]; rw [Finset.mul_sum]
      have hstep : ∀ μ : Wt,
          (AddMonoidAlgebra.single (posRootWt r) (1 : ℂ)) *
            AddMonoidAlgebra.single μ (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m μ) ((resNegShift r μ).comp (resPos r μ))) =
            AddMonoidAlgebra.single (μ + posRootWt r)
              (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m μ) ((resNegShift r μ).comp (resPos r μ))) := by
        intro μ; rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm]
      simp_rw [hstep]
      have hvan1 : ∀ μ ∈ boxWt m, μ + posRootWt r ∉ boxWt m →
          LinearMap.trace ℂ ↥(W ⊓ WeightSpace m μ) ((resNegShift r μ).comp (resPos r μ)) = 0 := by
        intro μ _ hnot
        have hbot := weightSpace_eq_bot_of_not_mem hnot
        have hf0 : (resNegShift r μ).comp (resPos r μ) = 0 := by
          ext x
          have hy0 : (resPos r μ x).1 = 0 := (Submodule.eq_bot_iff _).mp hbot _ (resPos r μ x).2.2
          have hx0 : resPos r μ x = 0 := Subtype.ext hy0
          simp [hx0]
        rw [hf0, map_zero]
      have hvan2 : ∀ ν ∈ boxWt m, ν - posRootWt r ∉ boxWt m →
          LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resPosShift r ν).comp (resNeg r ν)) = 0 := by
        intro ν _ hnot
        have hbot := weightSpace_eq_bot_of_not_mem hnot
        have hf0 : (resPosShift r ν).comp (resNeg r ν) = 0 := by
          ext x
          have hy0 : (resNeg r ν x).1 = 0 := (Submodule.eq_bot_iff _).mp hbot _ (resNeg r ν x).2.2
          have hx0 : resNeg r ν x = 0 := Subtype.ext hy0
          simp [hx0]
        rw [hf0, map_zero]
      apply laurentK_ext; intro e
      rw [coeffK_finset_sum, coeffK_finset_sum]; simp_rw [coeffK_single]
      by_cases he : e ∈ boxWt m
      · rw [Finset.sum_ite_eq' (boxWt m) e, if_pos he]
        by_cases hprev : e - posRootWt r ∈ boxWt m
        · obtain ⟨μ, rfl⟩ : ∃ μ : Wt, e = μ + posRootWt r :=
            ⟨e - posRootWt r, (sub_add_cancel e (posRootWt r)).symm⟩
          rw [add_sub_cancel_right] at hprev
          have hterm : ∀ x ∈ boxWt m,
              (if x + posRootWt r = μ + posRootWt r then
                LinearMap.trace ℂ ↥(W ⊓ WeightSpace m x) ((resNegShift r x).comp (resPos r x)) else 0) =
              if x = μ then
                LinearMap.trace ℂ ↥(W ⊓ WeightSpace m μ)
                  ((resNegShift r μ).comp (resPos r μ)) else 0 := by
            intro x _
            by_cases hx : x = μ
            · subst hx; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg (fun h => hx (add_right_cancel h)), if_neg hx]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (boxWt m) μ, if_pos hprev,
              hshift_aux r μ]
        · have h0 : ∀ x ∈ boxWt m,
              (if x + posRootWt r = e then
                LinearMap.trace ℂ ↥(W ⊓ WeightSpace m x) ((resNegShift r x).comp (resPos r x)) else 0) = 0 := by
            intro x hx
            by_cases hxe : x + posRootWt r = e
            · exfalso; apply hprev; rw [← hxe, add_sub_cancel_right]; exact hx
            · rw [if_neg hxe]
          rw [Finset.sum_eq_zero h0, hvan2 e he hprev]
      · rw [Finset.sum_ite_eq' (boxWt m) e, if_neg he]
        refine Finset.sum_eq_zero fun x hx => ?_
        by_cases hxe : x + posRootWt r = e
        · rw [if_pos hxe]; exact hvan1 x hx (hxe ▸ he)
        · rw [if_neg hxe]
    have hsing_sum : ∀ {ι : Type} (ν : Wt) (S : Finset ι) (g : ι → ℂ),
        ∑ i ∈ S, (AddMonoidAlgebra.single ν (g i) : LaurentK ℂ) = AddMonoidAlgebra.single ν (∑ i ∈ S, g i) := by
      intro ι ν S g; induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih => rw [Finset.sum_insert ha, ih, ← AddMonoidAlgebra.single_add, Finset.sum_insert ha]
    have hT_id : ∀ r : PosRootIdx,
        (casimirWt r : ℂ) • ((zMonoK ℂ (posRootWt r) - 1) * T r) =
          ∑ j : Fin 4, (posRootWt r j : ℂ) • derivLK ℂ j chi := by
      intro r
      rw [sub_mul, one_mul, hmulT r, hchi_eq]
      dsimp [T]; rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      simp_rw [map_sum, derivLK_single, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp_rw [smul_singleK]
      rw [hsing_sum, ← AddMonoidAlgebra.single_sub, smul_singleK, hcomm_tr r ν]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hc_id : (casimirEig lam : ℂ) • chi = laplaceLK ℂ chi +
        ∑ r : PosRootIdx, (casimirWt r : ℂ) • ((zMonoK ℂ (posRootWt r) + 1) * T r) := by
      have hlap_chi : laplaceLK ℂ chi =
          ∑ ν ∈ boxWt m, AddMonoidAlgebra.single ν
            (∑ j : Fin 4, (ν j : ℂ) ^ 2 * (Module.finrank ℂ ↥(W ⊓ WeightSpace m ν) : ℂ)) := by
        rw [hchi_eq]; unfold laplaceLK
        simp_rw [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, derivLK_single]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hsing_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hroots_chi : (∑ r : PosRootIdx, (casimirWt r : ℂ) • ((zMonoK ℂ (posRootWt r) + 1) * T r)) =
          ∑ ν ∈ boxWt m, AddMonoidAlgebra.single ν
            (∑ r : PosRootIdx, (casimirWt r : ℂ) *
              (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resPosShift r ν).comp (resNeg r ν)) +
               LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resNegShift r ν).comp (resPos r ν)))) := by
        have hr_each : ∀ r : PosRootIdx, (casimirWt r : ℂ) • ((zMonoK ℂ (posRootWt r) + 1) * T r) =
            ∑ ν ∈ boxWt m, AddMonoidAlgebra.single ν
              ((casimirWt r : ℂ) *
                (LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resPosShift r ν).comp (resNeg r ν)) +
                 LinearMap.trace ℂ ↥(W ⊓ WeightSpace m ν) ((resNegShift r ν).comp (resPos r ν)))) := by
          intro r; rw [add_mul, one_mul, hmulT r]; dsimp [T]
          rw [← Finset.sum_add_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ => by rw [← AddMonoidAlgebra.single_add, smul_singleK]
        simp_rw [hr_each]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => hsing_sum ν Finset.univ _
      rw [hlap_chi, hroots_chi, ← Finset.sum_add_distrib, hchi_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [smul_singleK, ← AddMonoidAlgebra.single_add, hcas_tr ν]
    have hkf := kostant_freudenthal_zero chi T (casimirEig lam : ℂ) hT_id hc_id
    have hce_pos : 0 < casimirEig lam := casimirEig_pos hlam_nn hlam0
    have hce_ne : (casimirEig lam : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hce_pos)
    have hcoeffC0 : (deltaProdK ℂ * chi).coeff rhoWt = 0 := (mul_eq_zero.mp hkf).resolve_left hce_ne
    have hbridge : (deltaProdK ℂ * chi).coeff rhoWt = (((deltaProdK ℚ * ch m W).coeff rhoWt : ℚ) : ℂ) := by
      dsimp [chi]; rw [← mapQtoC_deltaProd, ← map_mul, coeff_mapQtoC]
    rw [hbridge] at hcoeffC0
    exact (Rat.cast_injective (hcoeffC0.trans Rat.cast_zero.symm)).symm

lemma submodule_character_eval (m : ℕ) :
    ∀ (d : ℕ) (W : Submodule ℂ (TSpace m)),
      IsSpSub m W → Module.finrank ℂ W = d →
        (Module.finrank ℂ ↥(W ⊓ lieInvariants m) : ℚ) = (deltaProdK ℚ * ch m W).coeff rhoWt := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W hW hfr
    by_cases hW_bot : W = ⊥
    · subst hW_bot
      rw [bot_inf_eq, finrank_bot, Nat.cast_zero, ch_bot, mul_zero, coeffK_zero]
    · by_cases hred : ∃ U : Submodule ℂ (TSpace m), U ≤ W ∧ IsSpSub m U ∧ U ≠ ⊥ ∧ U ≠ W
      · obtain ⟨U, hUW, hU_sp, hU_ne_bot, hU_ne_W⟩ := hred
        let V := W ⊓ orthComp m U
        have hV_sp : IsSpSub m V := isSpSub_inf hW (isSpSub_orthComp hU_sp)
        have hUV_disj : U ⊓ V = ⊥ := by
          dsimp [V]
          rw [eq_bot_iff]
          calc U ⊓ (W ⊓ orthComp m U) ≤ U ⊓ orthComp m U := inf_le_inf_left U inf_le_right
            _ = ⊥ := inf_orthComp_eq_bot m U
        have hUV_sup : U ⊔ V = W := by
          dsimp [V]
          rw [inf_comm W (orthComp m U), ← sup_inf_assoc_of_le (orthComp m U) hUW,
              sup_orthComp_eq_top, top_inf_eq]
        have hV_ne_W : V ≠ W := by
          intro hVW
          have hU_eq : U = ⊥ := by
            calc U = U ⊓ W := (inf_eq_left.mpr hUW).symm
              _ = U ⊓ V := by rw [hVW]
              _ = ⊥ := hUV_disj
          exact hU_ne_bot hU_eq
        have hU_lt : Module.finrank ℂ U < d := by
          rw [← hfr]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUW hU_ne_W)
        have hV_lt : Module.finrank ℂ V < d := by
          rw [← hfr]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hV_ne_W)
        have ihU := ih (Module.finrank ℂ U) hU_lt U hU_sp rfl
        have ihV := ih (Module.finrank ℂ V) hV_lt V hV_sp rfl
        have hinv_fr : Module.finrank ℂ ↥(W ⊓ lieInvariants m) =
            Module.finrank ℂ ↥(U ⊓ lieInvariants m) + Module.finrank ℂ ↥(V ⊓ lieInvariants m) := by
          rw [← hUV_sup, inf_lieInvariants_sup hU_sp hV_sp hUV_disj]
          have hd_inv : (U ⊓ lieInvariants m) ⊓ (V ⊓ lieInvariants m) = ⊥ := by
            rw [eq_bot_iff]
            calc (U ⊓ lieInvariants m) ⊓ (V ⊓ lieInvariants m) ≤ U ⊓ V := inf_le_inf inf_le_left inf_le_left
              _ = ⊥ := hUV_disj
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ lieInvariants m) (V ⊓ lieInvariants m)
          rw [hd_inv, finrank_bot, add_zero] at h1; exact h1
        rw [hinv_fr, Nat.cast_add, ihU, ihV, ← hUV_sup, ch_sup_of_disjoint hU_sp hV_sp hUV_disj,
            mul_add, coeffK_add]
      · apply irreducible_character_eval hW hW_bot
        intro U hUW hU_sp
        by_contra hnot
        push Not at hnot
        exact hred ⟨U, hUW, hU_sp, hnot.1, hnot.2⟩

lemma a_eq_character_coeff (k : ℕ) :
    (OMA.S_oeis_a251598.a k : ℚ) = (deltaProdK ℚ * sPoly ^ (2 * k)).coeff rhoWt := by
  unfold OMA.S_oeis_a251598.a
  rw [finrank_invariants_eq, matInvariants_eq_lieInvariants]
  have htop_sp : IsSpSub (2 * k) ⊤ := fun _ _ _ => trivial
  have heval := submodule_character_eval (2 * k) (Module.finrank ℂ (⊤ : Submodule ℂ (TSpace (2 * k)))) ⊤ htop_sp rfl
  rw [top_inf_eq, ch_top] at heval
  exact heval

/-! ### Part 5: Multinomial Factorization into the `4 × 4` Bessel Determinant -/

abbrev Laurent1 := AddMonoidAlgebra ℚ ℤ

lemma laurent1_ext {p q : Laurent1} (h : ∀ d : ℤ, p.coeff d = q.coeff d) : p = q := by
  cases p; cases q; congr 1; ext d; exact h d

lemma coeff1_add (d : ℤ) (p q : Laurent1) : (p + q).coeff d = p.coeff d + q.coeff d := rfl
lemma coeff1_smul (d : ℤ) (c : ℚ) (p : Laurent1) : (c • p).coeff d = c * p.coeff d := rfl

lemma coeff1_finset_sum {ι : Type*} (d : ℤ) (S : Finset ι) (f : ι → Laurent1) :
    (∑ i ∈ S, f i).coeff d = ∑ i ∈ S, (f i).coeff d := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih => rw [Finset.sum_insert ha, coeff1_add, ih, Finset.sum_insert ha]

lemma coeff1_single (d d' : ℤ) (c : ℚ) :
    (AddMonoidAlgebra.single d' c : Laurent1).coeff d = if d' = d then c else 0 := by
  change (Finsupp.single d' c) d = _
  by_cases h : d' = d
  · subst h; rw [if_pos rfl]; exact @Finsupp.single_eq_same ℤ ℚ _ d' c
  · rw [if_neg h]; exact Finsupp.single_eq_of_ne (Ne.symm h)

lemma smul_single1 (r : ℚ) (d : ℤ) (c : ℚ) :
    r • (AddMonoidAlgebra.single d c : Laurent1) = AddMonoidAlgebra.single d (r * c) := by
  apply laurent1_ext; intro d'
  rw [coeff1_smul, coeff1_single, coeff1_single]
  by_cases h : d = d' <;> simp [h]

lemma mul_natCast_eq_qsmul {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℕ) :
    x * (n : R) = (n : ℚ) • x := by
  rw [mul_comm, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul ℚ]

noncomputable def bessel (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if m ≤ k ∧ (k - m) % 2 = 0 then
      let r := (k - m) / 2
      (1 : ℚ) / ((r.factorial : ℚ) * ((m + r).factorial : ℚ))
    else 0

lemma coeff_bessel_pos {m k : ℕ} (h1 : m ≤ k) (h2 : (k - m) % 2 = 0) :
    PowerSeries.coeff k (bessel m) =
      (1 : ℚ) / ((((k - m) / 2).factorial : ℚ) * ((m + (k - m) / 2).factorial : ℚ)) := by
  rw [bessel, PowerSeries.coeff_mk, if_pos ⟨h1, h2⟩]

lemma coeff_bessel_neg {m k : ℕ} (h : ¬ (m ≤ k ∧ (k - m) % 2 = 0)) :
    PowerSeries.coeff k (bessel m) = 0 := by
  rw [bessel, PowerSeries.coeff_mk, if_neg h]

noncomputable def expR {R : Type*} [CommRing R] [Algebra ℚ R] (P : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((1 : ℚ) / (m.factorial : ℚ)) • (P ^ m)

lemma expR_add {R : Type*} [CommRing R] [Algebra ℚ R] (P Q : R) :
    expR (P + Q) = expR P * expR Q := by
  ext m
  rw [expR, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp only [expR, PowerSeries.coeff_mk, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range_succ_iff] at hi
  rw [mul_natCast_eq_qsmul, smul_smul]
  congr 1
  rw [Nat.cast_choose ℚ hi]
  have h1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((m - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

def singleAddHomWt (j : Fin 4) : ℤ →+ Wt where
  toFun d := (Pi.single j d : Wt)
  map_zero' := Pi.single_zero j
  map_add' a b := by
    ext k; simp only [Pi.add_apply, Pi.single_apply]
    by_cases h : k = j <;> simp [h]

noncomputable def injCoord (j : Fin 4) : Laurent1 →+* LaurentK ℚ :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (singleAddHomWt j)

lemma injCoord_single (j : Fin 4) (d : ℤ) (c : ℚ) :
    injCoord j (AddMonoidAlgebra.single d c) = AddMonoidAlgebra.single (Pi.single j d) c := by
  unfold injCoord singleAddHomWt
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

lemma injCoord_smul (j : Fin 4) (c : ℚ) (p : Laurent1) :
    injCoord j (c • p) = c • injCoord j p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [smul_add, map_add, hf, hg]
  | single d a => rw [smul_single1, injCoord_single, injCoord_single, smul_singleK]

lemma coeff_prod4_injCoord (p0 p1 p2 p3 : Laurent1) (e : Wt) :
    (injCoord 0 p0 * injCoord 1 p1 * injCoord 2 p2 * injCoord 3 p3).coeff e =
      p0.coeff (e 0) * p1.coeff (e 1) * p2.coeff (e 2) * p3.coeff (e 3) := by
  have hz1 : ∀ d : ℤ, (0 : Laurent1).coeff d = 0 := fun _ => rfl
  induction p0 using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, zero_mul, zero_mul, coeffK_zero, hz1, zero_mul, zero_mul, zero_mul]
  | add a b ha hb => simp only [map_add, add_mul, coeffK_add, coeff1_add, ha, hb]
  | single d0 c0 =>
    induction p1 using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, mul_zero, zero_mul, zero_mul, coeffK_zero, hz1, mul_zero, zero_mul, zero_mul]
    | add a b ha hb => simp only [map_add, mul_add, add_mul, coeffK_add, coeff1_add, ha, hb]
    | single d1 c1 =>
      induction p2 using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, mul_zero, zero_mul, coeffK_zero, hz1, mul_zero, zero_mul]
      | add a b ha hb => simp only [map_add, mul_add, add_mul, coeffK_add, coeff1_add, ha, hb]
      | single d2 c2 =>
        induction p3 using AddMonoidAlgebra.induction_linear with
        | zero => rw [map_zero, mul_zero, coeffK_zero, hz1, mul_zero]
        | add a b ha hb => simp only [map_add, mul_add, coeffK_add, coeff1_add, ha, hb]
        | single d3 c3 =>
          simp only [injCoord_single, AddMonoidAlgebra.single_mul_single, coeffK_single, coeff1_single]
          by_cases h : (Pi.single 0 d0 + Pi.single 1 d1 + Pi.single 2 d2 + Pi.single 3 d3 : Wt) = e
          · rw [if_pos h]
            have h0 : d0 = e 0 := by have := congrFun h 0; simpa using this
            have h1 : d1 = e 1 := by have := congrFun h 1; simpa using this
            have h2 : d2 = e 2 := by have := congrFun h 2; simpa using this
            have h3 : d3 = e 3 := by have := congrFun h 3; simpa using this
            simp [h0, h1, h2, h3]
          · rw [if_neg h]
            by_cases hall : d0 = e 0 ∧ d1 = e 1 ∧ d2 = e 2 ∧ d3 = e 3
            · exfalso; apply h; ext j; fin_cases j <;> simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
            · rcases not_and_or.mp hall with h0 | hrest
              · simp [h0]
              · rcases not_and_or.mp hrest with h1 | hrest2
                · simp [h1]
                · rcases not_and_or.mp hrest2 with h2 | h3
                  · simp [h2]
                  · simp [h3]

noncomputable def extract1 (d : ℤ) (F : PowerSeries Laurent1) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (PowerSeries.coeff m F).coeff d

noncomputable def extract4 (e : Wt) (H : PowerSeries (LaurentK ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (PowerSeries.coeff m H).coeff e

lemma extract4_prod4 (F : Fin 4 → PowerSeries Laurent1) (e : Wt) :
    extract4 e (∏ j : Fin 4, PowerSeries.map (injCoord j) (F j)) =
      ∏ j : Fin 4, extract1 (e j) (F j) := by
  ext m
  rw [Fin.prod_univ_four, Fin.prod_univ_four, extract4, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map, extract1, PowerSeries.coeff_mk,
    coeffK_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p3 _ => ?_
  exact coeff_prod4_injCoord _ _ _ _ e

noncomputable def t1Var (d : ℤ) : Laurent1 := AddMonoidAlgebra.single d 1
noncomputable def x1Var : Laurent1 := t1Var 1 + t1Var (-1)

lemma t1Var_add (a b : ℤ) : t1Var (a + b) = t1Var a * t1Var b := by
  unfold t1Var; rw [AddMonoidAlgebra.single_mul_single, mul_one]

lemma t1Var_one_pow (k : ℕ) : t1Var 1 ^ k = t1Var (k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, ← t1Var_add]; push_cast; rfl

lemma t1Var_neg_one_pow (k : ℕ) : t1Var (-1) ^ k = t1Var (-(k : ℤ)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, ← t1Var_add]; congr 1; push_cast; ring

lemma x1Var_pow (m : ℕ) :
    x1Var ^ m = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) • t1Var (2 * (i : ℤ) - (m : ℤ)) := by
  unfold x1Var; rw [add_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range_succ_iff] at hi
  rw [mul_natCast_eq_qsmul, t1Var_one_pow, t1Var_neg_one_pow, ← t1Var_add]
  congr 2; omega

lemma extract1_expR_x1Var (d : ℤ) :
    extract1 d (expR x1Var) = bessel d.natAbs := by
  ext m
  rw [extract1, PowerSeries.coeff_mk, expR, PowerSeries.coeff_mk, x1Var_pow,
      coeff1_smul, coeff1_finset_sum]
  by_cases hcond : d.natAbs ≤ m ∧ (m - d.natAbs) % 2 = 0
  · obtain ⟨hle, hpar⟩ := hcond
    rw [coeff_bessel_pos hle hpar]
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hpar
    have hm_eq : m = d.natAbs + 2 * r := by omega
    have hdiv : (m - d.natAbs) / 2 = r := by omega
    rw [hdiv]
    have hex : ∃ i₀ : ℕ, i₀ ≤ m ∧ (2 * (i₀ : ℤ) - (m : ℤ) = d) ∧
        (i₀ = r ∨ i₀ = d.natAbs + r) := by
      by_cases hd : 0 ≤ d
      · refine ⟨d.natAbs + r, by omega, ?_, Or.inr rfl⟩
        have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd; omega
      · refine ⟨r, by omega, ?_, Or.inl rfl⟩
        have : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp hd)); omega
    obtain ⟨i₀, hi₀_le, hi₀_eq, hi₀_cases⟩ := hex
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ((m.choose i : ℚ) • t1Var (2 * (i : ℤ) - (m : ℤ))).coeff d =
          if i = i₀ then (m.choose i₀ : ℚ) else 0 := by
      intro i _
      rw [coeff1_smul, t1Var, coeff1_single]
      by_cases hi : i = i₀
      · subst hi; rw [if_pos hi₀_eq, if_pos rfl, mul_one]
      · have hne : 2 * (i : ℤ) - (m : ℤ) ≠ d := by omega
        rw [if_neg hne, if_neg hi, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range_succ_iff.mpr hi₀_le)]
    have hchoose : m.choose i₀ = m.choose r := by
      rcases hi₀_cases with rfl | rfl
      · rfl
      · have hsub : m - r = d.natAbs + r := by omega
        rw [← hsub, Nat.choose_symm (by omega)]
    rw [hchoose, Nat.cast_choose ℚ (by omega : r ≤ m)]
    have hsub : m - r = d.natAbs + r := by omega
    rw [hsub]
    have hf1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf2 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf3 : ((d.natAbs + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  · rw [coeff_bessel_neg hcond]
    have hzero : ∀ i ∈ Finset.range (m + 1),
        ((m.choose i : ℚ) • t1Var (2 * (i : ℤ) - (m : ℤ))).coeff d = 0 := by
      intro i hi
      rw [Finset.mem_range_succ_iff] at hi
      rw [coeff1_smul, t1Var, coeff1_single]
      have hne : 2 * (i : ℤ) - (m : ℤ) ≠ d := by
        intro heq; apply hcond
        have habs : (d.natAbs : ℤ) ≤ (m : ℤ) ∧ ((m : ℤ) - (d.natAbs : ℤ)) % 2 = 0 := by
          by_cases hd : 0 ≤ d
          · have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd; omega
          · have : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp hd)); omega
        exact ⟨by exact_mod_cast habs.1, by omega⟩
      rw [if_neg hne, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]

lemma extract1_shifted_x1Var (a b : ℤ) :
    extract1 b (PowerSeries.C (t1Var a - t1Var (-a)) * expR x1Var) =
      bessel (b - a).natAbs - bessel (b + a).natAbs := by
  ext m
  have hCmul : PowerSeries.coeff m (PowerSeries.C (t1Var a - t1Var (-a)) * expR x1Var) =
      (t1Var a - t1Var (-a)) * PowerSeries.coeff m (expR x1Var) :=
    PowerSeries.coeff_C_mul m (expR x1Var) (t1Var a - t1Var (-a))
  rw [extract1, PowerSeries.coeff_mk, hCmul, sub_mul, map_sub]
  have hshift : ∀ (s : ℤ) (p : Laurent1), (t1Var s * p).coeff b = p.coeff (b - s) := by
    intro s p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero]; rfl
    | add f g hf hg => rw [mul_add, coeff1_add, coeff1_add, hf, hg]
    | single d c =>
      unfold t1Var
      rw [AddMonoidAlgebra.single_mul_single, one_mul, coeff1_single, coeff1_single]
      by_cases h : s + d = b
      · rw [if_pos h, if_pos (by omega : d = b - s)]
      · rw [if_neg h, if_neg (by omega : d ≠ b - s)]
  change (t1Var a * PowerSeries.coeff m (expR x1Var)).coeff b -
    (t1Var (-a) * PowerSeries.coeff m (expR x1Var)).coeff b = _
  rw [hshift a, hshift (-a), sub_neg_eq_add]
  have e1 := congrArg (PowerSeries.coeff m) (extract1_expR_x1Var (b - a))
  have e2 := congrArg (PowerSeries.coeff m) (extract1_expR_x1Var (b + a))
  simp only [extract1, PowerSeries.coeff_mk] at e1 e2
  rw [← e1, ← e2]

lemma map_injCoord_expR (j : Fin 4) :
    PowerSeries.map (injCoord j) (expR x1Var) = expR (xVarK ℚ j) := by
  ext m
  rw [PowerSeries.coeff_map, expR, PowerSeries.coeff_mk, expR, PowerSeries.coeff_mk,
      injCoord_smul, map_pow]
  have hx : injCoord j x1Var = xVarK ℚ j := by
    unfold x1Var xVarK t1Var zVarK zMonoK
    rw [map_add, injCoord_single, injCoord_single]
  rw [hx]

def rev4 : Equiv.Perm (Fin 4) where
  toFun i := ⟨3 - i.val, by omega⟩
  invFun i := ⟨3 - i.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

noncomputable def entryBesselPS (i j : ℕ) : PowerSeries ℚ :=
  bessel (Int.natAbs ((i : ℤ) - (j : ℤ))) - bessel (i + j + 2)

lemma bessel_factor_map (j : Fin 4) (k : ℤ) :
    PowerSeries.C (zVarK ℚ j k - zVarK ℚ j (-k)) * expR (xVarK ℚ j) =
      PowerSeries.map (injCoord j) (PowerSeries.C (t1Var k - t1Var (-k)) * expR x1Var) := by
  refine PowerSeries.ext fun m => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, map_mul]
  rw [expR, PowerSeries.coeff_mk, expR, PowerSeries.coeff_mk, injCoord_smul, map_pow]
  have hx : injCoord j x1Var = xVarK ℚ j := by
    unfold x1Var t1Var xVarK zVarK zMonoK; rw [map_add, injCoord_single, injCoord_single]
  have hz : injCoord j (t1Var k - t1Var (-k)) = zVarK ℚ j k - zVarK ℚ j (-k) := by
    unfold t1Var zVarK zMonoK; rw [map_sub, injCoord_single, injCoord_single]
  rw [hx, hz]

lemma bessel_term_perm (σ : Equiv.Perm (Fin 4)) :
    PowerSeries.C (∏ i : Fin 4, (zVarK ℚ (σ i) (rhoWt i) - zVarK ℚ (σ i) (-rhoWt i))) *
      (∏ j : Fin 4, expR (xVarK ℚ j)) =
      ∏ j : Fin 4, PowerSeries.map (injCoord j)
        (PowerSeries.C (t1Var (rhoWt (σ.symm j)) - t1Var (-rhoWt (σ.symm j))) * expR x1Var) := by
  have hCprod : ∀ (g : Fin 4 → LaurentK ℚ),
      PowerSeries.C (∏ i : Fin 4, g i) = ∏ i : Fin 4, PowerSeries.C (g i) :=
    fun g => by simp only [Fin.prod_univ_four, map_mul]
  rw [hCprod]
  have hcomp := Equiv.Perm.prod_comp σ Finset.univ
    (fun j => PowerSeries.C (zVarK ℚ j (rhoWt (σ.symm j)) - zVarK ℚ j (-rhoWt (σ.symm j)))) (by simp)
  have hcomp' : (∏ x : Fin 4, PowerSeries.C (zVarK ℚ (σ x) (rhoWt x) - zVarK ℚ (σ x) (-rhoWt x))) =
      ∏ j : Fin 4, PowerSeries.C (zVarK ℚ j (rhoWt (σ.symm j)) - zVarK ℚ j (-rhoWt (σ.symm j))) := by
    simpa [Equiv.symm_apply_apply] using hcomp
  rw [hcomp', ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => bessel_factor_map j (rhoWt (σ.symm j))

lemma bessel_extract_sum :
    extract4 rhoWt (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
      (∏ j : Fin 4, PowerSeries.map (injCoord j)
        (PowerSeries.C (t1Var (rhoWt (σ.symm j)) - t1Var (-rhoWt (σ.symm j))) * expR x1Var))) =
    Matrix.det (Matrix.of fun l j : Fin 4 =>
      bessel (rhoWt l - rhoWt j).natAbs - bessel (rhoWt l + rhoWt j).natAbs) := by
  have hdet_rhs : Matrix.det (Matrix.of fun l j : Fin 4 =>
      bessel (rhoWt l - rhoWt j).natAbs - bessel (rhoWt l + rhoWt j).natAbs) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
        ∏ j : Fin 4, (bessel (rhoWt j - rhoWt (σ.symm j)).natAbs -
          bessel (rhoWt j + rhoWt (σ.symm j)).natAbs) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def]; congr 1
    have hc := Equiv.Perm.prod_comp σ Finset.univ
      (fun j => bessel (rhoWt j - rhoWt (σ.symm j)).natAbs -
        bessel (rhoWt j + rhoWt (σ.symm j)).natAbs) (by simp)
    simpa [Matrix.of_apply, Equiv.symm_apply_apply] using hc
  rw [hdet_rhs]
  have hlin : ∀ (S : Finset (Equiv.Perm (Fin 4))) (g : Equiv.Perm (Fin 4) → PowerSeries (LaurentK ℚ)),
      extract4 rhoWt (∑ σ ∈ S, g σ) = ∑ σ ∈ S, extract4 rhoWt (g σ) := by
    intro S g; ext m; simp only [extract4, PowerSeries.coeff_mk, map_sum, coeffK_finset_sum]
  rw [hlin]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hz : ∀ (c : ℤ) (H : PowerSeries (LaurentK ℚ)), extract4 rhoWt (c • H) = c • extract4 rhoWt H := by
    intro c H; ext m
    rw [extract4, PowerSeries.coeff_mk, map_zsmul, coeffK_zsmul, map_zsmul, extract4,
        PowerSeries.coeff_mk, zsmul_eq_mul]
  rw [hz, extract4_prod4]; congr 1
  exact Finset.prod_congr rfl fun j _ => extract1_shifted_x1Var (rhoWt (σ.symm j)) (rhoWt j)

lemma section5_bessel_det :
    extract4 rhoWt (PowerSeries.C (deltaDetK ℚ) * expR sPoly) =
      Matrix.det (Matrix.of fun i l : Fin 4 => entryBesselPS i.val l.val) := by
  have hs : expR sPoly = ∏ j : Fin 4, expR (xVarK ℚ j) := by
    unfold sPoly; rw [Fin.sum_univ_four, expR_add, expR_add, expR_add, Fin.prod_univ_four]
  rw [hs]; unfold deltaDetK; rw [Matrix.det_apply]; simp only [Matrix.of_apply]
  have hCsum : PowerSeries.C (∑ σ : Equiv.Perm (Fin 4),
      Equiv.Perm.sign σ • ∏ i : Fin 4, (zVarK ℚ (σ i) (rhoWt i) - zVarK ℚ (σ i) (-rhoWt i))) *
      (∏ j : Fin 4, expR (xVarK ℚ j)) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
        (∏ j : Fin 4, PowerSeries.map (injCoord j)
          (PowerSeries.C (t1Var (rhoWt (σ.symm j)) - t1Var (-rhoWt (σ.symm j))) * expR x1Var)) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, smul_mul_assoc, bessel_term_perm σ]
  rw [hCsum, bessel_extract_sum]
  rw [← Matrix.det_reindex_self rev4 (Matrix.of fun l j : Fin 4 =>
    bessel (rhoWt l - rhoWt j).natAbs - bessel (rhoWt l + rhoWt j).natAbs)]
  congr 1; ext i l
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have hri : rhoWt (rev4.symm i) = (i.val : ℤ) + 1 := by fin_cases i <;> rfl
  have hrl : rhoWt (rev4.symm l) = (l.val : ℤ) + 1 := by fin_cases l <;> rfl
  rw [hri, hrl]; unfold entryBesselPS
  have h1 : (((i.val : ℤ) + 1) - ((l.val : ℤ) + 1)).natAbs = ((i.val : ℤ) - (l.val : ℤ)).natAbs := by
    congr 1; ring
  have h2 : (((i.val : ℤ) + 1) + ((l.val : ℤ) + 1)).natAbs = i.val + l.val + 2 := by
    have : ((i.val : ℤ) + 1) + ((l.val : ℤ) + 1) = ((i.val + l.val + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rw [h1, h2]

/-! ### Part 6: Structural `Poly3` Differential Certificate and Weiner's Recurrence -/

noncomputable def eulerPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * PowerSeries.derivative ℚ f

lemma eulerPS_add (f g : PowerSeries ℚ) : eulerPS (f + g) = eulerPS f + eulerPS g := by
  simp [eulerPS, map_add, mul_add]

lemma eulerPS_mul (f g : PowerSeries ℚ) :
    eulerPS (f * g) = eulerPS f * g + f * eulerPS g := by
  unfold eulerPS
  rw [Derivation.leibniz (PowerSeries.derivative ℚ) f g]
  simp only [smul_eq_mul]; ring

lemma eulerPS_C (c : ℚ) : eulerPS (PowerSeries.C c) = 0 := by
  simp [eulerPS, PowerSeries.derivative_C]

lemma eulerPS_one : eulerPS (1 : PowerSeries ℚ) = 0 := by
  rw [← map_one (PowerSeries.C), eulerPS_C]

lemma eulerPS_X : eulerPS (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X := by
  simp [eulerPS, PowerSeries.derivative_X]

lemma eulerPS_pow (f : PowerSeries ℚ) (n : ℕ) :
    eulerPS (f ^ n) = PowerSeries.C (n : ℚ) * f ^ (n - 1) * eulerPS f := by
  induction n with
  | zero => simp [eulerPS_one]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, eulerPS_mul, ih]
      have hpow : f ^ (m + 1) = f ^ m * f := pow_succ f m
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [hpow]; ring

lemma coeff_eulerPS (k : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff k (eulerPS f) = (k : ℚ) * PowerSeries.coeff k f := by
  cases k with
  | zero => simp [eulerPS]
  | succ k =>
    rw [eulerPS, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

lemma bessel_recurrence (d : ℕ) :
    PowerSeries.X * bessel (d + 2) =
      PowerSeries.X * bessel d - PowerSeries.C ((d + 1 : ℕ) : ℚ) * bessel (d + 1) := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_C_mul, coeff_bessel_neg (m := d + 1) (by omega)]; ring
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    by_cases h : d ≤ k ∧ (k - d) % 2 = 0
    · obtain ⟨hle, hpar⟩ := h
      obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hpar
      have hk : k = d + 2 * r := by omega
      subst hk
      rw [coeff_bessel_pos (m := d) (by omega) (by omega)]
      have hdiv0 : (d + 2 * r - d) / 2 = r := by omega
      rw [hdiv0]
      cases r with
      | zero =>
        rw [coeff_bessel_neg (m := d + 2) (by omega), coeff_bessel_pos (m := d + 1) (by omega) (by omega)]
        have hsub : (d + 2 * 0 + 1 - (d + 1)) / 2 = 0 := by omega
        rw [hsub]; simp only [Nat.factorial_zero, Nat.cast_one, one_mul, add_zero]
        have hfac : ((d + 1).factorial : ℚ) = ((d + 1 : ℕ) : ℚ) * (d.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne1 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
        have hne2 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hfac]; field_simp; ring
      | succ r' =>
        rw [coeff_bessel_pos (m := d + 2) (by omega) (by omega),
          coeff_bessel_pos (m := d + 1) (by omega) (by omega)]
        have hs1 : (d + 2 * (r' + 1) - (d + 2)) / 2 = r' := by omega
        have hs2 : d + 2 + r' = d + 1 + (r' + 1) := by omega
        have hs3 : (d + 2 * (r' + 1) + 1 - (d + 1)) / 2 = r' + 1 := by omega
        rw [hs1, hs3, hs2]
        have hf1 : ((r' + 1).factorial : ℚ) = ((r' + 1 : ℕ) : ℚ) * (r'.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hs4 : d + (r' + 1) = d + 1 + r' := by omega
        rw [hs4]
        have hf2 : ((d + 1 + (r' + 1)).factorial : ℚ) =
            ((d + 1 + (r' + 1) : ℕ) : ℚ) * ((d + 1 + r').factorial : ℚ) := by
          rw [show d + 1 + (r' + 1) = (d + 1 + r') + 1 by omega, Nat.factorial_succ]; push_cast; ring
        have hne1 : (r'.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r')
        have hne2 : ((r' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne3 : ((d + 1 + r').factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hne4 : ((d + 1 + (r' + 1) : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hf1, hf2]; field_simp; push_cast; ring
    · rw [coeff_bessel_neg (m := d + 2) (by omega), coeff_bessel_neg (m := d) h,
        coeff_bessel_neg (m := d + 1) (by omega)]; ring

lemma eulerPS_bessel_zero : eulerPS (bessel 0) = PowerSeries.C 2 * PowerSeries.X * bessel 1 := by
  ext k; rw [coeff_eulerPS]
  have h2x : PowerSeries.C (2 : ℚ) * PowerSeries.X * bessel 1 =
      PowerSeries.X * (PowerSeries.C 2 * bessel 1) := by ring
  rw [h2x]
  cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul]; simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    by_cases h : 1 ≤ k ∧ (k - 1) % 2 = 0
    · obtain ⟨hle, hpar⟩ := h
      obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hpar
      have hk : k = 1 + 2 * r := by omega
      subst hk
      rw [coeff_bessel_pos (by omega) (by omega), coeff_bessel_pos (by omega) (by omega)]
      have hs1 : (1 + 2 * r + 1 - 0) / 2 = r + 1 := by omega
      have hs2 : (1 + 2 * r - 1) / 2 = r := by omega
      have hk1 : 1 + 2 * r + 1 = 2 * (r + 1) := by omega
      rw [hs1, hs2, zero_add, hk1]
      have hf1 : ((r + 1).factorial : ℚ) = ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
      have hne2 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [add_comm 1 r, hf1]; field_simp; push_cast; ring
    · rw [coeff_bessel_neg (by omega), coeff_bessel_neg h]; ring

lemma eulerPS_bessel_one :
    eulerPS (bessel 1) = PowerSeries.C 2 * PowerSeries.X * bessel 0 - bessel 1 := by
  ext k; rw [coeff_eulerPS, map_sub]
  have h2x : PowerSeries.C (2 : ℚ) * PowerSeries.X * bessel 0 =
      PowerSeries.X * (PowerSeries.C 2 * bessel 0) := by ring
  rw [h2x]
  cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul, coeff_bessel_neg (by omega)]; ring
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    by_cases h : k % 2 = 0
    · obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h
      have hk : k = 2 * r := by omega
      subst hk
      rw [coeff_bessel_pos (by omega) (by omega), coeff_bessel_pos (by omega) (by omega)]
      have hs1 : (2 * r + 1 - 1) / 2 = r := by omega
      have hs2 : (2 * r - 0) / 2 = r := by omega
      rw [hs1, hs2, zero_add]
      have hf1 : ((1 + r).factorial : ℚ) = ((1 + r : ℕ) : ℚ) * (r.factorial : ℚ) := by
        rw [add_comm 1 r, Nat.factorial_succ]; push_cast; ring
      have hne1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
      have hne2 : ((1 + r : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hf1]; field_simp; push_cast; ring
    · rw [coeff_bessel_neg (by omega), coeff_bessel_neg (by omega)]; ring

abbrev Key3 := ℕ × ℕ × ℕ
abbrev Poly3 := List (Key3 × ℤ)

def isZeroZ : ℤ → Bool | Int.ofNat 0 => true | _ => false
def eqKey (a b : Key3) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2
def ltKey (a b : Key3) : Bool :=
  if Nat.beq a.1 b.1 then
    if Nat.beq a.2.1 b.2.1 then Nat.ble (a.2.2 + 1) b.2.2 else Nat.ble (a.2.1 + 1) b.2.1
  else Nat.ble (a.1 + 1) b.1

lemma isZeroZ_eq_true {z : ℤ} (h : isZeroZ z = true) : z = 0 := by
  cases z with
  | ofNat n => cases n with | zero => rfl | succ _ => contradiction
  | negSucc _ => contradiction

lemma eqKey_eq_true {a b : Key3} (h : eqKey a b = true) : a = b := by
  rcases a with ⟨e1, i1, j1⟩; rcases b with ⟨e2, i2, j2⟩
  simp only [eqKey, Bool.and_eq_true, Nat.beq_eq] at h
  rw [h.1.1, h.1.2, h.2]

def mergeGo (k1 : Key3) (c1 : ℤ) (p' : Poly3) (merge_p' : Poly3 → Poly3) : Poly3 → Poly3
  | [] => (k1, c1) :: p'
  | (k2, c2) :: q' =>
    if eqKey k1 k2 then
      let s := c1 + c2
      if isZeroZ s then merge_p' q' else (k1, s) :: merge_p' q'
    else if ltKey k1 k2 then
      (k1, c1) :: merge_p' ((k2, c2) :: q')
    else
      (k2, c2) :: mergeGo k1 c1 p' merge_p' q'

def merge3 : Poly3 → Poly3 → Poly3
  | [], q => q
  | (k1, c1) :: p', q => mergeGo k1 c1 p' (merge3 p') q

def scale3 (s : ℤ) (p : Poly3) : Poly3 :=
  if isZeroZ s then [] else p.map fun (k, c) => (k, s * c)

def sub3 (p q : Poly3) : Poly3 := merge3 p (scale3 (-1) q)

def mulMon3 (e1 i1 j1 : ℕ) (c1 : ℤ) (q : Poly3) : Poly3 :=
  if isZeroZ c1 then [] else q.map fun ((e2, i2, j2), c2) => ((e1 + e2, i1 + i2, j1 + j2), c1 * c2)

def mul3 : Poly3 → Poly3 → Poly3
  | [], _ => []
  | ((e1, i1, j1), c1) :: rest, q => merge3 (mulMon3 e1 i1 j1 c1 q) (mul3 rest q)

def shiftXPos (d : ℕ) (p : Poly3) : Poly3 :=
  p.map fun ((e, i, j), c) => ((e + d, i, j), c)

def divX (p : Poly3) : Poly3 :=
  p.map fun ((e, i, j), c) => ((e - 1, i, j), c)

def thetaMon (e i j : ℕ) (c : ℤ) : Poly3 :=
  let c0 := c * ((e : ℤ) - (j : ℤ))
  let p0 : Poly3 := if isZeroZ c0 then [] else [((e, i, j), c0)]
  let p1 : Poly3 := if Nat.ble 1 i then [((e + 1, i - 1, j + 1), c * (2 * (i : ℤ)))] else []
  let p2 : Poly3 := if Nat.ble 1 j then [((e + 1, i + 1, j - 1), c * (2 * (j : ℤ)))] else []
  merge3 p0 (merge3 p1 p2)

def theta3 : Poly3 → Poly3
  | [] => []
  | ((e, i, j), c) :: rest => merge3 (thetaMon e i j c) (theta3 rest)

def cPoly : ℕ → Poly3
  | 0 => [((7, 1, 0), 1)]
  | 1 => [((7, 0, 1), 1)]
  | d + 2 => sub3 (cPoly d) (scale3 ((d + 1 : ℕ) : ℤ) (divX (cPoly (d + 1))))

def entryPoly (i j : ℕ) : Poly3 :=
  sub3 (cPoly (Int.natAbs ((i : ℤ) - (j : ℤ)))) (cPoly (i + j + 2))

def det2 (a b c d : Poly3) : Poly3 := sub3 (mul3 a d) (mul3 b c)

def det4Laplace (m : ℕ → ℕ → Poly3) : Poly3 :=
  let u01 := det2 (m 0 0) (m 0 1) (m 1 0) (m 1 1)
  let u02 := det2 (m 0 0) (m 0 2) (m 1 0) (m 1 2)
  let u03 := det2 (m 0 0) (m 0 3) (m 1 0) (m 1 3)
  let u12 := det2 (m 0 1) (m 0 2) (m 1 1) (m 1 2)
  let u13 := det2 (m 0 1) (m 0 3) (m 1 1) (m 1 3)
  let u23 := det2 (m 0 2) (m 0 3) (m 1 2) (m 1 3)
  let l01 := det2 (m 2 0) (m 2 1) (m 3 0) (m 3 1)
  let l02 := det2 (m 2 0) (m 2 2) (m 3 0) (m 3 2)
  let l03 := det2 (m 2 0) (m 2 3) (m 3 0) (m 3 3)
  let l12 := det2 (m 2 1) (m 2 2) (m 3 1) (m 3 2)
  let l13 := det2 (m 2 1) (m 2 3) (m 3 1) (m 3 3)
  let l23 := det2 (m 2 2) (m 2 3) (m 3 2) (m 3 3)
  merge3 (sub3 (mul3 u01 l23) (mul3 u02 l13))
         (merge3 (mul3 u03 l12) (merge3 (mul3 u12 l03) (sub3 (mul3 u23 l01) (mul3 u13 l02))))

def det4Poly : Poly3 := det4Laplace entryPoly
def eulerShifted (s : ℤ) (p : Poly3) : Poly3 := sub3 (theta3 p) (scale3 s p)

def applyRoots (s : ℤ) : List ℤ → Poly3 → Poly3
  | [], p => p
  | r :: rs, p => applyRoots s rs (merge3 (eulerShifted s p) (scale3 r p))

def applyCubicQ (s : ℤ) (p : Poly3) : Poly3 :=
  let p1 := eulerShifted s p
  let p2 := eulerShifted s p1
  let p3 := eulerShifted s p2
  merge3 (merge3 (scale3 3456 p) (scale3 2084 p1))
         (merge3 (scale3 274 p2) (scale3 10 p3))

def totalCert : Poly3 :=
  let g := det4Poly
  let t1 := applyRoots 28 [0, -1, -2, -3, 8, 14, 18, 20] g
  let t2 := scale3 (-8) (applyCubicQ 28 (applyRoots 28 [-2, -3, -1] (shiftXPos 2 g)))
  let t3 := scale3 1024 (applyRoots 28 [-1, -2, 6, -3] (shiftXPos 4 g))
  merge3 (merge3 t1 t2) t3

lemma totalCert_eq_nil : totalCert = [] := rfl

noncomputable def evalMon3 (k : Key3) (c : ℤ) : PowerSeries ℚ :=
  PowerSeries.C (c : ℚ) * PowerSeries.X ^ k.1 * (bessel 0) ^ k.2.1 * (bessel 1) ^ k.2.2

noncomputable def evalPS : Poly3 → PowerSeries ℚ
  | [] => 0
  | (k, c) :: rest => evalMon3 k c + evalPS rest

lemma evalPS_merge3 (p q : Poly3) : evalPS (merge3 p q) = evalPS p + evalPS q := by
  induction p generalizing q with
  | nil => simp [merge3, evalPS]
  | cons kc p' ihp =>
    rcases kc with ⟨k1, c1⟩
    simp only [merge3]
    induction q with
    | nil => simp [mergeGo, evalPS]
    | cons kc2 q' ihq =>
      rcases kc2 with ⟨k2, c2⟩
      simp only [mergeGo]
      by_cases heq : eqKey k1 k2 = true
      · rw [if_pos heq]
        have hk : k2 = k1 := (eqKey_eq_true heq).symm
        subst k2
        by_cases hz : isZeroZ (c1 + c2) = true
        · rw [if_pos hz, ihp]
          have hc : c1 + c2 = 0 := isZeroZ_eq_true hz
          have hmon : evalMon3 k1 c1 + evalMon3 k1 c2 = 0 := by
            unfold evalMon3
            have : (c1 : ℚ) + (c2 : ℚ) = 0 := by exact_mod_cast hc
            calc PowerSeries.C (c1 : ℚ) * PowerSeries.X ^ k1.1 * bessel 0 ^ k1.2.1 * bessel 1 ^ k1.2.2 +
                 PowerSeries.C (c2 : ℚ) * PowerSeries.X ^ k1.1 * bessel 0 ^ k1.2.1 * bessel 1 ^ k1.2.2
                = PowerSeries.C ((c1 : ℚ) + (c2 : ℚ)) * PowerSeries.X ^ k1.1 * bessel 0 ^ k1.2.1 * bessel 1 ^ k1.2.2 := by
                  rw [map_add]; ring
              _ = 0 := by rw [this, map_zero]; ring
          simp only [evalPS]; linear_combination -hmon
        · rw [if_neg hz, evalPS, ihp]
          simp only [evalPS, evalMon3, Int.cast_add, map_add]; ring
      · rw [if_neg heq]
        by_cases hlt : ltKey k1 k2 = true
        · rw [if_pos hlt, evalPS, ihp, evalPS, evalPS]; ring
        · rw [if_neg hlt, evalPS, ihq, evalPS, evalPS]; ring

lemma evalPS_scale3 (s : ℤ) (p : Poly3) : evalPS (scale3 s p) = PowerSeries.C (s : ℚ) * evalPS p := by
  unfold scale3
  by_cases hz : isZeroZ s = true
  · rw [if_pos hz, isZeroZ_eq_true hz]; simp [evalPS]
  · rw [if_neg hz]
    induction p with
    | nil => simp [evalPS]
    | cons kc rest ih =>
      rcases kc with ⟨k, c⟩
      simp only [List.map_cons, evalPS, ih, evalMon3, Int.cast_mul, map_mul]; ring

lemma evalPS_sub3 (p q : Poly3) : evalPS (sub3 p q) = evalPS p - evalPS q := by
  unfold sub3; rw [evalPS_merge3, evalPS_scale3]; simp [sub_eq_add_neg]

lemma evalPS_mulMon3 (e1 i1 j1 : ℕ) (c1 : ℤ) (q : Poly3) :
    evalPS (mulMon3 e1 i1 j1 c1 q) = evalMon3 (e1, i1, j1) c1 * evalPS q := by
  unfold mulMon3
  by_cases hz : isZeroZ c1 = true
  · rw [if_pos hz, isZeroZ_eq_true hz]; simp [evalPS, evalMon3]
  · rw [if_neg hz]
    induction q with
    | nil => simp [evalPS]
    | cons kc rest ih =>
      rcases kc with ⟨⟨e2, i2, j2⟩, c2⟩
      simp only [List.map_cons, evalPS, ih, evalMon3, Int.cast_mul, map_mul, pow_add]; ring

lemma evalPS_mul3 (p q : Poly3) : evalPS (mul3 p q) = evalPS p * evalPS q := by
  induction p with
  | nil => simp [mul3, evalPS]
  | cons kc rest ih =>
    rcases kc with ⟨⟨e1, i1, j1⟩, c1⟩
    simp only [mul3, evalPS_merge3, evalPS_mulMon3, ih, evalPS]; ring

lemma evalPS_shiftXPos (d : ℕ) (p : Poly3) :
    evalPS (shiftXPos d p) = PowerSeries.X ^ d * evalPS p := by
  induction p with
  | nil => simp [shiftXPos, evalPS]
  | cons kc rest ih =>
    rcases kc with ⟨⟨e, i, j⟩, c⟩
    change evalPS (((e + d, i, j), c) :: shiftXPos d rest) = PowerSeries.X ^ d * evalPS (((e, i, j), c) :: rest)
    rw [evalPS, ih, evalPS, evalMon3, evalMon3]; dsimp only; rw [pow_add]; ring

lemma evalPS_thetaMon (e i j : ℕ) (c : ℤ) :
    evalPS (thetaMon e i j c) = eulerPS (evalMon3 (e, i, j) c) := by
  unfold thetaMon; rw [evalPS_merge3, evalPS_merge3]
  have hp0 : evalPS (if isZeroZ (c * ((e : ℤ) - (j : ℤ))) then [] else [((e, i, j), c * ((e : ℤ) - (j : ℤ)))]) =
      PowerSeries.C ((c : ℚ) * ((e : ℚ) - (j : ℚ))) * PowerSeries.X ^ e * bessel 0 ^ i * bessel 1 ^ j := by
    by_cases hz : isZeroZ (c * ((e : ℤ) - (j : ℤ))) = true
    · rw [if_pos hz]
      have h0 : (c : ℚ) * ((e : ℚ) - (j : ℚ)) = 0 := by exact_mod_cast isZeroZ_eq_true hz
      rw [h0, map_zero]; simp [evalPS]
    · rw [if_neg hz]; simp [evalPS, evalMon3]
  have hp1 : evalPS (if Nat.ble 1 i then [((e + 1, i - 1, j + 1), c * (2 * (i : ℤ)))] else []) =
      PowerSeries.C (c : ℚ) * PowerSeries.X ^ e *
        (PowerSeries.C (i : ℚ) * bessel 0 ^ (i - 1) * (PowerSeries.C 2 * PowerSeries.X * bessel 1)) *
        bessel 1 ^ j := by
    cases i with
    | zero => simp [Nat.ble, evalPS]
    | succ i' =>
      have hb : Nat.ble 1 (i' + 1) = true := rfl
      rw [if_pos hb]
      simp only [evalPS, evalMon3, Nat.add_sub_cancel, pow_add, pow_one, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, map_mul]; ring
  have hp2 : evalPS (if Nat.ble 1 j then [((e + 1, i + 1, j - 1), c * (2 * (j : ℤ)))] else []) =
      PowerSeries.C (c : ℚ) * PowerSeries.X ^ e * bessel 0 ^ i *
        (PowerSeries.C (j : ℚ) * bessel 1 ^ (j - 1) * (PowerSeries.C 2 * PowerSeries.X * bessel 0)) := by
    cases j with
    | zero => simp [Nat.ble, evalPS]
    | succ j' =>
      have hb : Nat.ble 1 (j' + 1) = true := rfl
      rw [if_pos hb]
      simp only [evalPS, evalMon3, Nat.add_sub_cancel, pow_add, pow_one, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, map_mul]; ring
  rw [hp0, hp1, hp2]; unfold evalMon3; dsimp only
  rw [eulerPS_mul, eulerPS_mul, eulerPS_mul, eulerPS_C, zero_mul, zero_add,
      eulerPS_pow, eulerPS_X, eulerPS_pow, eulerPS_bessel_zero, eulerPS_pow, eulerPS_bessel_one]
  have hxe' : PowerSeries.C (e : ℚ) * PowerSeries.X ^ (e - 1) * PowerSeries.X =
      PowerSeries.C (e : ℚ) * PowerSeries.X ^ e := by
    cases e with
    | zero => simp
    | succ e' =>
      have : PowerSeries.X ^ e' * (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ (e' + 1) := pow_succ _ _
      simp only [Nat.add_sub_cancel]; rw [mul_assoc, this]
  have hbj : PowerSeries.C (j : ℚ) * bessel 1 ^ (j - 1) * bessel 1 =
      PowerSeries.C (j : ℚ) * bessel 1 ^ j := by
    cases j with
    | zero => simp
    | succ j' =>
      have : bessel 1 ^ j' * bessel 1 = bessel 1 ^ (j' + 1) := pow_succ _ _
      simp only [Nat.add_sub_cancel]; rw [mul_assoc, this]
  calc _ = PowerSeries.C (c : ℚ) * (PowerSeries.C (e : ℚ) * PowerSeries.X ^ e) * bessel 0 ^ i * bessel 1 ^ j -
           PowerSeries.C (c : ℚ) * PowerSeries.X ^ e * bessel 0 ^ i * (PowerSeries.C (j : ℚ) * bessel 1 ^ j) +
           PowerSeries.C (c : ℚ) * PowerSeries.X ^ e *
             (PowerSeries.C (i : ℚ) * bessel 0 ^ (i - 1) * (PowerSeries.C 2 * PowerSeries.X * bessel 1)) * bessel 1 ^ j +
           PowerSeries.C (c : ℚ) * PowerSeries.X ^ e * bessel 0 ^ i *
             (PowerSeries.C (j : ℚ) * bessel 1 ^ (j - 1) * (PowerSeries.C 2 * PowerSeries.X * bessel 0)) := by
             rw [map_mul, map_sub]; ring
    _ = _ := by rw [← hxe', ← hbj]; ring

lemma evalPS_theta3 (p : Poly3) : evalPS (theta3 p) = eulerPS (evalPS p) := by
  induction p with
  | nil => simp [theta3, evalPS, eulerPS]
  | cons kc rest ih =>
    rcases kc with ⟨⟨e, i, j⟩, c⟩
    simp only [theta3, evalPS_merge3, evalPS_thetaMon, ih, evalPS, eulerPS_add]

lemma cPoly_exp_pos : ∀ d : Fin 8, (cPoly d.val).all (fun kc => Nat.ble 1 kc.1.1) = true := by
  decide

lemma mul_X_evalPS_divX {p : Poly3} (hp : p.all (fun kc => Nat.ble 1 kc.1.1) = true) :
    PowerSeries.X * evalPS (divX p) = evalPS p := by
  induction p with
  | nil => simp [divX, evalPS]
  | cons kc rest ih =>
    rcases kc with ⟨⟨e, i, j⟩, c⟩
    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hp
    change PowerSeries.X * evalPS (((e - 1, i, j), c) :: divX rest) = evalPS (((e, i, j), c) :: rest)
    rw [evalPS, mul_add, ih hp.2, evalPS]; congr 1
    unfold evalMon3; dsimp only
    have he : 1 + (e - 1) = e := by omega
    calc PowerSeries.X * (PowerSeries.C (c : ℚ) * PowerSeries.X ^ (e - 1) * bessel 0 ^ i * bessel 1 ^ j)
        = PowerSeries.C (c : ℚ) * (PowerSeries.X ^ 1 * PowerSeries.X ^ (e - 1)) * bessel 0 ^ i * bessel 1 ^ j := by ring
      _ = _ := by rw [← pow_add, he]

lemma mul_X_cancel {f g : PowerSeries ℚ} (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext k; have hk := congrArg (PowerSeries.coeff (k + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hk

lemma evalPS_cPoly : ∀ d : ℕ, d ≤ 8 → evalPS (cPoly d) = PowerSeries.X ^ 7 * bessel d := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | _ | d'
    · simp [cPoly, evalPS, evalMon3]
    · simp [cPoly, evalPS, evalMon3]
    · simp only [cPoly, evalPS_sub3, evalPS_scale3]
      rw [ih d' (by omega) (by omega)]
      apply mul_X_cancel
      have hpos : (cPoly (d' + 1)).all (fun kc => Nat.ble 1 kc.1.1) = true :=
        cPoly_exp_pos ⟨d' + 1, by omega⟩
      have hdiv := mul_X_evalPS_divX hpos
      have hrec := bessel_recurrence d'
      calc PowerSeries.X * (PowerSeries.X ^ 7 * bessel d' -
             PowerSeries.C ((d' + 1 : ℕ) : ℚ) * evalPS (divX (cPoly (d' + 1))))
          = PowerSeries.X ^ 7 * (PowerSeries.X * bessel d') -
            PowerSeries.C ((d' + 1 : ℕ) : ℚ) * (PowerSeries.X * evalPS (divX (cPoly (d' + 1)))) := by ring
        _ = PowerSeries.X ^ 7 * (PowerSeries.X * bessel d') -
            PowerSeries.C ((d' + 1 : ℕ) : ℚ) * (PowerSeries.X ^ 7 * bessel (d' + 1)) := by
              rw [hdiv, ih (d' + 1) (by omega) (by omega)]
        _ = PowerSeries.X ^ 7 * (PowerSeries.X * bessel d' -
              PowerSeries.C ((d' + 1 : ℕ) : ℚ) * bessel (d' + 1)) := by ring
        _ = PowerSeries.X * (PowerSeries.X ^ 7 * bessel (d' + 2)) := by rw [← hrec]; ring

lemma evalPS_entryPoly (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    evalPS (entryPoly i j) = PowerSeries.X ^ 7 * entryBesselPS i j := by
  unfold entryPoly entryBesselPS
  rw [evalPS_sub3, evalPS_cPoly _ (by omega), evalPS_cPoly _ (by omega)]; ring

lemma evalPS_det4Poly :
    evalPS det4Poly =
      PowerSeries.X ^ 28 * Matrix.det (Matrix.of fun i l : Fin 4 => entryBesselPS i.val l.val) := by
  unfold det4Poly det4Laplace det2
  simp only [evalPS_merge3, evalPS_sub3, evalPS_mul3]
  have e (i j : ℕ) (hi : i ≤ 3 := by omega) (hj : j ≤ 3 := by omega) := evalPS_entryPoly i j hi hj
  rw [e 0 0, e 0 1, e 0 2, e 0 3, e 1 0, e 1 1, e 1 2, e 1 3,
      e 2 0, e 2 1, e 2 2, e 2 3, e 3 0, e 3 1, e 3 2, e 3 3]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four,
      Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  dsimp [Matrix.submatrix, Fin.succAbove]; norm_num; ring

lemma coeff_eulerShifted_28 (k : ℕ) (p : Poly3) :
    PowerSeries.coeff (k + 28) (evalPS (eulerShifted 28 p)) =
      (k : ℚ) * PowerSeries.coeff (k + 28) (evalPS p) := by
  unfold eulerShifted
  rw [evalPS_sub3, evalPS_theta3, evalPS_scale3, map_sub, coeff_eulerPS, PowerSeries.coeff_C_mul]
  push_cast; ring

lemma coeff_applyRoots_28 (k : ℕ) (rs : List ℤ) (p : Poly3) :
    PowerSeries.coeff (k + 28) (evalPS (applyRoots 28 rs p)) =
      ((rs.map fun (r : ℤ) => (k : ℚ) + (r : ℚ)).prod) * PowerSeries.coeff (k + 28) (evalPS p) := by
  induction rs generalizing p with
  | nil => simp [applyRoots]
  | cons r rs ih =>
    simp only [applyRoots, List.map_cons, List.prod_cons]
    rw [ih, evalPS_merge3, map_add, coeff_eulerShifted_28, evalPS_scale3, PowerSeries.coeff_C_mul]
    ring

lemma coeff_applyCubicQ_28 (k : ℕ) (p : Poly3) :
    PowerSeries.coeff (k + 28) (evalPS (applyCubicQ 28 p)) =
      (3456 + 2084 * (k : ℚ) + 274 * (k : ℚ) ^ 2 + 10 * (k : ℚ) ^ 3) *
        PowerSeries.coeff (k + 28) (evalPS p) := by
  unfold applyCubicQ
  simp only [evalPS_merge3, evalPS_scale3, map_add, PowerSeries.coeff_C_mul, coeff_eulerShifted_28]
  ring

lemma coeff_X_pow_mul (d m : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff (m + d) (PowerSeries.X ^ d * f) = PowerSeries.coeff m f := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, show m + (d + 1) = (m + d) + 1 by omega,
        PowerSeries.coeff_succ_X_mul, ih]

theorem main_thm : ∀ n : ℕ, 2 ≤ n →
    256 * (2 * (n : ℤ) - 1) * ((n : ℤ) - 1) * ((n : ℤ) + 3) * (2 * (n : ℤ) - 3) *
        (OMA.S_oeis_a251598.a (n - 2) : ℤ)
      - 4 * (2 * (n : ℤ) - 1) * (10 * (n : ℤ) ^ 3 + 137 * (n : ℤ) ^ 2 + 521 * (n : ℤ) + 432)
        * (OMA.S_oeis_a251598.a (n - 1) : ℤ)
      + ((n : ℤ) + 4) * ((n : ℤ) + 7) * ((n : ℤ) + 9) * ((n : ℤ) + 10) *
        (OMA.S_oeis_a251598.a n : ℤ) = 0 := by
  intro n hn
  let F := Matrix.det (Matrix.of fun i l : Fin 4 => entryBesselPS i.val l.val)
  have hF : ∀ k : ℕ, PowerSeries.coeff (2 * k) F =
      (OMA.S_oeis_a251598.a k : ℚ) / ((2 * k).factorial : ℚ) := by
    intro k
    have h1 := congrArg (PowerSeries.coeff (2 * k)) section5_bessel_det
    change PowerSeries.coeff (2 * k) (extract4 rhoWt (PowerSeries.C (deltaDetK ℚ) * expR sPoly)) =
      PowerSeries.coeff (2 * k) F at h1
    rw [← h1, extract4, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, expR, PowerSeries.coeff_mk,
        Algebra.mul_smul_comm, coeffK_smul, ← deltaProdK_eq_deltaDetK, ← a_eq_character_coeff k]
    ring
  have hzero : PowerSeries.coeff (2 * n + 28) (evalPS totalCert) = 0 := by
    rw [totalCert_eq_nil]; simp [evalPS]
  unfold totalCert at hzero
  simp only [evalPS_merge3, evalPS_scale3, map_add, PowerSeries.coeff_C_mul,
    coeff_applyRoots_28, coeff_applyCubicQ_28, evalPS_shiftXPos] at hzero
  have hg0 : PowerSeries.coeff (2 * n + 28) (evalPS det4Poly) =
      (OMA.S_oeis_a251598.a n : ℚ) / ((2 * n).factorial : ℚ) := by
    rw [evalPS_det4Poly, coeff_X_pow_mul 28 (2 * n) F, hF n]
  have hg2 : PowerSeries.coeff (2 * n + 28) (PowerSeries.X ^ 2 * evalPS det4Poly) =
      (OMA.S_oeis_a251598.a (n - 1) : ℚ) / ((2 * (n - 1)).factorial : ℚ) := by
    rw [evalPS_det4Poly, ← mul_assoc, ← pow_add,
        show 2 * n + 28 = 2 * (n - 1) + (2 + 28) by omega,
        coeff_X_pow_mul (2 + 28) (2 * (n - 1)) F, hF (n - 1)]
  have hg4 : PowerSeries.coeff (2 * n + 28) (PowerSeries.X ^ 4 * evalPS det4Poly) =
      (OMA.S_oeis_a251598.a (n - 2) : ℚ) / ((2 * (n - 2)).factorial : ℚ) := by
    rw [evalPS_det4Poly, ← mul_assoc, ← pow_add,
        show 2 * n + 28 = 2 * (n - 2) + (4 + 28) by omega,
        coeff_X_pow_mul (4 + 28) (2 * (n - 2)) F, hF (n - 2)]
  rw [hg0, hg2, hg4] at hzero
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hzero
  have hf4 : ((2 * n).factorial : ℚ) =
      ((2 * n : ℕ) : ℚ) * ((2 * n - 1 : ℕ) : ℚ) * ((2 * n - 2 : ℕ) : ℚ) *
      ((2 * n - 3 : ℕ) : ℚ) * ((2 * (n - 2)).factorial : ℚ) := by
    have e1 : 2 * n = (2 * n - 1) + 1 := by omega
    have e2 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    have e3 : 2 * n - 2 = (2 * n - 3) + 1 := by omega
    have e4 : 2 * n - 3 = 2 * (n - 2) + 1 := by omega
    rw [e1, Nat.factorial_succ, e2, Nat.factorial_succ, e3, Nat.factorial_succ, e4, Nat.factorial_succ]
    push_cast; ring
  have hf2 : ((2 * (n - 1)).factorial : ℚ) =
      ((2 * n - 2 : ℕ) : ℚ) * ((2 * n - 3 : ℕ) : ℚ) * ((2 * (n - 2)).factorial : ℚ) := by
    have e1 : 2 * (n - 1) = (2 * n - 3) + 1 := by omega
    have e2 : 2 * n - 3 = 2 * (n - 2) + 1 := by omega
    have e3 : (2 * n - 3) + 1 = 2 * n - 2 := by omega
    rw [e1, Nat.factorial_succ]
    conv_lhs => arg 1; rw [e3]
    rw [e2, Nat.factorial_succ]
    push_cast; ring
  have hcast1 : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast2 : ((2 * n - 2 : ℕ) : ℚ) = 2 * (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast3 : ((2 * n - 3 : ℕ) : ℚ) = 2 * (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast0 : ((2 * n : ℕ) : ℚ) = 2 * (n : ℚ) := by push_cast; ring
  rw [hf4, hf2, hcast0, hcast1, hcast2, hcast3] at hzero
  set fbase : ℚ := ((2 * (n - 2)).factorial : ℚ)
  have hfbase_ne : fbase ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn_ge : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnz0 : (2 * (n : ℚ)) ≠ 0 := by linarith
  have hnz1 : (2 * (n : ℚ) - 1) ≠ 0 := by linarith
  have hnz2 : (2 * (n : ℚ) - 2) ≠ 0 := by linarith
  have hnz3 : (2 * (n : ℚ) - 3) ≠ 0 := by linarith
  have hnz_n1 : (n : ℚ) - 1 ≠ 0 := by linarith
  let R : ℚ :=
    256 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 1) * ((n : ℚ) + 3) * (2 * (n : ℚ) - 3) *
      (OMA.S_oeis_a251598.a (n - 2) : ℚ)
    - 4 * (2 * (n : ℚ) - 1) * (10 * (n : ℚ) ^ 3 + 137 * (n : ℚ) ^ 2 + 521 * (n : ℚ) + 432) *
      (OMA.S_oeis_a251598.a (n - 1) : ℚ)
    + ((n : ℚ) + 4) * ((n : ℚ) + 7) * ((n : ℚ) + 9) * ((n : ℚ) + 10) *
      (OMA.S_oeis_a251598.a n : ℚ)
  have hcleared : (16 : ℚ) * R = 0 := by
    have hdiv : ((16 : ℚ) * R) / fbase = 0 := by
      rw [← hzero]
      dsimp only [R]
      field_simp
      push_cast
      ring
    exact (div_eq_zero_iff.mp hdiv).resolve_right hfbase_ne
  have hq :
      256 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 1) * ((n : ℚ) + 3) * (2 * (n : ℚ) - 3) *
        (OMA.S_oeis_a251598.a (n - 2) : ℚ)
      - 4 * (2 * (n : ℚ) - 1) * (10 * (n : ℚ) ^ 3 + 137 * (n : ℚ) ^ 2 + 521 * (n : ℚ) + 432) *
        (OMA.S_oeis_a251598.a (n - 1) : ℚ)
      + ((n : ℚ) + 4) * ((n : ℚ) + 7) * ((n : ℚ) + 9) * ((n : ℚ) + 10) *
        (OMA.S_oeis_a251598.a n : ℚ) = 0 := by
    linarith
  exact_mod_cast hq

end Sp8WeinerProof

theorem OMA.solution : type_of% @OMA.S_oeis_a251598.main := Sp8WeinerProof.main_thm
