import OMAStatements.S_mo_178138
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.GroupTheory.Perm.Basic

/-!
# Proof of MathOverflow 178138: Explicit description of graded (counital) cofree cocommutative coalgebras

We prove both parts of `OMA.S_mo_178138.main`:
1. Using a vector-space basis `b` of `V`, we build the tensor-power basis `powBasis b n` of
   `TensorPow k V n`, express the deconcatenation equivalence `splitTensor p q` and adjacent
   transpositions `swapAdj n i` on basis elements, and factor the block-swap permutation
   `blockSwap p q` into `p * q` adjacent transpositions (`IsAdjProd`). This yields counitality,
   coassociativity, and graded cocommutativity (`comm_split_general`) for any eigenspace with
   eigenvalue `s ∈ {-1, 1}` under all adjacent swaps.
2. Using subspace projections `subspaceProj` and dual-slice characterization
   (`map_subtype_proj_eq`), we restrict `splitTensor` to `AltSubspace k V` (defining the exterior
   coalgebra `AltCoalg k V` with Koszul sign `(-1)^{pq}`) and to `DivPowSub k V` (defining the
   divided power coalgebra `DivPowCoalg k V` concentrated in even degrees `2m`).
3. For any connected `ℕ`-graded counital graded-cocommutative coalgebra `C`:
   - In Case (i), any linear map `f : C.carrier 1 →ₗ[k] V` lifts uniquely via iterated
     comultiplication `iterAlt C f` to a graded coalgebra morphism `C → AltCoalg k V`, where
     alternation follows from `C.coassoc` and `C.cocomm 2 1 1` (sign `-1`).
   - In Case (ii), any linear map `f : C.carrier 2 →ₗ[k] V` lifts uniquely via `iterSym C f` in
     even degrees (and `0` in odd degrees) to a graded coalgebra morphism `C → DivPowCoalg k V`,
     where symmetry follows from `C.coassoc` and `C.cocomm 4 2 2` (sign `(-1)^4 = 1`).
-/

open scoped TensorProduct
open OMA.S_mo_178138

namespace OMA.P_mo_178138

noncomputable section

/-! ### Part 1: Subspace projections and dual-slice membership in tensor products -/

section SubspaceProjections

variable {k M M₁ M₂ N : Type} [Field k]
  [AddCommGroup M] [Module k M]
  [AddCommGroup M₁] [Module k M₁]
  [AddCommGroup M₂] [Module k M₂]
  [AddCommGroup N] [Module k N]

/-- A chosen linear retraction `M →ₗ[k] S` onto any subspace `S` of a vector space `M`. -/
def subspaceProj (S : Submodule k M) : M →ₗ[k] S :=
  let h := Submodule.exists_isCompl S
  S.projectionOnto h.choose h.choose_spec

lemma subspaceProj_subtype (S : Submodule k M) (s : S) : subspaceProj S s.val = s := by
  unfold subspaceProj
  exact Submodule.projectionOnto_apply_left _ s

lemma subspaceProj_comp_subtype (S : Submodule k M) :
    (subspaceProj S).comp S.subtype = LinearMap.id := by
  ext s
  exact congrArg Subtype.val (subspaceProj_subtype S s)

lemma map_subtype_injective (S₁ : Submodule k M₁) (S₂ : Submodule k M₂) :
    Function.Injective (TensorProduct.map S₁.subtype S₂.subtype) := by
  refine Function.LeftInverse.injective
    (g := TensorProduct.map (subspaceProj S₁) (subspaceProj S₂)) ?_
  intro x
  change (TensorProduct.map (subspaceProj S₁) (subspaceProj S₂)).comp
    (TensorProduct.map S₁.subtype S₂.subtype) x = x
  rw [← TensorProduct.map_comp, subspaceProj_comp_subtype, subspaceProj_comp_subtype,
    TensorProduct.map_id, LinearMap.id_apply]

lemma eq_zero_of_lTensor_dual_eq_zero (y : N ⊗[k] M)
    (h : ∀ φ : M →ₗ[k] k, TensorProduct.rid k N (φ.lTensor N y) = 0) : y = 0 := by
  let bN := Module.Basis.ofVectorSpace k N
  let bM := Module.Basis.ofVectorSpace k M
  let b := bN.tensorProduct bM
  have hrepr : ∀ p, b.repr y p = 0 := by
    rintro ⟨i, j⟩
    have hcoord : ∀ z : N ⊗[k] M,
        b.repr z (i, j) = bN.repr (TensorProduct.rid k N ((bM.coord j).lTensor N z)) i := by
      intro z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro n m
        simp [b, Module.Basis.tensorProduct_repr_tmul_apply]
      · intro z₁ z₂ hz₁ hz₂
        simp [map_add, hz₁, hz₂]
    rw [hcoord y, h (bM.coord j), map_zero, Finsupp.zero_apply]
  apply b.repr.injective
  ext p
  simp [hrepr p]

lemma eq_zero_of_rTensor_dual_eq_zero (y : N ⊗[k] M)
    (h : ∀ φ : N →ₗ[k] k, TensorProduct.lid k M (φ.rTensor M y) = 0) : y = 0 := by
  let bN := Module.Basis.ofVectorSpace k N
  let bM := Module.Basis.ofVectorSpace k M
  let b := bN.tensorProduct bM
  have hrepr : ∀ p, b.repr y p = 0 := by
    rintro ⟨i, j⟩
    have hcoord : ∀ z : N ⊗[k] M,
        b.repr z (i, j) = bM.repr (TensorProduct.lid k M ((bN.coord i).rTensor M z)) j := by
      intro z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro n m
        simp only [b, Module.Basis.tensorProduct_repr_tmul_apply, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Module.Basis.coord_apply, mul_comm]
      · intro z₁ z₂ hz₁ hz₂
        simp [map_add, hz₁, hz₂]
    rw [hcoord y, h (bN.coord i), map_zero, Finsupp.zero_apply]
  apply b.repr.injective
  ext p
  simp [hrepr p]

lemma rid_lTensor_rTensor_comm (f : M₁ →ₗ[k] N) (φ : M₂ →ₗ[k] k) (x : M₁ ⊗[k] M₂) :
    TensorProduct.rid k N (φ.lTensor N (f.rTensor M₂ x)) =
      f (TensorProduct.rid k M₁ (φ.lTensor M₁ x)) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro m₁ m₂
    simp [map_smul]
  · intro x₁ x₂ hx₁ hx₂
    simp [map_add, hx₁, hx₂]

lemma lid_rTensor_lTensor_comm (g : M₂ →ₗ[k] N) (ψ : M₁ →ₗ[k] k) (x : M₁ ⊗[k] M₂) :
    TensorProduct.lid k N (ψ.rTensor N (g.lTensor M₁ x)) =
      g (TensorProduct.lid k M₂ (ψ.rTensor M₂ x)) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro m₁ m₂
    simp [map_smul]
  · intro x₁ x₂ hx₁ hx₂
    simp [map_add, hx₁, hx₂]

lemma map_subtype_proj_eq (S₁ : Submodule k M₁) (S₂ : Submodule k M₂) (x : M₁ ⊗[k] M₂)
    (h₁ : ∀ φ : M₂ →ₗ[k] k, TensorProduct.rid k M₁ (φ.lTensor M₁ x) ∈ S₁)
    (h₂ : ∀ ψ : M₁ →ₗ[k] k, TensorProduct.lid k M₂ (ψ.rTensor M₂ x) ∈ S₂) :
    TensorProduct.map S₁.subtype S₂.subtype
      (TensorProduct.map (subspaceProj S₁) (subspaceProj S₂) x) = x := by
  let p₁ : M₁ →ₗ[k] M₁ := S₁.subtype.comp (subspaceProj S₁)
  let p₂ : M₂ →ₗ[k] M₂ := S₂.subtype.comp (subspaceProj S₂)
  have hp₁ : p₁.rTensor M₂ x = x := by
    have hdiff : (LinearMap.id - p₁).rTensor M₂ x = 0 := by
      apply eq_zero_of_lTensor_dual_eq_zero
      intro φ
      rw [rid_lTensor_rTensor_comm]
      have hmem := h₁ φ
      simp only [LinearMap.sub_apply, LinearMap.id_apply, p₁, LinearMap.comp_apply,
        Submodule.coe_subtype]
      have hsub := subspaceProj_subtype S₁ ⟨_, hmem⟩
      rw [hsub, sub_self]
    have hsub_eq : (LinearMap.id - p₁).rTensor M₂ x = x - p₁.rTensor M₂ x := by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a b; simp
      · intro a b ha hb; simp [map_add, ha, hb, add_sub_add_comm]
    rw [hsub_eq] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  have hp₂ : p₂.lTensor M₁ x = x := by
    have hdiff : (LinearMap.id - p₂).lTensor M₁ x = 0 := by
      apply eq_zero_of_rTensor_dual_eq_zero
      intro ψ
      rw [lid_rTensor_lTensor_comm]
      have hmem := h₂ ψ
      simp only [LinearMap.sub_apply, LinearMap.id_apply, p₂, LinearMap.comp_apply,
        Submodule.coe_subtype]
      have hsub := subspaceProj_subtype S₂ ⟨_, hmem⟩
      rw [hsub, sub_self]
    have hsub_eq : (LinearMap.id - p₂).lTensor M₁ x = x - p₂.lTensor M₁ x := by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a b; simp
      · intro a b ha hb; simp [map_add, ha, hb, add_sub_add_comm]
    rw [hsub_eq] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  change (TensorProduct.map S₁.subtype S₂.subtype).comp
    (TensorProduct.map (subspaceProj S₁) (subspaceProj S₂)) x = x
  rw [← TensorProduct.map_comp]
  have hsplit : TensorProduct.map p₁ p₂ = (p₁.rTensor M₂).comp (p₂.lTensor M₁) := by
    ext a b; rfl
  change TensorProduct.map p₁ p₂ x = x
  rw [hsplit, LinearMap.comp_apply, hp₂, hp₁]

end SubspaceProjections

/-! ### Part 2: Tensor power basis, deconcatenation, and block-swap permutation -/

section TensorPowBasis

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]

/-- Canonical linear equivalence `TensorPow k V m ≃ₗ[k] TensorPow k V n` along `m = n`. -/
def tensorCast {m n : ℕ} (h : m = n) : TensorPow k V m ≃ₗ[k] TensorPow k V n :=
  h ▸ LinearEquiv.refl k (TensorPow k V m)

@[simp] lemma tensorCast_rfl (m : ℕ) :
    tensorCast k V (rfl : m = m) = LinearEquiv.refl k (TensorPow k V m) := rfl

lemma tensorCast_trans {m n r : ℕ} (h₁ : m = n) (h₂ : n = r) (x : TensorPow k V m) :
    tensorCast k V h₂ (tensorCast k V h₁ x) = tensorCast k V (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma swapAdj_tensorCast {m₁ m₂ : ℕ} (h : m₁ = m₂) (i : ℕ) (hi : i + 1 < m₂)
    (x : TensorPow k V m₁) :
    swapAdj k V m₂ i hi (tensorCast k V h x) =
      tensorCast k V h (swapAdj k V m₁ i (by omega) x) := by
  subst h; rfl

/-- Deconcatenation equivalence `V^{⊗(p+q)} ≃ₗ[k] V^{⊗p} ⊗ V^{⊗q}`. -/
def splitTensor : ∀ p q : ℕ, TensorPow k V (p + q) ≃ₗ[k] TensorPow k V p ⊗[k] TensorPow k V q
  | p, 0 => (TensorProduct.rid k (TensorPow k V p)).symm
  | p, q + 1 =>
    (TensorProduct.congr (splitTensor p q) (LinearEquiv.refl k V)).trans
      (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) V)

/-- Equivalence `(Fin n → ι) × ι ≃ (Fin (n + 1) → ι)` via `Fin.snoc`. -/
def finSnocEquiv (ι : Type) (n : ℕ) : (Fin n → ι) × ι ≃ (Fin (n + 1) → ι) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last n))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv w := Fin.snoc_init_self w

/-- Induced basis of `TensorPow k V n` indexed by tuples `Fin n → ι`. -/
def powBasis {ι : Type} (b : Module.Basis ι k V) :
    ∀ n : ℕ, Module.Basis (Fin n → ι) k (TensorPow k V n)
  | 0 => Module.Basis.singleton (Fin 0 → ι) k
  | n + 1 => ((powBasis b n).tensorProduct b).reindex (finSnocEquiv ι n)

lemma powBasis_zero {ι : Type} (b : Module.Basis ι k V) (w : Fin 0 → ι) :
    powBasis k V b 0 w = (1 : k) := by
  change Module.Basis.singleton (Fin 0 → ι) k w = 1
  simp [Module.Basis.singleton_apply]

lemma powBasis_succ {ι : Type} (b : Module.Basis ι k V) (n : ℕ) (w : Fin (n + 1) → ι) :
    powBasis k V b (n + 1) w = powBasis k V b n (Fin.init w) ⊗ₜ[k] b (w (Fin.last n)) := by
  change (((powBasis k V b n).tensorProduct b).reindex (finSnocEquiv ι n)) w = _
  rw [Module.Basis.reindex_apply]
  dsimp [finSnocEquiv]
  exact Module.Basis.tensorProduct_apply (powBasis k V b n) b (Fin.init w) (w (Fin.last n))

lemma tensorCast_powBasis {ι : Type} (b : Module.Basis ι k V) {m n : ℕ} (h : m = n)
    (w : Fin m → ι) :
    tensorCast k V h (powBasis k V b m w) = powBasis k V b n (w ∘ Fin.cast h.symm) := by
  subst h
  rfl

lemma splitTensor_powBasis {ι : Type} (b : Module.Basis ι k V) (p : ℕ) :
    ∀ (q : ℕ) (w : Fin (p + q) → ι),
      splitTensor k V p q (powBasis k V b (p + q) w) =
        powBasis k V b p (fun i => w (Fin.castAdd q i)) ⊗ₜ[k]
          powBasis k V b q (fun j => w (Fin.natAdd p j))
  | 0, w => by
    simp only [splitTensor, powBasis_zero]
    exact congrArg (· ⊗ₜ[k] (1 : k)) (congrArg (powBasis k V b p) (funext fun i => by simp))
  | q + 1, w => by
    change (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) V)
      ((TensorProduct.congr (splitTensor k V p q) (LinearEquiv.refl k V))
        (powBasis k V b (p + q + 1) w)) = _
    rw [powBasis_succ, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      splitTensor_powBasis b p q (Fin.init w), TensorProduct.assoc_tmul]
    rw [powBasis_succ k V b q (fun j => w (Fin.natAdd p j))]
    have hL : (fun i : Fin p => Fin.init w (Fin.castAdd q i)) =
        (fun i : Fin p => w (Fin.castAdd (q + 1) i)) := by
      funext i; rfl
    have hM : (fun j : Fin q => Fin.init w (Fin.natAdd p j)) =
        Fin.init (fun j : Fin (q + 1) => w (Fin.natAdd p j)) := by
      funext j; rfl
    have hR : w (Fin.last (p + q)) = w (Fin.natAdd p (Fin.last q)) := by
      congr 1
    rw [hL, hM, hR]
    rfl

/-- Adjacent transposition permutation on `Fin n` swapping `i` and `i + 1`. -/
def adjPerm (n i : ℕ) (h : i + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩

lemma adjPerm_apply_val (n i : ℕ) (h : i + 1 < n) (x : Fin n) :
    (adjPerm n i h x).val =
      if x.val = i then i + 1
      else if x.val = i + 1 then i
      else x.val := by
  dsimp [adjPerm]
  by_cases h1 : x.val = i
  · have hx : x = ⟨i, by omega⟩ := Fin.ext h1
    rw [hx, Equiv.swap_apply_left]; simp
  · by_cases h2 : x.val = i + 1
    · have hx : x = ⟨i + 1, h⟩ := Fin.ext h2
      rw [hx, Equiv.swap_apply_right]; simp [h1]
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · simp [h1, h2]
      · intro heq; exact h1 (congrArg Fin.val heq)
      · intro heq; exact h2 (congrArg Fin.val heq)

lemma swapAdj_eq_last (m : ℕ) (h : m + 1 < m + 2) :
    swapAdj k V (m + 2) m h = swapLastTwo k (TensorPow k V m) V := by
  dsimp only [swapAdj]
  exact dif_pos rfl

lemma swapAdj_eq_rTensor (m i : ℕ) (h : i + 1 < m + 2) (hi : i ≠ m) :
    swapAdj k V (m + 2) i h = (swapAdj k V (m + 1) i (by omega)).rTensor V := by
  dsimp only [swapAdj]
  exact dif_neg hi

lemma swapAdj_powBasis {ι : Type} (b : Module.Basis ι k V) :
    ∀ (n i : ℕ) (h : i + 1 < n) (w : Fin n → ι),
      swapAdj k V n i h (powBasis k V b n w) = powBasis k V b n (w ∘ adjPerm n i h)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 1, _, h, _ => absurd h (by omega)
  | m + 2, i, h, w => by
    by_cases hi : i = m
    · subst i
      rw [swapAdj_eq_last k V m h, powBasis_succ, powBasis_succ, powBasis_succ, powBasis_succ]
      change (TensorProduct.assoc k (TensorPow k V m) V V).symm
        (((TensorProduct.comm k V V).toLinearMap.lTensor (TensorPow k V m))
          ((TensorProduct.assoc k (TensorPow k V m) V V)
            ((powBasis k V b m (Fin.init (Fin.init w)) ⊗ₜ[k] b (Fin.init w (Fin.last m))) ⊗ₜ[k]
              b (w (Fin.last (m + 1)))))) = _
      rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul]
      have h1 : Fin.init (Fin.init w) = Fin.init (Fin.init (w ∘ adjPerm (m + 2) m h)) := by
        funext j
        simp only [Function.comp_apply, Fin.init]
        congr 1; ext
        rw [adjPerm_apply_val]
        have hj := j.isLt
        simp only [Fin.val_castSucc]
        split_ifs <;> omega
      have h2 : w (Fin.last (m + 1)) = (Fin.init (w ∘ adjPerm (m + 2) m h)) (Fin.last m) := by
        simp only [Function.comp_apply, Fin.init]
        congr 1; ext
        rw [adjPerm_apply_val]
        simp only [Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      have h3 : Fin.init w (Fin.last m) = (w ∘ adjPerm (m + 2) m h) (Fin.last (m + 1)) := by
        simp only [Function.comp_apply, Fin.init]
        congr 1; ext
        rw [adjPerm_apply_val]
        simp only [Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      rw [h1, h2, h3]
      rfl
    · rw [swapAdj_eq_rTensor k V m i h hi, powBasis_succ k V b (m + 1) w,
        powBasis_succ k V b (m + 1) (w ∘ adjPerm (m + 2) i h)]
      change swapAdj k V (m + 1) i (by omega) (powBasis k V b (m + 1) (Fin.init w)) ⊗ₜ[k]
          b (w (Fin.last (m + 1))) = _
      rw [swapAdj_powBasis b (m + 1) i (by omega) (Fin.init w)]
      have h1 : Fin.init w ∘ adjPerm (m + 1) i (by omega) =
          Fin.init (w ∘ adjPerm (m + 2) i h) := by
        funext j
        simp only [Function.comp_apply, Fin.init]
        congr 1; ext
        have hv1 := adjPerm_apply_val (m + 1) i (by omega) j
        have hv2 := adjPerm_apply_val (m + 2) i h j.castSucc
        simp only [Fin.val_castSucc] at hv2 ⊢
        omega
      have h2 : w (Fin.last (m + 1)) = (w ∘ adjPerm (m + 2) i h) (Fin.last (m + 1)) := by
        simp only [Function.comp_apply]
        congr 1; ext
        rw [adjPerm_apply_val]
        simp only [Fin.val_last]
        split_ifs <;> omega
      rw [h1, h2]

/-- Linear left action of `σ : Equiv.Perm (Fin n)` on `TensorPow k V n` via `powBasis b n`. -/
def permAct {ι : Type} (b : Module.Basis ι k V) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    TensorPow k V n →ₗ[k] TensorPow k V n :=
  (powBasis k V b n).constr k (fun w => powBasis k V b n (w ∘ σ.symm))

lemma permAct_apply {ι : Type} (b : Module.Basis ι k V) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (w : Fin n → ι) :
    permAct k V b n σ (powBasis k V b n w) = powBasis k V b n (w ∘ σ.symm) := by
  simp [permAct]

lemma permAct_one {ι : Type} (b : Module.Basis ι k V) (n : ℕ) :
    permAct k V b n 1 = LinearMap.id := by
  apply (powBasis k V b n).ext
  intro w
  rw [permAct_apply, LinearMap.id_apply]
  exact congrArg (powBasis k V b n) (funext fun j => rfl)

lemma permAct_mul {ι : Type} (b : Module.Basis ι k V) (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permAct k V b n (σ * τ) = (permAct k V b n σ).comp (permAct k V b n τ) := by
  apply (powBasis k V b n).ext
  intro w
  rw [LinearMap.comp_apply, permAct_apply, permAct_apply, permAct_apply]
  exact congrArg (powBasis k V b n) (funext fun j => rfl)

lemma permAct_adjPerm {ι : Type} (b : Module.Basis ι k V) (n i : ℕ) (h : i + 1 < n) :
    permAct k V b n (adjPerm n i h) = swapAdj k V n i h := by
  apply (powBasis k V b n).ext
  intro w
  rw [permAct_apply, swapAdj_powBasis]
  exact congrArg (powBasis k V b n) (funext fun j => by
    simp [adjPerm, Equiv.symm_swap])

/-- Inductive predicate witnessing that `σ : Equiv.Perm (Fin n)` is a product of `m` adjacent
transpositions. -/
inductive IsAdjProd (n : ℕ) : ℕ → Equiv.Perm (Fin n) → Prop
  | one : IsAdjProd n 0 1
  | mul_adj {m : ℕ} {σ : Equiv.Perm (Fin n)} (i : ℕ) (h : i + 1 < n) :
      IsAdjProd n m σ → IsAdjProd n (m + 1) (adjPerm n i h * σ)

lemma permAct_of_isAdjProd {ι : Type} (b : Module.Basis ι k V) {n m : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : IsAdjProd n m σ) (s : k) (x : TensorPow k V n)
    (hx : ∀ i (h : i + 1 < n), swapAdj k V n i h x = s • x) :
    permAct k V b n σ x = s ^ m • x := by
  induction hσ with
  | one =>
    rw [permAct_one, LinearMap.id_apply, pow_zero, one_smul]
  | mul_adj i h _ ih =>
    rw [permAct_mul, LinearMap.comp_apply, ih, map_smul, permAct_adjPerm, hx i h,
      smul_smul, ← pow_succ]

lemma IsAdjProd.mul {n m₁ m₂ : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : IsAdjProd n m₁ σ₁) (h₂ : IsAdjProd n m₂ σ₂) :
    IsAdjProd n (m₁ + m₂) (σ₁ * σ₂) := by
  induction h₁ with
  | one =>
    simpa using h₂
  | mul_adj i h _ ih =>
    rw [mul_assoc, Nat.succ_add]
    exact IsAdjProd.mul_adj i h ih

/-- Embed `Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` fixing `Fin.last n`. -/
def embedPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun x := if h : x.val < n then (σ ⟨x.val, h⟩).castSucc else Fin.last n
  invFun x := if h : x.val < n then (σ.symm ⟨x.val, h⟩).castSucc else Fin.last n
  left_inv x := by
    have hx := x.isLt
    by_cases h1 : x.val < n
    · simp only [dif_pos h1]
      rw [dif_pos (by simp [(σ ⟨x.val, h1⟩).isLt])]
      ext; simp
    · simp only [dif_neg h1]
      rw [dif_neg (by simp [Fin.last])]
      ext; simp [Fin.last]; omega
  right_inv x := by
    have hx := x.isLt
    by_cases h1 : x.val < n
    · simp only [dif_pos h1]
      rw [dif_pos (by simp [(σ.symm ⟨x.val, h1⟩).isLt])]
      ext; simp
    · simp only [dif_neg h1]
      rw [dif_neg (by simp [Fin.last])]
      ext; simp [Fin.last]; omega

lemma embedPerm_apply_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (n + 1)) :
    (embedPerm σ x).val = if h : x.val < n then (σ ⟨x.val, h⟩).val else n := by
  dsimp [embedPerm]
  split_ifs <;> simp [Fin.last]

lemma embedPerm_one (n : ℕ) : embedPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  have hx := x.isLt
  rw [embedPerm_apply_val]
  simp only [Equiv.Perm.coe_one, id_eq]
  split_ifs <;> omega

lemma embedPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    embedPerm (σ * τ) = embedPerm σ * embedPerm τ := by
  ext x
  have hx := x.isLt
  rw [Equiv.Perm.mul_apply, embedPerm_apply_val, embedPerm_apply_val, embedPerm_apply_val]
  by_cases h : x.val < n
  · rw [dif_pos h, dif_pos h, dif_pos (τ ⟨x.val, h⟩).isLt]
    rfl
  · rw [dif_neg h, dif_neg h, dif_neg (by omega)]

lemma embedPerm_adjPerm {n i : ℕ} (h : i + 1 < n) :
    embedPerm (adjPerm n i h) = adjPerm (n + 1) i (by omega) := by
  ext x
  have hxlt := x.isLt
  rw [embedPerm_apply_val, adjPerm_apply_val]
  by_cases hx : x.val < n
  · rw [dif_pos hx, adjPerm_apply_val]
  · rw [dif_neg hx]
    split_ifs <;> omega

lemma IsAdjProd.embed {n m : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : IsAdjProd n m σ) :
    IsAdjProd (n + 1) m (embedPerm σ) := by
  induction hσ with
  | one =>
    rw [embedPerm_one]
    exact IsAdjProd.one
  | mul_adj i h _ ih =>
    rw [embedPerm_mul, embedPerm_adjPerm h]
    exact IsAdjProd.mul_adj i (by omega) ih

/-- Cycle moving position `a + b` left to position `a`, shifting `a, ..., a + b - 1` right by `1`. -/
def shiftLeft (n a : ℕ) : ∀ (b : ℕ), a + b < n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | b + 1, h => shiftLeft n a b (by omega) * adjPerm n (a + b) h

lemma isAdjProd_shiftLeft (n a : ℕ) :
    ∀ (b : ℕ) (h : a + b < n), IsAdjProd n b (shiftLeft n a b h)
  | 0, _ => IsAdjProd.one
  | b + 1, h => by
    unfold shiftLeft
    have h1 : IsAdjProd n 1 (adjPerm n (a + b) h) := by
      simpa using IsAdjProd.mul_adj (a + b) h IsAdjProd.one
    exact (isAdjProd_shiftLeft n a b (by omega)).mul h1

lemma shiftLeft_apply (n a : ℕ) :
    ∀ (b : ℕ) (h : a + b < n) (x : Fin n),
      (shiftLeft n a b h x).val =
        if x.val < a then x.val
        else if x.val < a + b then x.val + 1
        else if x.val = a + b then a
        else x.val
  | 0, _, x => by
    simp only [shiftLeft, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | b + 1, h, x => by
    unfold shiftLeft
    rw [Equiv.Perm.mul_apply, shiftLeft_apply n a b (by omega), adjPerm_apply_val]
    split_ifs <;> omega

/-- Block-swap permutation on `Fin (p + q)` swapping the first `p` and last `q` entries. -/
def blockSwap (p q : ℕ) : Equiv.Perm (Fin (p + q)) where
  toFun x := if h : x.val < p then ⟨x.val + q, by omega⟩ else ⟨x.val - p, by omega⟩
  invFun x := if h : x.val < q then ⟨x.val + p, by omega⟩ else ⟨x.val - q, by omega⟩
  left_inv x := by
    have hx := x.isLt
    ext
    by_cases h : x.val < p
    · simp only [dif_pos h]
      have h2 : ¬(x.val + q < q) := by omega
      simp only [dif_neg h2]; omega
    · simp only [dif_neg h]
      have h2 : x.val - p < q := by omega
      simp only [dif_pos h2]; omega
  right_inv x := by
    have hx := x.isLt
    ext
    by_cases h : x.val < q
    · simp only [dif_pos h]
      have h2 : ¬(x.val + p < p) := by omega
      simp only [dif_neg h2]; omega
    · simp only [dif_neg h]
      have h2 : x.val - q < p := by omega
      simp only [dif_pos h2]; omega

lemma blockSwap_apply_val (p q : ℕ) (x : Fin (p + q)) :
    (blockSwap p q x).val = if x.val < p then x.val + q else x.val - p := by
  dsimp [blockSwap]
  split_ifs <;> rfl

lemma blockSwap_symm_apply_val (p q : ℕ) (x : Fin (p + q)) :
    ((blockSwap p q).symm x).val = if x.val < q then x.val + p else x.val - q := by
  dsimp [blockSwap]
  split_ifs <;> rfl

lemma blockSwap_zero (p : ℕ) : blockSwap p 0 = 1 := by
  ext x
  have hx := x.isLt
  rw [blockSwap_apply_val]
  simp only [Equiv.Perm.coe_one, id_eq]
  split_ifs <;> omega

lemma blockSwap_succ (p q : ℕ) :
    blockSwap p (q + 1) =
      shiftLeft (p + (q + 1)) q p (by omega) * embedPerm (blockSwap p q) := by
  ext x
  have hx := x.isLt
  rw [blockSwap_apply_val, Equiv.Perm.mul_apply, shiftLeft_apply, embedPerm_apply_val]
  by_cases hlt : x.val < p + q
  · simp only [dif_pos hlt, blockSwap_apply_val]
    split_ifs <;> omega
  · simp only [dif_neg hlt]
    split_ifs <;> omega

lemma isAdjProd_blockSwap (p : ℕ) :
    ∀ q : ℕ, IsAdjProd (p + q) (p * q) (blockSwap p q)
  | 0 => by
    rw [mul_zero, blockSwap_zero]
    exact IsAdjProd.one
  | q + 1 => by
    rw [blockSwap_succ]
    have h1 := isAdjProd_shiftLeft (p + (q + 1)) q p (by omega)
    have h2 := (isAdjProd_blockSwap p q).embed
    have hmul := h1.mul h2
    have hcount : p + p * q = p * (q + 1) := by ring
    rwa [hcount] at hmul

lemma comm_split_eq_permAct {ι : Type} (b : Module.Basis ι k V) (p q : ℕ)
    (x : TensorPow k V (p + q)) :
    (TensorProduct.comm k (TensorPow k V p) (TensorPow k V q)) (splitTensor k V p q x) =
      splitTensor k V q p
        (tensorCast k V (add_comm p q) (permAct k V b (p + q) (blockSwap p q) x)) := by
  have hlin :
      ((TensorProduct.comm k (TensorPow k V p) (TensorPow k V q)).toLinearMap.comp
        (splitTensor k V p q).toLinearMap) =
      ((splitTensor k V q p).toLinearMap.comp
        ((tensorCast k V (add_comm p q)).toLinearMap.comp
          (permAct k V b (p + q) (blockSwap p q)))) := by
    apply (powBasis k V b (p + q)).ext
    intro w
    change (TensorProduct.comm k (TensorPow k V p) (TensorPow k V q))
      (splitTensor k V p q (powBasis k V b (p + q) w)) =
      splitTensor k V q p
        (tensorCast k V (add_comm p q) (permAct k V b (p + q) (blockSwap p q) (powBasis k V b (p + q) w)))
    rw [splitTensor_powBasis, TensorProduct.comm_tmul, permAct_apply, tensorCast_powBasis,
      splitTensor_powBasis]
    have hL : (fun j : Fin q => w (Fin.natAdd p j)) =
        (fun j : Fin q => (w ∘ (blockSwap p q).symm ∘ Fin.cast (add_comm p q).symm) (Fin.castAdd p j)) := by
      funext j
      simp only [Function.comp_apply]
      congr 1; ext
      rw [blockSwap_symm_apply_val]
      have hj := j.isLt
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs <;> omega
    have hR : (fun i : Fin p => w (Fin.castAdd q i)) =
        (fun i : Fin p => (w ∘ (blockSwap p q).symm ∘ Fin.cast (add_comm p q).symm) (Fin.natAdd q i)) := by
      funext i
      simp only [Function.comp_apply]
      congr 1; ext
      rw [blockSwap_symm_apply_val]
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs <;> omega
    rw [hL, hR]
    rfl
  exact LinearMap.congr_fun hlin x

/-- Graded cocommutativity of `splitTensor` on any eigenspace of all adjacent swaps. -/
lemma comm_split_general (p q : ℕ) (s : k) (x : TensorPow k V (p + q))
    (hx : ∀ i (h : i + 1 < p + q), swapAdj k V (p + q) i h x = s • x) :
    (TensorProduct.comm k (TensorPow k V p) (TensorPow k V q)) (splitTensor k V p q x) =
      s ^ (p * q) • splitTensor k V q p (tensorCast k V (add_comm p q) x) := by
  let b := Module.Basis.ofVectorSpace k V
  rw [comm_split_eq_permAct k V b p q x,
    permAct_of_isAdjProd k V b (isAdjProd_blockSwap p q) s x hx,
    map_smul, map_smul]

lemma splitTensor_counit_left (n : ℕ) (x : TensorPow k V n) :
    TensorProduct.lid k (TensorPow k V n)
      (splitTensor k V 0 n (tensorCast k V (zero_add n).symm x)) = x := by
  let b := Module.Basis.ofVectorSpace k V
  have hlin :
      (TensorProduct.lid k (TensorPow k V n)).toLinearMap.comp
        ((splitTensor k V 0 n).toLinearMap.comp (tensorCast k V (zero_add n).symm).toLinearMap) =
      LinearMap.id := by
    apply (powBasis k V b n).ext
    intro w
    change TensorProduct.lid k (TensorPow k V n)
      (splitTensor k V 0 n (tensorCast k V (zero_add n).symm (powBasis k V b n w))) =
      powBasis k V b n w
    rw [tensorCast_powBasis, splitTensor_powBasis, powBasis_zero]
    change TensorProduct.lid k (TensorPow k V n)
      ((1 : k) ⊗ₜ[k] powBasis k V b n _) = powBasis k V b n w
    rw [TensorProduct.lid_tmul, one_smul]
    exact congrArg (powBasis k V b n) (funext fun i => by simp)
  exact LinearMap.congr_fun hlin x

lemma splitTensor_counit_right (n : ℕ) (x : TensorPow k V n) :
    TensorProduct.rid k (TensorPow k V n)
      (splitTensor k V n 0 (tensorCast k V (add_zero n).symm x)) = x := by
  change TensorProduct.rid k (TensorPow k V n) ((TensorProduct.rid k (TensorPow k V n)).symm x) = x
  exact (TensorProduct.rid k (TensorPow k V n)).apply_symm_apply x

lemma splitTensor_coassoc (p q r : ℕ) (x : TensorPow k V (p + q + r)) :
    (splitTensor k V p q).toLinearMap.rTensor (TensorPow k V r) (splitTensor k V (p + q) r x) =
      (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).symm
        ((splitTensor k V q r).toLinearMap.lTensor (TensorPow k V p)
          (splitTensor k V p (q + r) (tensorCast k V (add_assoc p q r) x))) := by
  let b := Module.Basis.ofVectorSpace k V
  have hlin :
      ((splitTensor k V p q).toLinearMap.rTensor (TensorPow k V r)).comp
        (splitTensor k V (p + q) r).toLinearMap =
      (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).symm.toLinearMap.comp
        (((splitTensor k V q r).toLinearMap.lTensor (TensorPow k V p)).comp
          ((splitTensor k V p (q + r)).toLinearMap.comp
            (tensorCast k V (add_assoc p q r)).toLinearMap)) := by
    apply (powBasis k V b (p + q + r)).ext
    intro w
    change (splitTensor k V p q).toLinearMap.rTensor (TensorPow k V r)
      (splitTensor k V (p + q) r (powBasis k V b (p + q + r) w)) =
      (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).symm
        ((splitTensor k V q r).toLinearMap.lTensor (TensorPow k V p)
          (splitTensor k V p (q + r) (tensorCast k V (add_assoc p q r) (powBasis k V b (p + q + r) w))))
    rw [splitTensor_powBasis, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, splitTensor_powBasis,
      tensorCast_powBasis, splitTensor_powBasis, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      splitTensor_powBasis, TensorProduct.assoc_symm_tmul]
    have h1 : (fun i : Fin p => w (Fin.castAdd r (Fin.castAdd q i))) =
        (fun i : Fin p => (w ∘ Fin.cast (add_assoc p q r).symm) (Fin.castAdd (q + r) i)) := by
      funext i; simp [Fin.castAdd]
    have h2 : (fun j : Fin q => w (Fin.castAdd r (Fin.natAdd p j))) =
        (fun j : Fin q => (w ∘ Fin.cast (add_assoc p q r).symm) (Fin.natAdd p (Fin.castAdd r j))) := by
      funext j; simp [Fin.castAdd, Fin.natAdd]
    have h3 : (fun l : Fin r => w (Fin.natAdd (p + q) l)) =
        (fun l : Fin r => (w ∘ Fin.cast (add_assoc p q r).symm) (Fin.natAdd p (Fin.natAdd q l))) := by
      funext l; simp [Fin.natAdd, add_assoc]
    rw [h1, h2, h3]
  exact LinearMap.congr_fun hlin x

lemma splitTensor_swapAdj_left (p q i : ℕ) (h : i + 1 < p) (x : TensorPow k V (p + q)) :
    splitTensor k V p q (swapAdj k V (p + q) i (by omega) x) =
      (swapAdj k V p i h).rTensor (TensorPow k V q) (splitTensor k V p q x) := by
  let b := Module.Basis.ofVectorSpace k V
  have hlin :
      (splitTensor k V p q).toLinearMap.comp (swapAdj k V (p + q) i (by omega)) =
      ((swapAdj k V p i h).rTensor (TensorPow k V q)).comp (splitTensor k V p q).toLinearMap := by
    apply (powBasis k V b (p + q)).ext
    intro w
    change splitTensor k V p q (swapAdj k V (p + q) i (by omega) (powBasis k V b (p + q) w)) =
      (swapAdj k V p i h).rTensor (TensorPow k V q) (splitTensor k V p q (powBasis k V b (p + q) w))
    rw [swapAdj_powBasis, splitTensor_powBasis, splitTensor_powBasis, LinearMap.rTensor_tmul,
      swapAdj_powBasis]
    have hL : (fun a : Fin p => (w ∘ adjPerm (p + q) i (by omega)) (Fin.castAdd q a)) =
        (fun a : Fin p => w (Fin.castAdd q a)) ∘ adjPerm p i h := by
      funext a
      simp only [Function.comp_apply]
      congr 1; ext
      rw [adjPerm_apply_val, Fin.val_castAdd, Fin.val_castAdd, adjPerm_apply_val]
    have hR : (fun c : Fin q => (w ∘ adjPerm (p + q) i (by omega)) (Fin.natAdd p c)) =
        (fun c : Fin q => w (Fin.natAdd p c)) := by
      funext c
      simp only [Function.comp_apply]
      congr 1; ext
      rw [adjPerm_apply_val]
      simp only [Fin.val_natAdd]
      split_ifs <;> omega
    rw [hL, hR]
  exact LinearMap.congr_fun hlin x

lemma splitTensor_swapAdj_right (p q j : ℕ) (h : j + 1 < q) (x : TensorPow k V (p + q)) :
    splitTensor k V p q (swapAdj k V (p + q) (p + j) (by omega) x) =
      (swapAdj k V q j h).lTensor (TensorPow k V p) (splitTensor k V p q x) := by
  let b := Module.Basis.ofVectorSpace k V
  have hlin :
      (splitTensor k V p q).toLinearMap.comp (swapAdj k V (p + q) (p + j) (by omega)) =
      ((swapAdj k V q j h).lTensor (TensorPow k V p)).comp (splitTensor k V p q).toLinearMap := by
    apply (powBasis k V b (p + q)).ext
    intro w
    change splitTensor k V p q (swapAdj k V (p + q) (p + j) (by omega) (powBasis k V b (p + q) w)) =
      (swapAdj k V q j h).lTensor (TensorPow k V p) (splitTensor k V p q (powBasis k V b (p + q) w))
    rw [swapAdj_powBasis, splitTensor_powBasis, splitTensor_powBasis, LinearMap.lTensor_tmul,
      swapAdj_powBasis]
    have hL : (fun a : Fin p => (w ∘ adjPerm (p + q) (p + j) (by omega)) (Fin.castAdd q a)) =
        (fun a : Fin p => w (Fin.castAdd q a)) := by
      funext a
      have ha := a.isLt
      simp only [Function.comp_apply]
      congr 1; ext
      rw [adjPerm_apply_val]
      simp only [Fin.val_castAdd]
      split_ifs <;> omega
    have hR : (fun c : Fin q => (w ∘ adjPerm (p + q) (p + j) (by omega)) (Fin.natAdd p c)) =
        (fun c : Fin q => w (Fin.natAdd p c)) ∘ adjPerm q j h := by
      funext c
      simp only [Function.comp_apply]
      congr 1; ext
      rw [adjPerm_apply_val, Fin.val_natAdd, Fin.val_natAdd, adjPerm_apply_val]
      split_ifs <;> omega
    rw [hL, hR]
  exact LinearMap.congr_fun hlin x

lemma lid_lTensor_splitTensor_one (n : ℕ) (x : TensorPow k V (n + 1)) :
    (TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V n) (splitTensor k V n 1 x) = x := by
  let b := Module.Basis.ofVectorSpace k V
  have hlin :
      ((TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V n)).comp
        (splitTensor k V n 1).toLinearMap = LinearMap.id := by
    apply (powBasis k V b (n + 1)).ext
    intro w
    change (TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V n)
      (splitTensor k V n 1 (powBasis k V b (n + 1) w)) = powBasis k V b (n + 1) w
    rw [splitTensor_powBasis, powBasis_succ k V b 0, powBasis_zero]
    change (TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V n)
      (powBasis k V b n (fun i => w (Fin.castAdd 1 i)) ⊗ₜ[k]
        ((1 : k) ⊗ₜ[k] b (w (Fin.natAdd n (Fin.last 0))))) = powBasis k V b (n + 1) w
    rw [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul, powBasis_succ]
    have hL : (fun i : Fin n => w (Fin.castAdd 1 i)) = Fin.init w := by
      funext i; rfl
    have hR : w (Fin.natAdd n (Fin.last 0)) = w (Fin.last n) := by
      congr 1
    rw [hL, hR]
  exact LinearMap.congr_fun hlin x

end TensorPowBasis

/-! ### Part 3: Case (i) — Exterior coalgebra `AltCoalg k V` and universal property -/

section Case1AltCoalg

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]

/-- Counit `Alt^0(V) ≃ₗ[k] k`. -/
def altCounit : AltSubspace k V 0 ≃ₗ[k] k where
  toFun t := t.val
  invFun c := ⟨c, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  left_inv t := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Deconcatenation comultiplication on `AltSubspace k V`. -/
def altComul (n p q : ℕ) (h : p + q = n) :
    AltSubspace k V n →ₗ[k] AltSubspace k V p ⊗[k] AltSubspace k V q :=
  (TensorProduct.map (subspaceProj (AltSubspace k V p)) (subspaceProj (AltSubspace k V q))).comp
    ((splitTensor k V p q).toLinearMap.comp
      ((tensorCast k V h.symm).toLinearMap.comp (AltSubspace k V n).subtype))

lemma altComul_embed (n p q : ℕ) (h : p + q = n) (t : AltSubspace k V n) :
    TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype
      (altComul k V n p q h t) =
    splitTensor k V p q (tensorCast k V h.symm t.val) := by
  subst h
  apply map_subtype_proj_eq (AltSubspace k V p) (AltSubspace k V q)
    (splitTensor k V p q t.val)
  · intro φ i hi
    rw [← rid_lTensor_rTensor_comm, ← splitTensor_swapAdj_left k V p q i hi,
      t.prop i (by omega), map_neg, map_neg, map_neg]
  · intro ψ j hj
    rw [← lid_rTensor_lTensor_comm, ← splitTensor_swapAdj_right k V p q j hj,
      t.prop (p + j) (by omega), map_neg, map_neg, map_neg]

/-- The exterior coalgebra `Λ•(V)` realized on `AltSubspace k V` with deconcatenation coproduct. -/
def AltCoalg : GradedCocommCoalgebra k where
  carrier := fun n => AltSubspace k V n
  counit := altCounit k V
  comul := altComul k V
  counit_left n := by
    ext t
    have hemb := altComul_embed k V n 0 n (zero_add n) t
    have h1 : ∀ z : AltSubspace k V 0 ⊗[k] AltSubspace k V n,
        (AltSubspace k V n).subtype
          ((TensorProduct.lid k (AltSubspace k V n))
            (((altCounit k V).toLinearMap.rTensor (AltSubspace k V n)) z)) =
        TensorProduct.lid k (TensorPow k V n)
          (TensorProduct.map (AltSubspace k V 0).subtype (AltSubspace k V n).subtype z) := by
      have hlin :
          (AltSubspace k V n).subtype.comp
            ((TensorProduct.lid k (AltSubspace k V n)).toLinearMap.comp
              ((altCounit k V).toLinearMap.rTensor (AltSubspace k V n))) =
          (TensorProduct.lid k (TensorPow k V n)).toLinearMap.comp
            (TensorProduct.map (AltSubspace k V 0).subtype (AltSubspace k V n).subtype) :=
        TensorProduct.ext' fun a b => rfl
      exact LinearMap.congr_fun hlin
    change (AltSubspace k V n).subtype
      ((TensorProduct.lid k (AltSubspace k V n))
        (((altCounit k V).toLinearMap.rTensor (AltSubspace k V n))
          (altComul k V n 0 n (zero_add n) t))) = t.val
    rw [h1, hemb, splitTensor_counit_left]
  counit_right n := by
    ext t
    have hemb := altComul_embed k V n n 0 (add_zero n) t
    have h1 : ∀ z : AltSubspace k V n ⊗[k] AltSubspace k V 0,
        (AltSubspace k V n).subtype
          ((TensorProduct.rid k (AltSubspace k V n))
            (((altCounit k V).toLinearMap.lTensor (AltSubspace k V n)) z)) =
        TensorProduct.rid k (TensorPow k V n)
          (TensorProduct.map (AltSubspace k V n).subtype (AltSubspace k V 0).subtype z) := by
      have hlin :
          (AltSubspace k V n).subtype.comp
            ((TensorProduct.rid k (AltSubspace k V n)).toLinearMap.comp
              ((altCounit k V).toLinearMap.lTensor (AltSubspace k V n))) =
          (TensorProduct.rid k (TensorPow k V n)).toLinearMap.comp
            (TensorProduct.map (AltSubspace k V n).subtype (AltSubspace k V 0).subtype) :=
        TensorProduct.ext' fun a b => rfl
      exact LinearMap.congr_fun hlin
    change (AltSubspace k V n).subtype
      ((TensorProduct.rid k (AltSubspace k V n))
        (((altCounit k V).toLinearMap.lTensor (AltSubspace k V n))
          (altComul k V n n 0 (add_zero n) t))) = t.val
    rw [h1, hemb, splitTensor_counit_right]
  coassoc n p q r h := by
    subst h
    ext t
    have hinj : Function.Injective
        (TensorProduct.map
          (TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype)
          (AltSubspace k V r).subtype) := by
      refine Function.LeftInverse.injective
        (g := TensorProduct.map
          (TensorProduct.map (subspaceProj (AltSubspace k V p))
            (subspaceProj (AltSubspace k V q)))
          (subspaceProj (AltSubspace k V r))) ?_
      intro z
      change (TensorProduct.map _ _).comp (TensorProduct.map _ _) z = z
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
        subspaceProj_comp_subtype, subspaceProj_comp_subtype, subspaceProj_comp_subtype,
        TensorProduct.map_id, TensorProduct.map_id, LinearMap.id_apply]
    apply hinj
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hlhs :
        TensorProduct.map
          (TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype)
          (AltSubspace k V r).subtype
          (((altComul k V (p + q) p q rfl).rTensor (AltSubspace k V r))
            (altComul k V (p + q + r) (p + q) r rfl t)) =
        (splitTensor k V p q).toLinearMap.rTensor (TensorPow k V r)
          (splitTensor k V (p + q) r t.val) := by
      have haux : ∀ z : AltSubspace k V (p + q) ⊗[k] AltSubspace k V r,
          TensorProduct.map
            (TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype)
            (AltSubspace k V r).subtype
            (((altComul k V (p + q) p q rfl).rTensor (AltSubspace k V r)) z) =
          (splitTensor k V p q).toLinearMap.rTensor (TensorPow k V r)
            (TensorProduct.map (AltSubspace k V (p + q)).subtype (AltSubspace k V r).subtype z) := by
        intro z
        refine TensorProduct.induction_on z ?_ ?_ ?_
        · simp
        · intro a b
          simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
          rw [altComul_embed k V (p + q) p q rfl a]
          simp [tensorCast_rfl]
        · intro x y hx hy; simp [map_add, hx, hy]
      rw [haux, altComul_embed k V (p + q + r) (p + q) r rfl t]
      rfl
    have hrhs :
        TensorProduct.map
          (TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype)
          (AltSubspace k V r).subtype
          ((TensorProduct.assoc k (AltSubspace k V p) (AltSubspace k V q) (AltSubspace k V r)).symm
            (((altComul k V (q + r) q r rfl).lTensor (AltSubspace k V p))
              (altComul k V (p + q + r) p (q + r) (by omega) t))) =
        (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).symm
          ((splitTensor k V q r).toLinearMap.lTensor (TensorPow k V p)
            (splitTensor k V p (q + r) (tensorCast k V (add_assoc p q r) t.val))) := by
      have hnat : ∀ w : AltSubspace k V p ⊗[k] (AltSubspace k V q ⊗[k] AltSubspace k V r),
          TensorProduct.map
            (TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype)
            (AltSubspace k V r).subtype
            ((TensorProduct.assoc k (AltSubspace k V p) (AltSubspace k V q)
              (AltSubspace k V r)).symm w) =
          (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).symm
            (TensorProduct.map (AltSubspace k V p).subtype
              (TensorProduct.map (AltSubspace k V q).subtype (AltSubspace k V r).subtype) w) := by
        intro w
        refine TensorProduct.induction_on w ?_ ?_ ?_
        · simp
        · intro a bc
          refine TensorProduct.induction_on bc ?_ ?_ ?_
          · simp
          · intro b c; simp
          · intro x y hx hy; simp [TensorProduct.tmul_add, map_add, hx, hy]
        · intro x y hx hy; simp [map_add, hx, hy]
      rw [hnat]
      congr 1
      have haux : ∀ z : AltSubspace k V p ⊗[k] AltSubspace k V (q + r),
          TensorProduct.map (AltSubspace k V p).subtype
            (TensorProduct.map (AltSubspace k V q).subtype (AltSubspace k V r).subtype)
            (((altComul k V (q + r) q r rfl).lTensor (AltSubspace k V p)) z) =
          (splitTensor k V q r).toLinearMap.lTensor (TensorPow k V p)
            (TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V (q + r)).subtype z) := by
        intro z
        refine TensorProduct.induction_on z ?_ ?_ ?_
        · simp
        · intro a b
          simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul]
          rw [altComul_embed k V (q + r) q r rfl b]
          simp [tensorCast_rfl]
        · intro x y hx hy; simp [map_add, hx, hy]
      rw [haux, altComul_embed k V (p + q + r) p (q + r) (by omega) t]
    rw [hlhs, hrhs, splitTensor_coassoc]
  cocomm n p q h := by
    subst h
    ext t
    apply map_subtype_injective (AltSubspace k V q) (AltSubspace k V p)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, map_smul]
    have hcomm : ∀ z : AltSubspace k V p ⊗[k] AltSubspace k V q,
        TensorProduct.map (AltSubspace k V q).subtype (AltSubspace k V p).subtype
          (TensorProduct.comm k (AltSubspace k V p) (AltSubspace k V q) z) =
        TensorProduct.comm k (TensorPow k V p) (TensorPow k V q)
          (TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype z) := by
      intro z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro a b; simp
      · intro x y hx hy; simp [map_add, hx, hy]
    rw [hcomm, altComul_embed k V (p + q) p q rfl t,
      altComul_embed k V (p + q) q p (add_comm q p) t, tensorCast_rfl, LinearEquiv.refl_apply]
    exact comm_split_general k V p q (-1) t.val (fun i hi => by
      rw [neg_one_smul]; exact t.prop i hi)

/-- Iterated comultiplication lifting `f : C.carrier 1 →ₗ[k] V` to `TensorPow k V n`. -/
def iterAlt (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V) :
    ∀ n : ℕ, C.carrier n →ₗ[k] TensorPow k V n
  | 0 => C.counit.toLinearMap
  | n + 1 => (TensorProduct.map (iterAlt C f n) f).comp (C.comul (n + 1) n 1 rfl)

lemma iterAlt_split (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V) (p : ℕ) :
    ∀ (q n : ℕ) (h : p + q = n) (x : C.carrier n),
      splitTensor k V p q (tensorCast k V h.symm (iterAlt k V C f n x)) =
        TensorProduct.map (iterAlt k V C f p) (iterAlt k V C f q) (C.comul n p q h x)
  | 0, n, h, x => by
    subst h
    apply (TensorProduct.rid k (TensorPow k V p)).injective
    have hcomp :
        (TensorProduct.rid k (TensorPow k V p)).toLinearMap.comp
          ((TensorProduct.map (iterAlt k V C f p) C.counit.toLinearMap).comp
            (C.comul p p 0 (add_zero p))) =
        (iterAlt k V C f p).comp
          ((TensorProduct.rid k (C.carrier p)).toLinearMap.comp
            ((C.counit.toLinearMap.lTensor (C.carrier p)).comp
              (C.comul p p 0 (add_zero p)))) := by
      ext z
      change (TensorProduct.rid k (TensorPow k V p))
        (TensorProduct.map (iterAlt k V C f p) C.counit.toLinearMap
          (C.comul p p 0 (add_zero p) z)) =
        iterAlt k V C f p
          ((TensorProduct.rid k (C.carrier p))
            (C.counit.toLinearMap.lTensor (C.carrier p) (C.comul p p 0 (add_zero p) z)))
      generalize C.comul p p 0 (add_zero p) z = w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro a b; simp [map_smul]
      · intro w₁ w₂ hw₁ hw₂; simp [map_add, hw₁, hw₂]
    have hval := LinearMap.congr_fun hcomp x
    rw [C.counit_right p, LinearMap.comp_id] at hval
    change (TensorProduct.rid k (TensorPow k V p))
      ((TensorProduct.rid k (TensorPow k V p)).symm (iterAlt k V C f p x)) =
      (TensorProduct.rid k (TensorPow k V p))
        (TensorProduct.map (iterAlt k V C f p) C.counit.toLinearMap
          (C.comul p p 0 (add_zero p) x))
    rw [LinearEquiv.apply_symm_apply]
    exact hval.symm
  | q + 1, n, h, x => by
    subst h
    simp only [tensorCast_rfl, LinearEquiv.refl_apply]
    change (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) V)
      ((TensorProduct.congr (splitTensor k V p q) (LinearEquiv.refl k V))
        (TensorProduct.map (iterAlt k V C f (p + q)) f
          (C.comul (p + q + 1) (p + q) 1 rfl x))) = _
    have h1 :
        (TensorProduct.congr (splitTensor k V p q) (LinearEquiv.refl k V))
          (TensorProduct.map (iterAlt k V C f (p + q)) f
            (C.comul (p + q + 1) (p + q) 1 rfl x)) =
        TensorProduct.map
          (TensorProduct.map (iterAlt k V C f p) (iterAlt k V C f q)) f
          (((C.comul (p + q) p q rfl).rTensor (C.carrier 1))
            (C.comul (p + q + 1) (p + q) 1 rfl x)) := by
      have hih : (splitTensor k V p q).toLinearMap.comp (iterAlt k V C f (p + q)) =
          (TensorProduct.map (iterAlt k V C f p) (iterAlt k V C f q)).comp
            (C.comul (p + q) p q rfl) := by
        ext z
        simpa [tensorCast_rfl] using iterAlt_split C f p q (p + q) rfl z
      generalize C.comul (p + q + 1) (p + q) 1 rfl x = w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro a b
        simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          LinearMap.rTensor_tmul]
        congr 1
        exact LinearMap.congr_fun hih a
      · intro w₁ w₂ hw₁ hw₂; simp [map_add, hw₁, hw₂]
    rw [h1]
    have hco := LinearMap.congr_fun (C.coassoc (p + q + 1) p q 1 rfl) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
    rw [hco]
    have hnat : ∀ w : C.carrier p ⊗[k] (C.carrier q ⊗[k] C.carrier 1),
        (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) V)
          (TensorProduct.map
            (TensorProduct.map (iterAlt k V C f p) (iterAlt k V C f q)) f
            ((TensorProduct.assoc k (C.carrier p) (C.carrier q) (C.carrier 1)).symm w)) =
        TensorProduct.map (iterAlt k V C f p)
          (TensorProduct.map (iterAlt k V C f q) f) w := by
      intro w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro a bc
        refine TensorProduct.induction_on bc ?_ ?_ ?_
        · simp
        · intro b c; simp
        · intro u v hu hv; simp [TensorProduct.tmul_add, map_add, hu, hv]
      · intro u v hu hv; simp [map_add, hu, hv]
    rw [hnat]
    have hfin :
        (TensorProduct.map (iterAlt k V C f p) (TensorProduct.map (iterAlt k V C f q) f)).comp
          ((C.comul (q + 1) q 1 rfl).lTensor (C.carrier p)) =
        TensorProduct.map (iterAlt k V C f p) (iterAlt k V C f (q + 1)) :=
      TensorProduct.ext' fun a b => rfl
    exact LinearMap.congr_fun hfin (C.comul (p + q + 1) p (q + 1) (by omega) x)

lemma iterAlt_mem_alt (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V) :
    ∀ (n : ℕ) (x : C.carrier n), iterAlt k V C f n x ∈ AltSubspace k V n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, _, h => absurd h (by omega)
  | m + 2, x, i, h => by
    by_cases hi : i = m
    · subst i
      have hfactor : iterAlt k V C f (m + 2) x =
          (TensorProduct.assoc k (TensorPow k V m) V V).symm
            (TensorProduct.map (iterAlt k V C f m) (TensorProduct.map f f)
              (((C.comul 2 1 1 rfl).lTensor (C.carrier m))
                (C.comul (m + 2) m 2 rfl x))) := by
        change TensorProduct.map (iterAlt k V C f (m + 1)) f
          (C.comul (m + 2) (m + 1) 1 rfl x) = _
        have hstep_lin :
            TensorProduct.map (iterAlt k V C f (m + 1)) f =
            (TensorProduct.map (TensorProduct.map (iterAlt k V C f m) f) f).comp
              ((C.comul (m + 1) m 1 rfl).rTensor (C.carrier 1)) :=
          TensorProduct.ext' fun a b => rfl
        have hstep := LinearMap.congr_fun hstep_lin
        rw [hstep]
        change TensorProduct.map (TensorProduct.map (iterAlt k V C f m) f) f
          (((C.comul (m + 1) m 1 rfl).rTensor (C.carrier 1))
            (C.comul (m + 2) (m + 1) 1 rfl x)) = _
        have hco := LinearMap.congr_fun (C.coassoc (m + 2) m 1 1 rfl) x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
        rw [hco]
        have hnat : ∀ w : C.carrier m ⊗[k] (C.carrier 1 ⊗[k] C.carrier 1),
            TensorProduct.map (TensorProduct.map (iterAlt k V C f m) f) f
              ((TensorProduct.assoc k (C.carrier m) (C.carrier 1) (C.carrier 1)).symm w) =
            (TensorProduct.assoc k (TensorPow k V m) V V).symm
              (TensorProduct.map (iterAlt k V C f m) (TensorProduct.map f f) w) := by
          intro w
          refine TensorProduct.induction_on w ?_ ?_ ?_
          · simp
          · intro a bc
            refine TensorProduct.induction_on bc ?_ ?_ ?_
            · simp
            · intro b c; simp
            · intro u v hu hv; simp [TensorProduct.tmul_add, map_add, hu, hv]
          · intro u v hu hv; simp [map_add, hu, hv]
        exact hnat _
      rw [swapAdj_eq_last k V m h, hfactor]
      change (TensorProduct.assoc k (TensorPow k V m) V V).symm
        (((TensorProduct.comm k V V).toLinearMap.lTensor (TensorPow k V m))
          ((TensorProduct.assoc k (TensorPow k V m) V V)
            ((TensorProduct.assoc k (TensorPow k V m) V V).symm _))) =
        - (TensorProduct.assoc k (TensorPow k V m) V V).symm _
      rw [LinearEquiv.apply_symm_apply, ← map_neg]
      congr 1
      have hcomm : ∀ w : C.carrier m ⊗[k] C.carrier 2,
          ((TensorProduct.comm k V V).toLinearMap.lTensor (TensorPow k V m))
            (TensorProduct.map (iterAlt k V C f m) (TensorProduct.map f f)
              (((C.comul 2 1 1 rfl).lTensor (C.carrier m)) w)) =
          TensorProduct.map (iterAlt k V C f m) (TensorProduct.map f f)
            ((((TensorProduct.comm k (C.carrier 1) (C.carrier 1)).toLinearMap.comp
                (C.comul 2 1 1 rfl)).lTensor (C.carrier m)) w) := by
        intro w
        refine TensorProduct.induction_on w ?_ ?_ ?_
        · simp
        · intro a b
          simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
          generalize C.comul 2 1 1 rfl b = u
          refine TensorProduct.induction_on u ?_ ?_ ?_
          · simp
          · intro c d; simp
          · intro u₁ u₂ hu₁ hu₂; simp only [TensorProduct.tmul_add, map_add, hu₁, hu₂]
        · intro u v hu hv; simp only [map_add, hu, hv]
      rw [hcomm, C.cocomm 2 1 1 rfl]
      simp only [mul_one, pow_one, neg_one_smul]
      generalize C.comul (m + 2) m 2 rfl x = w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro a b; simp [TensorProduct.tmul_neg]
      · intro u v hu hv; simp only [map_add, hu, hv, neg_add]
    · have ih := iterAlt_mem_alt C f (m + 1)
      rw [swapAdj_eq_rTensor k V m i h hi]
      change ((swapAdj k V (m + 1) i (by omega)).rTensor V)
        (TensorProduct.map (iterAlt k V C f (m + 1)) f
          (C.comul (m + 2) (m + 1) 1 rfl x)) =
        - TensorProduct.map (iterAlt k V C f (m + 1)) f
          (C.comul (m + 2) (m + 1) 1 rfl x)
      generalize C.comul (m + 2) (m + 1) 1 rfl x = w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro a b
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        rw [ih a i (by omega), TensorProduct.neg_tmul]
      · intro u v hu hv; simp only [map_add, hu, hv, neg_add]

/-- Graded coalgebra lift `C → AltCoalg k V` of a linear map `f : C.carrier 1 →ₗ[k] V`. -/
def altLift (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V) :
    GradedCoalgHom C (AltCoalg k V) where
  toFun n := (iterAlt k V C f n).codRestrict (AltSubspace k V n) (iterAlt_mem_alt k V C f n)
  map_counit := by
    ext x; rfl
  map_comul n p q h := by
    ext x
    apply map_subtype_injective (AltSubspace k V p) (AltSubspace k V q)
    simp only [LinearMap.comp_apply]
    change TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype
      (TensorProduct.map _ _ (C.comul n p q h x)) =
      TensorProduct.map (AltSubspace k V p).subtype (AltSubspace k V q).subtype
        (altComul k V n p q h ⟨iterAlt k V C f n x, iterAlt_mem_alt k V C f n x⟩)
    rw [altComul_embed k V n p q h, iterAlt_split k V C f p q n h x]
    generalize C.comul n p q h x = w
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro a b; rfl
    · intro u v hu hv; simp [map_add, hu, hv]

lemma altLift_degOne (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V) :
    (altDegOneEquiv k V).toLinearMap.comp ((altLift k V C f).toFun 1) = f := by
  ext x
  change TensorProduct.lid k V
    (TensorProduct.map C.counit.toLinearMap f (C.comul 1 0 1 rfl x)) = f x
  have hcomp :
      (TensorProduct.lid k V).toLinearMap.comp
        ((TensorProduct.map C.counit.toLinearMap f).comp (C.comul 1 0 1 (zero_add 1))) =
      f.comp
        ((TensorProduct.lid k (C.carrier 1)).toLinearMap.comp
          ((C.counit.toLinearMap.rTensor (C.carrier 1)).comp (C.comul 1 0 1 (zero_add 1)))) := by
    ext z
    change TensorProduct.lid k V (TensorProduct.map C.counit.toLinearMap f (C.comul 1 0 1 rfl z)) =
      f (TensorProduct.lid k (C.carrier 1)
        (C.counit.toLinearMap.rTensor (C.carrier 1) (C.comul 1 0 1 rfl z)))
    generalize C.comul 1 0 1 rfl z = w
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro a b; simp [map_smul]
    · intro u v hu hv; simp [map_add, hu, hv]
  have hval := LinearMap.congr_fun hcomp x
  rw [C.counit_left 1, LinearMap.comp_id] at hval
  exact hval

lemma altLift_unique (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V)
    (Φ : GradedCoalgHom C (AltCoalg k V))
    (hΦ : (altDegOneEquiv k V).toLinearMap.comp (Φ.toFun 1) = f) :
    Φ = altLift k V C f := by
  have hval : ∀ (n : ℕ) (x : C.carrier n), (Φ.toFun n x).val = iterAlt k V C f n x := by
    intro n
    induction n with
    | zero =>
      intro x
      exact LinearMap.congr_fun Φ.map_counit x
    | succ n ih =>
      intro x
      have hcom := LinearMap.congr_fun (Φ.map_comul (n + 1) n 1 rfl) x
      simp only [LinearMap.comp_apply] at hcom
      have hemb := congrArg
        (TensorProduct.map (AltSubspace k V n).subtype (AltSubspace k V 1).subtype) hcom
      have hemb_rhs := altComul_embed k V (n + 1) n 1 rfl (Φ.toFun (n + 1) x)
      rw [tensorCast_rfl, LinearEquiv.refl_apply] at hemb_rhs
      change TensorProduct.map (AltSubspace k V n).subtype (AltSubspace k V 1).subtype
        (TensorProduct.map (Φ.toFun n) (Φ.toFun 1) (C.comul (n + 1) n 1 rfl x)) =
        TensorProduct.map (AltSubspace k V n).subtype (AltSubspace k V 1).subtype
          (altComul k V (n + 1) n 1 rfl (Φ.toFun (n + 1) x)) at hemb
      rw [hemb_rhs] at hemb
      have hlid := congrArg ((TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V n)) hemb
      rw [lid_lTensor_splitTensor_one] at hlid
      rw [← hlid]
      change ((TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V n))
        (TensorProduct.map (AltSubspace k V n).subtype (AltSubspace k V 1).subtype
          (TensorProduct.map (Φ.toFun n) (Φ.toFun 1) (C.comul (n + 1) n 1 rfl x))) =
        TensorProduct.map (iterAlt k V C f n) f (C.comul (n + 1) n 1 rfl x)
      have hlin :
          ((TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V n)).comp
            ((TensorProduct.map (AltSubspace k V n).subtype (AltSubspace k V 1).subtype).comp
              (TensorProduct.map (Φ.toFun n) (Φ.toFun 1))) =
          TensorProduct.map (iterAlt k V C f n) f := by
        refine TensorProduct.ext' fun a b => ?_
        change ((Φ.toFun n a).val) ⊗ₜ[k] (TensorProduct.lid k V (Φ.toFun 1 b).val) =
          iterAlt k V C f n a ⊗ₜ[k] f b
        rw [ih a]
        congr 1
        exact LinearMap.congr_fun hΦ b
      exact LinearMap.congr_fun hlin (C.comul (n + 1) n 1 rfl x)
  cases Φ with
  | mk toFun map_counit map_comul =>
    congr 1
    funext n
    ext x
    exact Subtype.ext (hval n x)

lemma case1_proof :
    ∃ (E : GradedCocommCoalgebra k) (eE : ∀ n, E.carrier n ≃ₗ[k] AltSubspace k V n),
      ∀ (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V),
        ∃! Φ : GradedCoalgHom C E,
          (altDegOneEquiv k V).toLinearMap.comp
            ((eE 1).toLinearMap.comp (Φ.toFun 1)) = f := by
  refine ⟨AltCoalg k V, fun n => LinearEquiv.refl k (AltSubspace k V n), fun C f => ?_⟩
  refine ⟨altLift k V C f, ?_, fun Φ hΦ => altLift_unique k V C f Φ ?_⟩
  · ext x; exact LinearMap.congr_fun (altLift_degOne k V C f) x
  · ext x; exact LinearMap.congr_fun hΦ x

end Case1AltCoalg

/-! ### Part 4: Case (ii) — Divided power coalgebra `DivPowCoalg k V` and universal property -/

section Case2DivPowCoalg

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]

lemma divPowSub_eq_zero_of_odd {n : ℕ} (hn : n % 2 ≠ 0) (x : DivPowSub k V n) : x = 0 := by
  apply Subtype.ext
  have hx : x.val ∈ if n % 2 = 0 then SymSubspace k V (n / 2) else ⊥ := x.prop
  rw [if_neg hn] at hx
  exact hx

lemma divPowSub_mem_sym {n : ℕ} (hn : n % 2 = 0) (x : DivPowSub k V n) :
    x.val ∈ SymSubspace k V (n / 2) := by
  have hx : x.val ∈ if n % 2 = 0 then SymSubspace k V (n / 2) else ⊥ := x.prop
  rwa [if_pos hn] at hx

lemma divPowTensor_eq_zero_of_odd_left {p q : ℕ} (hp : p % 2 ≠ 0)
    (z : DivPowSub k V p ⊗[k] DivPowSub k V q) : z = 0 := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · rfl
  · intro a b; rw [divPowSub_eq_zero_of_odd k V hp a, TensorProduct.zero_tmul]
  · intro u v hu hv; rw [hu, hv, add_zero]

lemma divPowTensor_eq_zero_of_odd_right {p q : ℕ} (hq : q % 2 ≠ 0)
    (z : DivPowSub k V p ⊗[k] DivPowSub k V q) : z = 0 := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · rfl
  · intro a b; rw [divPowSub_eq_zero_of_odd k V hq b, TensorProduct.tmul_zero]
  · intro u v hu hv; rw [hu, hv, add_zero]

/-- Counit `DivPowSub k V 0 ≃ₗ[k] k`. -/
def divPowCounit : DivPowSub k V 0 ≃ₗ[k] k where
  toFun t := t.val
  invFun c := ⟨c, by
    dsimp only [DivPowSub]
    rw [if_pos (by decide)]
    intro _ h; exact absurd h (Nat.not_lt_zero _)⟩
  left_inv t := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Deconcatenation comultiplication on `DivPowSub k V` (nonzero only on even degrees). -/
def divPowComul (n p q : ℕ) (h : p + q = n) :
    DivPowSub k V n →ₗ[k] DivPowSub k V p ⊗[k] DivPowSub k V q :=
  if h2 : p % 2 = 0 ∧ q % 2 = 0 then
    (TensorProduct.map (subspaceProj (DivPowSub k V p)) (subspaceProj (DivPowSub k V q))).comp
      ((splitTensor k V (p / 2) (q / 2)).toLinearMap.comp
        ((tensorCast k V (by omega : n / 2 = p / 2 + q / 2)).toLinearMap.comp
          (DivPowSub k V n).subtype))
  else
    0

lemma divPowComul_embed (n p q : ℕ) (h : p + q = n) (hp : p % 2 = 0) (hq : q % 2 = 0)
    (t : DivPowSub k V n) :
    TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype
      (divPowComul k V n p q h t) =
    splitTensor k V (p / 2) (q / 2) (tensorCast k V (by omega : n / 2 = p / 2 + q / 2) t.val) := by
  have hn : n % 2 = 0 := by omega
  have hmem := divPowSub_mem_sym k V hn t
  have heq : n / 2 = p / 2 + q / 2 := by omega
  have hcast_mem : ∀ i (hi : i + 1 < p / 2 + q / 2),
      swapAdj k V (p / 2 + q / 2) i hi (tensorCast k V heq t.val) = tensorCast k V heq t.val := by
    intro i hi
    rw [swapAdj_tensorCast k V heq i hi t.val, hmem i (by omega)]
  unfold divPowComul
  rw [dif_pos ⟨hp, hq⟩]
  apply map_subtype_proj_eq (DivPowSub k V p) (DivPowSub k V q)
    (splitTensor k V (p / 2) (q / 2) (tensorCast k V heq t.val))
  · intro φ
    dsimp only [DivPowSub]
    rw [if_pos hp]
    intro i hi
    rw [← rid_lTensor_rTensor_comm, ← splitTensor_swapAdj_left k V (p / 2) (q / 2) i hi,
      hcast_mem i (by omega)]
  · intro ψ
    dsimp only [DivPowSub]
    rw [if_pos hq]
    intro j hj
    rw [← lid_rTensor_lTensor_comm, ← splitTensor_swapAdj_right k V (p / 2) (q / 2) j hj,
      hcast_mem (p / 2 + j) (by omega)]

/-- The divided power coalgebra `Γ•/2(V)` realized on `DivPowSub k V` in even degrees. -/
def DivPowCoalg : GradedCocommCoalgebra k where
  carrier := fun n => DivPowSub k V n
  counit := divPowCounit k V
  comul := divPowComul k V
  counit_left n := by
    ext t
    by_cases hn : n % 2 = 0
    · have hemb := divPowComul_embed k V n 0 n (zero_add n) (by decide) hn t
      have h1 : ∀ z : DivPowSub k V 0 ⊗[k] DivPowSub k V n,
          (DivPowSub k V n).subtype
            ((TensorProduct.lid k (DivPowSub k V n))
              (((divPowCounit k V).toLinearMap.rTensor (DivPowSub k V n)) z)) =
          TensorProduct.lid k (TensorPow k V (n / 2))
            (TensorProduct.map (DivPowSub k V 0).subtype (DivPowSub k V n).subtype z) := by
        have hlin :
            (DivPowSub k V n).subtype.comp
              ((TensorProduct.lid k (DivPowSub k V n)).toLinearMap.comp
                ((divPowCounit k V).toLinearMap.rTensor (DivPowSub k V n))) =
            (TensorProduct.lid k (TensorPow k V (n / 2))).toLinearMap.comp
              (TensorProduct.map (DivPowSub k V 0).subtype (DivPowSub k V n).subtype) :=
          TensorProduct.ext' fun a b => rfl
        exact LinearMap.congr_fun hlin
      change (DivPowSub k V n).subtype
        ((TensorProduct.lid k (DivPowSub k V n))
          (((divPowCounit k V).toLinearMap.rTensor (DivPowSub k V n))
            (divPowComul k V n 0 n (zero_add n) t))) = t.val
      rw [h1, hemb]
      exact splitTensor_counit_left k V (n / 2) t.val
    · have ht0 := divPowSub_eq_zero_of_odd k V hn t
      have hlhs0 := divPowSub_eq_zero_of_odd k V hn
        (((TensorProduct.lid k (DivPowSub k V n)).toLinearMap.comp
          (((divPowCounit k V).toLinearMap.rTensor (DivPowSub k V n)).comp
            (divPowComul k V n 0 n (zero_add n)))) t)
      exact congrArg Subtype.val (hlhs0.trans ht0.symm)
  counit_right n := by
    ext t
    by_cases hn : n % 2 = 0
    · have hemb := divPowComul_embed k V n n 0 (add_zero n) hn (by decide) t
      have h1 : ∀ z : DivPowSub k V n ⊗[k] DivPowSub k V 0,
          (DivPowSub k V n).subtype
            ((TensorProduct.rid k (DivPowSub k V n))
              (((divPowCounit k V).toLinearMap.lTensor (DivPowSub k V n)) z)) =
          TensorProduct.rid k (TensorPow k V (n / 2))
            (TensorProduct.map (DivPowSub k V n).subtype (DivPowSub k V 0).subtype z) := by
        have hlin :
            (DivPowSub k V n).subtype.comp
              ((TensorProduct.rid k (DivPowSub k V n)).toLinearMap.comp
                ((divPowCounit k V).toLinearMap.lTensor (DivPowSub k V n))) =
            (TensorProduct.rid k (TensorPow k V (n / 2))).toLinearMap.comp
              (TensorProduct.map (DivPowSub k V n).subtype (DivPowSub k V 0).subtype) :=
          TensorProduct.ext' fun a b => rfl
        exact LinearMap.congr_fun hlin
      change (DivPowSub k V n).subtype
        ((TensorProduct.rid k (DivPowSub k V n))
          (((divPowCounit k V).toLinearMap.lTensor (DivPowSub k V n))
            (divPowComul k V n n 0 (add_zero n) t))) = t.val
      rw [h1, hemb]
      exact splitTensor_counit_right k V (n / 2) t.val
    · have ht0 := divPowSub_eq_zero_of_odd k V hn t
      have hlhs0 := divPowSub_eq_zero_of_odd k V hn
        (((TensorProduct.rid k (DivPowSub k V n)).toLinearMap.comp
          (((divPowCounit k V).toLinearMap.lTensor (DivPowSub k V n)).comp
            (divPowComul k V n n 0 (add_zero n)))) t)
      exact congrArg Subtype.val (hlhs0.trans ht0.symm)
  coassoc n p q r h := by
    ext t
    by_cases hp : p % 2 = 0
    · by_cases hq : q % 2 = 0
      · by_cases hr : r % 2 = 0
        · have hpq : (p + q) % 2 = 0 := by omega
          have hqr : (q + r) % 2 = 0 := by omega
          have hinj : Function.Injective
              (TensorProduct.map
                (TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype)
                (DivPowSub k V r).subtype) := by
            refine Function.LeftInverse.injective
              (g := TensorProduct.map
                (TensorProduct.map (subspaceProj (DivPowSub k V p))
                  (subspaceProj (DivPowSub k V q)))
                (subspaceProj (DivPowSub k V r))) ?_
            intro z
            change (TensorProduct.map _ _).comp (TensorProduct.map _ _) z = z
            rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
              subspaceProj_comp_subtype, subspaceProj_comp_subtype, subspaceProj_comp_subtype,
              TensorProduct.map_id, TensorProduct.map_id, LinearMap.id_apply]
          apply hinj
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          have hdiv1 : (p + q) / 2 = p / 2 + q / 2 := by omega
          have hdiv2 : (q + r) / 2 = q / 2 + r / 2 := by omega
          have hdivn : n / 2 = p / 2 + q / 2 + r / 2 := by omega
          have hlhs :
              TensorProduct.map
                (TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype)
                (DivPowSub k V r).subtype
                (((divPowComul k V (p + q) p q rfl).rTensor (DivPowSub k V r))
                  (divPowComul k V n (p + q) r h t)) =
              (splitTensor k V (p / 2) (q / 2)).toLinearMap.rTensor (TensorPow k V (r / 2))
                (splitTensor k V (p / 2 + q / 2) (r / 2) (tensorCast k V hdivn t.val)) := by
            have hemb1 := divPowComul_embed k V n (p + q) r h hpq hr t
            have hlhs_aux : ∀ z : DivPowSub k V (p + q) ⊗[k] DivPowSub k V r,
                TensorProduct.map
                  (TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype)
                  (DivPowSub k V r).subtype
                  (((divPowComul k V (p + q) p q rfl).rTensor (DivPowSub k V r)) z) =
                ((splitTensor k V (p / 2) (q / 2)).toLinearMap.comp
                  (tensorCast k V hdiv1).toLinearMap).rTensor (TensorPow k V (r / 2))
                  (TensorProduct.map (DivPowSub k V (p + q)).subtype (DivPowSub k V r).subtype z) := by
              intro z
              refine TensorProduct.induction_on z ?_ ?_ ?_
              · simp
              · intro a b
                rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
                  LinearMap.rTensor_tmul]
                simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
                rw [divPowComul_embed k V (p + q) p q rfl hp hq a]
              · intro u v hu hv; simp [map_add, hu, hv]
            rw [hlhs_aux, hemb1]
            have hstep :
                ∀ (e1 : (p + q) / 2 = p / 2 + q / 2) (e2 : n / 2 = (p + q) / 2 + r / 2)
                  (y : TensorPow k V (n / 2)),
                  ((splitTensor k V (p / 2) (q / 2)).toLinearMap.comp
                    (tensorCast k V e1).toLinearMap).rTensor (TensorPow k V (r / 2))
                    (splitTensor k V ((p + q) / 2) (r / 2) (tensorCast k V e2 y)) =
                  (splitTensor k V (p / 2) (q / 2)).toLinearMap.rTensor (TensorPow k V (r / 2))
                    (splitTensor k V (p / 2 + q / 2) (r / 2)
                      (tensorCast k V (by omega : n / 2 = p / 2 + q / 2 + r / 2) y)) := by
              intro e1 e2 y
              generalize hd : (p + q) / 2 = d at e1 e2
              subst e1
              simp [tensorCast_rfl]
            exact hstep hdiv1 (by omega) t.val
          have hrhs :
              TensorProduct.map
                (TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype)
                (DivPowSub k V r).subtype
                ((TensorProduct.assoc k (DivPowSub k V p) (DivPowSub k V q) (DivPowSub k V r)).symm
                  (((divPowComul k V (q + r) q r rfl).lTensor (DivPowSub k V p))
                    (divPowComul k V n p (q + r) (by omega) t))) =
              (TensorProduct.assoc k (TensorPow k V (p / 2)) (TensorPow k V (q / 2))
                (TensorPow k V (r / 2))).symm
                ((splitTensor k V (q / 2) (r / 2)).toLinearMap.lTensor (TensorPow k V (p / 2))
                  (splitTensor k V (p / 2) (q / 2 + r / 2)
                    (tensorCast k V (add_assoc (p / 2) (q / 2) (r / 2))
                      (tensorCast k V hdivn t.val)))) := by
            have hnat : ∀ w : DivPowSub k V p ⊗[k] (DivPowSub k V q ⊗[k] DivPowSub k V r),
                TensorProduct.map
                  (TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype)
                  (DivPowSub k V r).subtype
                  ((TensorProduct.assoc k (DivPowSub k V p) (DivPowSub k V q)
                    (DivPowSub k V r)).symm w) =
                (TensorProduct.assoc k (TensorPow k V (p / 2)) (TensorPow k V (q / 2))
                  (TensorPow k V (r / 2))).symm
                  (TensorProduct.map (DivPowSub k V p).subtype
                    (TensorProduct.map (DivPowSub k V q).subtype (DivPowSub k V r).subtype) w) := by
              intro w
              refine TensorProduct.induction_on w ?_ ?_ ?_
              · simp
              · intro a bc
                refine TensorProduct.induction_on bc ?_ ?_ ?_
                · simp
                · intro b c; simp
                · intro u v hu hv; simp [TensorProduct.tmul_add, map_add, hu, hv]
              · intro u v hu hv; simp [map_add, hu, hv]
            rw [hnat]
            congr 1
            have hemb2 := divPowComul_embed k V n p (q + r) (by omega) hp hqr t
            have hrhs_aux : ∀ z : DivPowSub k V p ⊗[k] DivPowSub k V (q + r),
                TensorProduct.map (DivPowSub k V p).subtype
                  (TensorProduct.map (DivPowSub k V q).subtype (DivPowSub k V r).subtype)
                  (((divPowComul k V (q + r) q r rfl).lTensor (DivPowSub k V p)) z) =
                ((splitTensor k V (q / 2) (r / 2)).toLinearMap.comp
                  (tensorCast k V hdiv2).toLinearMap).lTensor (TensorPow k V (p / 2))
                  (TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V (q + r)).subtype z) := by
              intro z
              refine TensorProduct.induction_on z ?_ ?_ ?_
              · simp
              · intro a b
                rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
                  LinearMap.lTensor_tmul]
                simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
                rw [divPowComul_embed k V (q + r) q r rfl hq hr b]
              · intro u v hu hv; simp [map_add, hu, hv]
            rw [hrhs_aux, hemb2, tensorCast_trans]
            have hstep :
                ∀ (e1 : (q + r) / 2 = q / 2 + r / 2) (e2 : n / 2 = p / 2 + (q + r) / 2)
                  (y : TensorPow k V (n / 2)),
                  ((splitTensor k V (q / 2) (r / 2)).toLinearMap.comp
                    (tensorCast k V e1).toLinearMap).lTensor (TensorPow k V (p / 2))
                    (splitTensor k V (p / 2) ((q + r) / 2) (tensorCast k V e2 y)) =
                  (splitTensor k V (q / 2) (r / 2)).toLinearMap.lTensor (TensorPow k V (p / 2))
                    (splitTensor k V (p / 2) (q / 2 + r / 2)
                      (tensorCast k V (by omega : n / 2 = p / 2 + (q / 2 + r / 2)) y)) := by
              intro e1 e2 y
              generalize hd : (q + r) / 2 = d at e1 e2
              subst e1
              simp [tensorCast_rfl]
            exact hstep hdiv2 (by omega) t.val
          rw [hlhs, hrhs, splitTensor_coassoc]
        · have hz : ∀ z : (DivPowSub k V p ⊗[k] DivPowSub k V q) ⊗[k] DivPowSub k V r, z = 0 := by
            intro z
            refine TensorProduct.induction_on z ?_ ?_ ?_
            · rfl
            · intro a b; rw [divPowSub_eq_zero_of_odd k V hr b, TensorProduct.tmul_zero]
            · intro u v hu hv; rw [hu, hv, add_zero]
          exact (hz _).trans (hz _).symm
      · have hz : ∀ z : (DivPowSub k V p ⊗[k] DivPowSub k V q) ⊗[k] DivPowSub k V r, z = 0 := by
          intro z
          refine TensorProduct.induction_on z ?_ ?_ ?_
          · rfl
          · intro a b
            rw [divPowTensor_eq_zero_of_odd_right k V hq a, TensorProduct.zero_tmul]
          · intro u v hu hv; rw [hu, hv, add_zero]
        exact (hz _).trans (hz _).symm
    · have hz : ∀ z : (DivPowSub k V p ⊗[k] DivPowSub k V q) ⊗[k] DivPowSub k V r, z = 0 := by
        intro z
        refine TensorProduct.induction_on z ?_ ?_ ?_
        · rfl
        · intro a b
          rw [divPowTensor_eq_zero_of_odd_left k V hp a, TensorProduct.zero_tmul]
        · intro u v hu hv; rw [hu, hv, add_zero]
      exact (hz _).trans (hz _).symm
  cocomm n p q h := by
    ext t
    by_cases hp : p % 2 = 0
    · by_cases hq : q % 2 = 0
      · apply map_subtype_injective (DivPowSub k V q) (DivPowSub k V p)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, map_smul]
        have hcomm : ∀ z : DivPowSub k V p ⊗[k] DivPowSub k V q,
            TensorProduct.map (DivPowSub k V q).subtype (DivPowSub k V p).subtype
              (TensorProduct.comm k (DivPowSub k V p) (DivPowSub k V q) z) =
            TensorProduct.comm k (TensorPow k V (p / 2)) (TensorPow k V (q / 2))
              (TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype z) := by
          intro z
          refine TensorProduct.induction_on z ?_ ?_ ?_
          · simp
          · intro a b; simp
          · intro u v hu hv; simp [map_add, hu, hv]
        rw [hcomm, divPowComul_embed k V n p q h hp hq t,
          divPowComul_embed k V n q p (by omega) hq hp t]
        have heven : Even (p * q) := by
          refine ⟨(p / 2) * q, ?_⟩
          have hp2 : p = 2 * (p / 2) := by omega
          calc p * q = (2 * (p / 2)) * q := by rw [← hp2]
            _ = (p / 2) * q + (p / 2) * q := by ring
        rw [heven.neg_one_pow, one_smul]
        have hmem : ∀ i (hi : i + 1 < p / 2 + q / 2),
            swapAdj k V (p / 2 + q / 2) i hi
              (tensorCast k V (by omega : n / 2 = p / 2 + q / 2) t.val) =
            (1 : k) • tensorCast k V (by omega : n / 2 = p / 2 + q / 2) t.val := by
          intro i hi
          rw [one_smul, swapAdj_tensorCast]
          have hn : n % 2 = 0 := by omega
          rw [divPowSub_mem_sym k V hn t i (by omega)]
        have hcs := comm_split_general k V (p / 2) (q / 2) 1
          (tensorCast k V (by omega : n / 2 = p / 2 + q / 2) t.val) hmem
        rw [one_pow, one_smul, tensorCast_trans] at hcs
        exact hcs
      · exact (divPowTensor_eq_zero_of_odd_left k V hq _).trans
          (divPowTensor_eq_zero_of_odd_left k V hq _).symm
    · exact (divPowTensor_eq_zero_of_odd_right k V hp _).trans
        (divPowTensor_eq_zero_of_odd_right k V hp _).symm

/-- Coassociativity with arbitrary equalities on intermediate degrees. -/
lemma coassoc_gen (C : GradedCocommCoalgebra k) {n p q r pq qr : ℕ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h1 : pq + r = n) (h2 : p + qr = n)
    (x : C.carrier n) :
    ((C.comul pq p q hpq).rTensor (C.carrier r)) (C.comul n pq r h1 x) =
      (TensorProduct.assoc k (C.carrier p) (C.carrier q) (C.carrier r)).symm
        (((C.comul qr q r hqr).lTensor (C.carrier p)) (C.comul n p qr h2 x)) := by
  subst hpq; subst hqr
  exact LinearMap.congr_fun (C.coassoc n p q r h1) x

/-- Iterated comultiplication lifting `f : C.carrier 2 →ₗ[k] V` to `TensorPow k V m` on `C_{2m}`. -/
def iterSym (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V) :
    ∀ m : ℕ, C.carrier (2 * m) →ₗ[k] TensorPow k V m
  | 0 => C.counit.toLinearMap
  | m + 1 =>
    (TensorProduct.map (iterSym C f m) f).comp (C.comul (2 * (m + 1)) (2 * m) 2 (by omega))

lemma iterSym_split (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V) (a : ℕ) :
    ∀ (b : ℕ) (x : C.carrier (2 * (a + b))),
      splitTensor k V a b (iterSym k V C f (a + b) x) =
        TensorProduct.map (iterSym k V C f a) (iterSym k V C f b)
          (C.comul (2 * (a + b)) (2 * a) (2 * b) (by omega) x)
  | 0, x => by
    apply (TensorProduct.rid k (TensorPow k V a)).injective
    have hcomp :
        (TensorProduct.rid k (TensorPow k V a)).toLinearMap.comp
          ((TensorProduct.map (iterSym k V C f a) C.counit.toLinearMap).comp
            (C.comul (2 * a) (2 * a) 0 (add_zero (2 * a)))) =
        (iterSym k V C f a).comp
          ((TensorProduct.rid k (C.carrier (2 * a))).toLinearMap.comp
            ((C.counit.toLinearMap.lTensor (C.carrier (2 * a))).comp
              (C.comul (2 * a) (2 * a) 0 (add_zero (2 * a))))) := by
      ext z
      change (TensorProduct.rid k (TensorPow k V a))
        (TensorProduct.map (iterSym k V C f a) C.counit.toLinearMap
          (C.comul (2 * a) (2 * a) 0 (add_zero (2 * a)) z)) =
        iterSym k V C f a
          ((TensorProduct.rid k (C.carrier (2 * a)))
            (C.counit.toLinearMap.lTensor (C.carrier (2 * a))
              (C.comul (2 * a) (2 * a) 0 (add_zero (2 * a)) z)))
      generalize C.comul (2 * a) (2 * a) 0 (add_zero (2 * a)) z = w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro u v; simp [map_smul]
      · intro w₁ w₂ hw₁ hw₂; simp [map_add, hw₁, hw₂]
    have hval := LinearMap.congr_fun hcomp x
    rw [C.counit_right (2 * a), LinearMap.comp_id] at hval
    change (TensorProduct.rid k (TensorPow k V a))
      ((TensorProduct.rid k (TensorPow k V a)).symm (iterSym k V C f a x)) =
      (TensorProduct.rid k (TensorPow k V a))
        (TensorProduct.map (iterSym k V C f a) C.counit.toLinearMap
          (C.comul (2 * a) (2 * a) 0 (add_zero (2 * a)) x))
    rw [LinearEquiv.apply_symm_apply]
    exact hval.symm
  | b + 1, x => by
    change (TensorProduct.assoc k (TensorPow k V a) (TensorPow k V b) V)
      ((TensorProduct.congr (splitTensor k V a b) (LinearEquiv.refl k V))
        (TensorProduct.map (iterSym k V C f (a + b)) f
          (C.comul (2 * (a + (b + 1))) (2 * (a + b)) 2 (by omega) x))) = _
    have h1 :
        (TensorProduct.congr (splitTensor k V a b) (LinearEquiv.refl k V))
          (TensorProduct.map (iterSym k V C f (a + b)) f
            (C.comul (2 * (a + (b + 1))) (2 * (a + b)) 2 (by omega) x)) =
        TensorProduct.map
          (TensorProduct.map (iterSym k V C f a) (iterSym k V C f b)) f
          (((C.comul (2 * (a + b)) (2 * a) (2 * b) (by omega)).rTensor (C.carrier 2))
            (C.comul (2 * (a + (b + 1))) (2 * (a + b)) 2 (by omega) x)) := by
      have hih : (splitTensor k V a b).toLinearMap.comp (iterSym k V C f (a + b)) =
          (TensorProduct.map (iterSym k V C f a) (iterSym k V C f b)).comp
            (C.comul (2 * (a + b)) (2 * a) (2 * b) (by omega)) := by
        ext z
        exact iterSym_split C f a b z
      generalize C.comul (2 * (a + (b + 1))) (2 * (a + b)) 2 (by omega) x = w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro u v
        simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          LinearMap.rTensor_tmul]
        congr 1
        exact LinearMap.congr_fun hih u
      · intro w₁ w₂ hw₁ hw₂; simp [map_add, hw₁, hw₂]
    rw [h1, coassoc_gen k C (pq := 2 * (a + b)) (qr := 2 * (b + 1)) (by omega) (by omega) (by omega) (by omega) x]
    have hnat : ∀ w : C.carrier (2 * a) ⊗[k] (C.carrier (2 * b) ⊗[k] C.carrier 2),
        (TensorProduct.assoc k (TensorPow k V a) (TensorPow k V b) V)
          (TensorProduct.map
            (TensorProduct.map (iterSym k V C f a) (iterSym k V C f b)) f
            ((TensorProduct.assoc k (C.carrier (2 * a)) (C.carrier (2 * b)) (C.carrier 2)).symm w)) =
        TensorProduct.map (iterSym k V C f a)
          (TensorProduct.map (iterSym k V C f b) f) w := by
      intro w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro u vc
        refine TensorProduct.induction_on vc ?_ ?_ ?_
        · simp
        · intro v c; simp
        · intro x₁ x₂ hx₁ hx₂; simp [TensorProduct.tmul_add, map_add, hx₁, hx₂]
      · intro x₁ x₂ hx₁ hx₂; simp [map_add, hx₁, hx₂]
    rw [hnat]
    have hfin :
        (TensorProduct.map (iterSym k V C f a) (TensorProduct.map (iterSym k V C f b) f)).comp
          ((C.comul (2 * (b + 1)) (2 * b) 2 (by omega)).lTensor (C.carrier (2 * a))) =
        TensorProduct.map (iterSym k V C f a) (iterSym k V C f (b + 1)) :=
      TensorProduct.ext' fun u v => rfl
    exact LinearMap.congr_fun hfin (C.comul (2 * (a + (b + 1))) (2 * a) (2 * (b + 1)) (by omega) x)

lemma iterSym_mem_sym (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V) :
    ∀ (m : ℕ) (x : C.carrier (2 * m)), iterSym k V C f m x ∈ SymSubspace k V m
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, _, h => absurd h (by omega)
  | m + 2, x, i, h => by
    by_cases hi : i = m
    · subst i
      have hfactor : iterSym k V C f (m + 2) x =
          (TensorProduct.assoc k (TensorPow k V m) V V).symm
            (TensorProduct.map (iterSym k V C f m) (TensorProduct.map f f)
              (((C.comul 4 2 2 rfl).lTensor (C.carrier (2 * m)))
                (C.comul (2 * (m + 2)) (2 * m) 4 (by omega) x))) := by
        change TensorProduct.map (iterSym k V C f (m + 1)) f
          (C.comul (2 * (m + 2)) (2 * (m + 1)) 2 (by omega) x) = _
        have hstep_lin :
            TensorProduct.map (iterSym k V C f (m + 1)) f =
            (TensorProduct.map (TensorProduct.map (iterSym k V C f m) f) f).comp
              ((C.comul (2 * (m + 1)) (2 * m) 2 (by omega)).rTensor (C.carrier 2)) :=
          TensorProduct.ext' fun a b => rfl
        have hstep := LinearMap.congr_fun hstep_lin
        rw [hstep]
        change TensorProduct.map (TensorProduct.map (iterSym k V C f m) f) f
          (((C.comul (2 * (m + 1)) (2 * m) 2 (by omega)).rTensor (C.carrier 2))
            (C.comul (2 * (m + 2)) (2 * (m + 1)) 2 (by omega) x)) = _
        rw [coassoc_gen k C (pq := 2 * (m + 1)) (qr := 4) (by omega) rfl (by omega) (by omega) x]
        have hnat : ∀ w : C.carrier (2 * m) ⊗[k] (C.carrier 2 ⊗[k] C.carrier 2),
            TensorProduct.map (TensorProduct.map (iterSym k V C f m) f) f
              ((TensorProduct.assoc k (C.carrier (2 * m)) (C.carrier 2) (C.carrier 2)).symm w) =
            (TensorProduct.assoc k (TensorPow k V m) V V).symm
              (TensorProduct.map (iterSym k V C f m) (TensorProduct.map f f) w) := by
          intro w
          refine TensorProduct.induction_on w ?_ ?_ ?_
          · simp
          · intro a bc
            refine TensorProduct.induction_on bc ?_ ?_ ?_
            · simp
            · intro b c; simp
            · intro u v hu hv; simp [TensorProduct.tmul_add, map_add, hu, hv]
          · intro u v hu hv; simp [map_add, hu, hv]
        exact hnat _
      rw [swapAdj_eq_last k V m h, hfactor]
      change (TensorProduct.assoc k (TensorPow k V m) V V).symm
        (((TensorProduct.comm k V V).toLinearMap.lTensor (TensorPow k V m))
          ((TensorProduct.assoc k (TensorPow k V m) V V)
            ((TensorProduct.assoc k (TensorPow k V m) V V).symm _))) =
        (TensorProduct.assoc k (TensorPow k V m) V V).symm _
      rw [LinearEquiv.apply_symm_apply]
      congr 1
      have hcomm : ∀ w : C.carrier (2 * m) ⊗[k] C.carrier 4,
          ((TensorProduct.comm k V V).toLinearMap.lTensor (TensorPow k V m))
            (TensorProduct.map (iterSym k V C f m) (TensorProduct.map f f)
              (((C.comul 4 2 2 rfl).lTensor (C.carrier (2 * m))) w)) =
          TensorProduct.map (iterSym k V C f m) (TensorProduct.map f f)
            ((((TensorProduct.comm k (C.carrier 2) (C.carrier 2)).toLinearMap.comp
                (C.comul 4 2 2 rfl)).lTensor (C.carrier (2 * m))) w) := by
        intro w
        refine TensorProduct.induction_on w ?_ ?_ ?_
        · simp
        · intro a b
          simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
          generalize C.comul 4 2 2 rfl b = u
          refine TensorProduct.induction_on u ?_ ?_ ?_
          · simp
          · intro c d; simp
          · intro u₁ u₂ hu₁ hu₂; simp only [TensorProduct.tmul_add, map_add, hu₁, hu₂]
        · intro u v hu hv; simp only [map_add, hu, hv]
      rw [hcomm, C.cocomm 4 2 2 rfl]
      have hpow : (-1 : k) ^ (2 * 2) = 1 := by norm_num
      rw [hpow, one_smul]
    · have ih := iterSym_mem_sym C f (m + 1)
      rw [swapAdj_eq_rTensor k V m i h hi]
      change ((swapAdj k V (m + 1) i (by omega)).rTensor V)
        (TensorProduct.map (iterSym k V C f (m + 1)) f
          (C.comul (2 * (m + 2)) (2 * (m + 1)) 2 (by omega) x)) =
        TensorProduct.map (iterSym k V C f (m + 1)) f
          (C.comul (2 * (m + 2)) (2 * (m + 1)) 2 (by omega) x)
      generalize C.comul (2 * (m + 2)) (2 * (m + 1)) 2 (by omega) x = w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · simp
      · intro a b
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        rw [ih a i (by omega)]
      · intro u v hu hv; simp [map_add, hu, hv]

/-- Linear cast `C.carrier m ≃ₗ[k] C.carrier n` along `m = n`. -/
def carrierCast (C : GradedCocommCoalgebra k) {m n : ℕ} (h : m = n) :
    C.carrier m ≃ₗ[k] C.carrier n :=
  h ▸ LinearEquiv.refl k (C.carrier m)

lemma iterSym_cast (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (h2 : 2 * m₁ = 2 * m₂) (x : C.carrier (2 * m₁)) :
    iterSym k V C f m₂ (carrierCast k C h2 x) = tensorCast k V h (iterSym k V C f m₁ x) := by
  subst h; rfl

/-- Degree-`n` component of the graded coalgebra lift `C → DivPowCoalg k V`. -/
def divPowLiftFun (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V) (n : ℕ) :
    C.carrier n →ₗ[k] DivPowSub k V n :=
  if hn : n % 2 = 0 then
    ((iterSym k V C f (n / 2)).comp (carrierCast k C (by omega : n = 2 * (n / 2))).toLinearMap).codRestrict
      (DivPowSub k V n)
      (fun x => by
        dsimp only [DivPowSub]
        rw [if_pos hn]
        exact iterSym_mem_sym k V C f (n / 2) _)
  else
    0

lemma divPowLiftFun_even (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V) (m : ℕ)
    (x : C.carrier (2 * m)) :
    (divPowLiftFun k V C f (2 * m) x).val =
      tensorCast k V (by omega : m = (2 * m) / 2) (iterSym k V C f m x) := by
  have hm : (2 * m) % 2 = 0 := by omega
  unfold divPowLiftFun
  rw [dif_pos hm]
  simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact iterSym_cast k V C f (by omega : m = (2 * m) / 2) (by omega) x

/-- Graded coalgebra lift `C → DivPowCoalg k V` of a linear map `f : C.carrier 2 →ₗ[k] V`. -/
def divPowLift (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V) :
    GradedCoalgHom C (DivPowCoalg k V) where
  toFun := divPowLiftFun k V C f
  map_counit := by
    ext x
    exact divPowLiftFun_even k V C f 0 x
  map_comul n p q h := by
    ext x
    by_cases hp : p % 2 = 0
    · by_cases hq : q % 2 = 0
      · apply map_subtype_injective (DivPowSub k V p) (DivPowSub k V q)
        simp only [LinearMap.comp_apply]
        change TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype
          (TensorProduct.map (divPowLiftFun k V C f p) (divPowLiftFun k V C f q)
            (C.comul n p q h x)) =
          TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype
            (divPowComul k V n p q h (divPowLiftFun k V C f n x))
        rw [divPowComul_embed k V n p q h hp hq]
        have hmain : ∀ (a b : ℕ) (hp2 : p = 2 * a) (hq2 : q = 2 * b) (hn2 : n = 2 * (a + b)),
            TensorProduct.map (DivPowSub k V p).subtype (DivPowSub k V q).subtype
              (TensorProduct.map (divPowLiftFun k V C f p) (divPowLiftFun k V C f q)
                (C.comul n p q h x)) =
            splitTensor k V (p / 2) (q / 2)
              (tensorCast k V (by omega : n / 2 = p / 2 + q / 2) (divPowLiftFun k V C f n x).val) := by
          intro a b hp2 hq2 hn2
          subst hp2; subst hq2; subst hn2
          rw [divPowLiftFun_even k V C f (a + b) x, tensorCast_trans]
          have hlhs :
              TensorProduct.map (DivPowSub k V (2 * a)).subtype (DivPowSub k V (2 * b)).subtype
                (TensorProduct.map (divPowLiftFun k V C f (2 * a)) (divPowLiftFun k V C f (2 * b))
                  (C.comul (2 * (a + b)) (2 * a) (2 * b) h x)) =
              TensorProduct.map
                ((tensorCast k V (by omega : a = (2 * a) / 2)).toLinearMap.comp (iterSym k V C f a))
                ((tensorCast k V (by omega : b = (2 * b) / 2)).toLinearMap.comp (iterSym k V C f b))
                (C.comul (2 * (a + b)) (2 * a) (2 * b) h x) := by
            generalize C.comul (2 * (a + b)) (2 * a) (2 * b) h x = w
            refine TensorProduct.induction_on w ?_ ?_ ?_
            · simp
            · intro u v
              rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
              simp only [Submodule.coe_subtype, LinearMap.comp_apply, LinearEquiv.coe_coe]
              rw [divPowLiftFun_even k V C f a u, divPowLiftFun_even k V C f b v]
            · intro w₁ w₂ hw₁ hw₂; simp [map_add, hw₁, hw₂]
          rw [hlhs]
          have htr : ∀ (ea : a = (2 * a) / 2) (eb : b = (2 * b) / 2)
              (e1 : a + b = (2 * a) / 2 + (2 * b) / 2),
              TensorProduct.map
                ((tensorCast k V ea).toLinearMap.comp (iterSym k V C f a))
                ((tensorCast k V eb).toLinearMap.comp (iterSym k V C f b))
                (C.comul (2 * (a + b)) (2 * a) (2 * b) h x) =
              splitTensor k V ((2 * a) / 2) ((2 * b) / 2)
                (tensorCast k V e1 (iterSym k V C f (a + b) x)) := by
            intro ea eb e1
            generalize hd1 : (2 * a) / 2 = d1 at ea e1
            generalize hd2 : (2 * b) / 2 = d2 at eb e1
            subst ea; subst eb
            simp only [tensorCast_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
              LinearEquiv.refl_apply]
            exact (iterSym_split k V C f a b x).symm
          exact htr (by omega) (by omega) (by omega)
        exact hmain (p / 2) (q / 2) (by omega) (by omega) (by omega)
      · exact (divPowTensor_eq_zero_of_odd_right k V hq _).trans
          (divPowTensor_eq_zero_of_odd_right k V hq _).symm
    · exact (divPowTensor_eq_zero_of_odd_left k V hp _).trans
        (divPowTensor_eq_zero_of_odd_left k V hp _).symm

lemma divPowLift_degTwo (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V) :
    (divPowDegTwoEquiv k V).toLinearMap.comp ((divPowLift k V C f).toFun 2) = f := by
  ext x
  change TensorProduct.lid k V (divPowLiftFun k V C f 2 x).val = f x
  have h2 := divPowLiftFun_even k V C f 1 x
  change (divPowLiftFun k V C f 2 x).val = iterSym k V C f 1 x at h2
  rw [h2]
  change TensorProduct.lid k V
    (TensorProduct.map C.counit.toLinearMap f (C.comul 2 0 2 (zero_add 2) x)) = f x
  have hcomp :
      (TensorProduct.lid k V).toLinearMap.comp
        ((TensorProduct.map C.counit.toLinearMap f).comp (C.comul 2 0 2 (zero_add 2))) =
      f.comp
        ((TensorProduct.lid k (C.carrier 2)).toLinearMap.comp
          ((C.counit.toLinearMap.rTensor (C.carrier 2)).comp (C.comul 2 0 2 (zero_add 2)))) := by
    ext z
    change TensorProduct.lid k V
      (TensorProduct.map C.counit.toLinearMap f (C.comul 2 0 2 (zero_add 2) z)) =
      f (TensorProduct.lid k (C.carrier 2)
        (C.counit.toLinearMap.rTensor (C.carrier 2) (C.comul 2 0 2 (zero_add 2) z)))
    generalize C.comul 2 0 2 (zero_add 2) z = w
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro a b; simp [map_smul]
    · intro u v hu hv; simp [map_add, hu, hv]
  have hval := LinearMap.congr_fun hcomp x
  rw [C.counit_left 2, LinearMap.comp_id] at hval
  exact hval

lemma divPowLift_unique (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V)
    (Φ : GradedCoalgHom C (DivPowCoalg k V))
    (hΦ : (divPowDegTwoEquiv k V).toLinearMap.comp (Φ.toFun 2) = f) :
    Φ = divPowLift k V C f := by
  have heven : ∀ (m : ℕ) (x : C.carrier (2 * m)),
      (Φ.toFun (2 * m) x).val =
        tensorCast k V (by omega : m = (2 * m) / 2) (iterSym k V C f m x) := by
    intro m
    induction m with
    | zero =>
      intro x
      exact LinearMap.congr_fun Φ.map_counit x
    | succ m ih =>
      intro x
      have hcom := LinearMap.congr_fun (Φ.map_comul (2 * (m + 1)) (2 * m) 2 (by omega)) x
      simp only [LinearMap.comp_apply] at hcom
      have hemb := congrArg
        (TensorProduct.map (DivPowSub k V (2 * m)).subtype (DivPowSub k V 2).subtype) hcom
      have hemb_rhs :=
        divPowComul_embed k V (2 * (m + 1)) (2 * m) 2 (by omega) (by omega) (by decide)
          (Φ.toFun (2 * (m + 1)) x)
      change TensorProduct.map (DivPowSub k V (2 * m)).subtype (DivPowSub k V 2).subtype
        (TensorProduct.map (Φ.toFun (2 * m)) (Φ.toFun 2)
          (C.comul (2 * (m + 1)) (2 * m) 2 (by omega) x)) =
        TensorProduct.map (DivPowSub k V (2 * m)).subtype (DivPowSub k V 2).subtype
          (divPowComul k V (2 * (m + 1)) (2 * m) 2 (by omega) (Φ.toFun (2 * (m + 1)) x)) at hemb
      rw [hemb_rhs] at hemb
      have hlid := congrArg
        ((TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V ((2 * m) / 2))) hemb
      have hlid_rhs := lid_lTensor_splitTensor_one k V ((2 * m) / 2)
        (tensorCast k V (by omega : (2 * (m + 1)) / 2 = (2 * m) / 2 + 1)
          (Φ.toFun (2 * (m + 1)) x).val)
      change _ = (TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V ((2 * m) / 2))
        (splitTensor k V ((2 * m) / 2) 1
          (tensorCast k V (by omega : (2 * (m + 1)) / 2 = (2 * m) / 2 + 1)
            (Φ.toFun (2 * (m + 1)) x).val)) at hlid
      rw [hlid_rhs] at hlid
      have hlid_lhs :
          (TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V ((2 * m) / 2))
            (TensorProduct.map (DivPowSub k V (2 * m)).subtype (DivPowSub k V 2).subtype
              (TensorProduct.map (Φ.toFun (2 * m)) (Φ.toFun 2)
                (C.comul (2 * (m + 1)) (2 * m) 2 (by omega) x))) =
          TensorProduct.map
            ((tensorCast k V (by omega : m = (2 * m) / 2)).toLinearMap.comp (iterSym k V C f m))
            f (C.comul (2 * (m + 1)) (2 * m) 2 (by omega) x) := by
        have hlin :
            ((TensorProduct.lid k V).toLinearMap.lTensor (TensorPow k V ((2 * m) / 2))).comp
              ((TensorProduct.map (DivPowSub k V (2 * m)).subtype (DivPowSub k V 2).subtype).comp
                (TensorProduct.map (Φ.toFun (2 * m)) (Φ.toFun 2))) =
            TensorProduct.map
              ((tensorCast k V (by omega : m = (2 * m) / 2)).toLinearMap.comp (iterSym k V C f m))
              f := by
          refine TensorProduct.ext' fun a b => ?_
          change ((Φ.toFun (2 * m) a).val) ⊗ₜ[k] (TensorProduct.lid k V (Φ.toFun 2 b).val) =
            (tensorCast k V (by omega : m = (2 * m) / 2) (iterSym k V C f m a)) ⊗ₜ[k] f b
          rw [ih a]
          congr 1
          exact LinearMap.congr_fun hΦ b
        exact LinearMap.congr_fun hlin (C.comul (2 * (m + 1)) (2 * m) 2 (by omega) x)
      rw [hlid_lhs] at hlid
      have hfin :
          ∀ (e1 : m = (2 * m) / 2) (e2 : (2 * (m + 1)) / 2 = (2 * m) / 2 + 1)
            (e3 : m + 1 = (2 * (m + 1)) / 2)
            (y : TensorPow k V ((2 * (m + 1)) / 2)),
            TensorProduct.map
              ((tensorCast k V e1).toLinearMap.comp (iterSym k V C f m)) f
              (C.comul (2 * (m + 1)) (2 * m) 2 (by omega) x) =
            tensorCast k V e2 y →
            y = tensorCast k V e3 (iterSym k V C f (m + 1) x) := by
        intro e1 e2 e3 y hy
        generalize hd1 : (2 * m) / 2 = d1 at e1 e2
        generalize hd2 : (2 * (m + 1)) / 2 = d2 at e2 e3 y hy
        subst e1; subst e3
        simp only [tensorCast_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
          LinearEquiv.refl_apply] at hy ⊢
        exact hy.symm
      exact hfin (by omega) (by omega) (by omega) (Φ.toFun (2 * (m + 1)) x).val hlid
  cases Φ with
  | mk toFun map_counit map_comul =>
    congr 1
    funext n
    ext x
    by_cases hn : n % 2 = 0
    · apply Subtype.ext
      have hmain : ∀ (m : ℕ) (hn2 : n = 2 * m),
          (toFun n x).val = (divPowLiftFun k V C f n x).val := by
        intro m hn2
        subst hn2
        rw [heven m x, divPowLiftFun_even k V C f m x]
      exact hmain (n / 2) (by omega)
    · have h1 := divPowSub_eq_zero_of_odd k V hn (toFun n x)
      have h2 := divPowSub_eq_zero_of_odd k V hn (divPowLiftFun k V C f n x)
      exact h1.trans h2.symm

lemma case2_proof :
    ∃ (G : GradedCocommCoalgebra k) (eG : ∀ n, G.carrier n ≃ₗ[k] DivPowSub k V n),
      ∀ (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V),
        ∃! Φ : GradedCoalgHom C G,
          (divPowDegTwoEquiv k V).toLinearMap.comp
            ((eG 2).toLinearMap.comp (Φ.toFun 2)) = f := by
  refine ⟨DivPowCoalg k V, fun n => LinearEquiv.refl k (DivPowSub k V n), fun C f => ?_⟩
  refine ⟨divPowLift k V C f, ?_, fun Φ hΦ => divPowLift_unique k V C f Φ ?_⟩
  · ext x; exact LinearMap.congr_fun (divPowLift_degTwo k V C f) x
  · ext x; exact LinearMap.congr_fun hΦ x

end Case2DivPowCoalg

end

end OMA.P_mo_178138

theorem OMA.solution : type_of% @OMA.S_mo_178138.main :=
  fun k V _ _ _ _ =>
    ⟨OMA.P_mo_178138.case1_proof k V, OMA.P_mo_178138.case2_proof k V⟩
