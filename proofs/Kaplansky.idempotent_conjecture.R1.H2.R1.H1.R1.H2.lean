import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Step Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.
-- Sparse-chain vanishing (the hypothesis, in Mathlib terms) implies the scalar Bass trace identity
-- e.coeff 1 = augmentation e for idempotents of the complex group ring of a torsion-free group.
-- Port of OpenAI openai/math (commit 3344da5, Apache-2.0), lean/OAI/RingTheory/BassTrace
-- (TorsionFree.lean scalar_trace_eq_augmentation and its dependencies except the proof of
-- SparseBounds.lean sparse_vanishing, which is rederived here from the hypothesis by a bridge from
-- the chain/relation submodules to finsupp data). Modifications: files bundled into one, unused
-- declarations removed, universes fixed to Type, ported to Lean v4.33.1 / Mathlib 0df444a.
-- Parent reductions: Kaplansky.idempotent_conjecture.R1 by @marcusbuffett,
-- R1.H2.R1 by @arindale, R2 by @cj-55m (authors per git log on main).
-- Ported by @FarzanAhmedHossain. Written with Claude Code (AI-assisted).

section
namespace OAI
namespace BassTrace
open scoped Classical
noncomputable def classCoefficient {G : Type*} [Group G]
    (g : G) (a : MonoidAlgebra ℂ G) : ℂ := by
  classical
  exact a.coeff.sum fun h z => if IsConj h g then z else 0
noncomputable def idempotentTraceCoefficient {G : Type*} [Group G]
    {q : ℕ} (e : Matrix (Fin q) (Fin q) (MonoidAlgebra ℂ G)) (g : G) : ℂ :=
  classCoefficient g (Matrix.trace e)
variable {G : Type*} [Group G]
@[simp] theorem classCoefficient_zero (g : G) :
    classCoefficient g 0 = 0 := by
  simp [classCoefficient]
@[simp] theorem classCoefficient_single (g h : G) (z : ℂ) :
    classCoefficient g (MonoidAlgebra.single h z) = if IsConj h g then z else 0 := by
  classical
  simp [classCoefficient, Finsupp.sum_single_index]
@[simp] theorem classCoefficient_add (g : G) (a b : MonoidAlgebra ℂ G) :
    classCoefficient g (a + b) = classCoefficient g a + classCoefficient g b := by
  classical
  apply Finsupp.sum_add_index
  · intro h _
    simp
  · intro h _ z w
    split_ifs <;> simp
@[simp] theorem classCoefficient_smul (g : G) (z : ℂ) (a : MonoidAlgebra ℂ G) :
    classCoefficient g (z • a) = z * classCoefficient g a := by
  classical
  unfold classCoefficient
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun _ => by simp)]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  split_ifs <;> simp
@[simp] theorem classCoefficient_sum {ι : Type*} (g : G) (s : Finset ι)
    (f : ι → MonoidAlgebra ℂ G) :
    classCoefficient g (∑ i ∈ s, f i) = ∑ i ∈ s, classCoefficient g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]
end BassTrace
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace Chains
open scoped BigOperators
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
abbrev contraction (α : M →ₗ[R] R) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) α
lemma contraction_square (α : M →ₗ[R] R) (x : ExteriorAlgebra R M) :
    contraction α (contraction α x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft α x
@[simp] lemma contraction_one (α : M →ₗ[R] R) :
    contraction α (1 : ExteriorAlgebra R M) = 0 :=
  CliffordAlgebra.contractLeft_one _ α
@[simp] lemma contraction_ι (α : M →ₗ[R] R) (v : M) :
    contraction α (ExteriorAlgebra.ι R v) = algebraMap R _ (α v) :=
  CliffordAlgebra.contractLeft_ι _ α v
lemma contraction_ι_mul (α : M →ₗ[R] R) (v : M) (x : ExteriorAlgebra R M) :
    contraction α (ExteriorAlgebra.ι R v * x) =
      α v • x - ExteriorAlgebra.ι R v * contraction α x :=
  CliffordAlgebra.contractLeft_ι_mul α v x
lemma contraction_map (α : M →ₗ[R] R) (β : N →ₗ[R] R) (f : M →ₗ[R] N)
    (hf : ∀ v, β (f v) = α v) (x : ExteriorAlgebra R M) :
    contraction β (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (contraction α x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contraction, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change contraction β (ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * x)) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, contraction_ι_mul, contraction_ι_mul,
      hf, hx, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
lemma contraction_ιMulti_succ (α : M →ₗ[R] R) {n : ℕ} (v : Fin (n+1) → M) :
    contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
      α (v 0) • ExteriorAlgebra.ιMulti R n (fun i => v i.succ) -
        ExteriorAlgebra.ι R (v 0) *
          contraction α (ExteriorAlgebra.ιMulti R n (fun i => v i.succ)) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, contraction_ι_mul]
  rfl
lemma contraction_ιMulti (α : M →ₗ[R] R) (n : ℕ) (v : Fin (n+1) → M) :
    contraction α (ExteriorAlgebra.ιMulti R (n+1) v) =
      ∑ i : Fin (n+1), ((-1 : R)^i.val * α (v i)) •
        ExteriorAlgebra.ιMulti R n (fun j => v (i.succAbove j)) := by
  induction n with
  | zero =>
    rw [contraction_ιMulti_succ]
    simp
  | succ n ih =>
    rw [contraction_ιMulti_succ, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    simp only [Fin.val_succ, pow_succ, Matrix.vecTail, Function.comp_def, Fin.succ_succAbove_succ,
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i), mul_smul_comm,
      mul_neg, mul_one, neg_mul, neg_smul]
lemma contraction_mem_exteriorPower (α : M →ₗ[R] R) (n : ℕ)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n+1) M) :
    contraction α x ∈ ⋀[R]^n M := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R (n+1)] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    induction n with
    | zero =>
      rw [contraction_ιMulti_succ]
      simp only [ExteriorAlgebra.ιMulti_zero_apply, contraction_one, mul_zero, sub_zero]
      exact Submodule.smul_mem _ _ (by simp [ExteriorAlgebra.exteriorPower])
    | succ n ih =>
      rw [contraction_ιMulti_succ]
      apply Submodule.sub_mem
      · exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range R (n+1) ⟨_, rfl⟩)
      · have ht := ih (fun i => v i.succ)
        rw [ExteriorAlgebra.exteriorPower, pow_succ' ]
        exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v 0, rfl⟩) ht
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
variable (Y : Type*)
abbrev Vectors := Y →₀ ℂ
abbrev Algebra := ExteriorAlgebra ℂ (Vectors Y)
noncomputable def augmentation : Vectors Y →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun _ : Y => (1 : ℂ))
noncomputable def boundary : Algebra Y →ₗ[ℂ] Algebra Y :=
  contraction (augmentation Y)
@[simp] lemma augmentation_single (y : Y) (c : ℂ) :
    augmentation Y (Finsupp.single y c) = c := by
  simp [augmentation]
lemma boundary_square (x : Algebra Y) : boundary Y (boundary Y x) = 0 :=
  contraction_square _ x
end Chains
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
abbrev Degree (Y : Type*) (n : ℕ) := ⋀[ℂ]^n (Y →₀ ℂ)
def wedge (n : ℕ) (v : Fin n → Y) : Degree Y n :=
  exteriorPower.ιMulti ℂ n (fun i => Finsupp.single (v i) 1)
lemma wedge_perm (n : ℕ) (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    wedge n (v ∘ σ) = Equiv.Perm.sign σ • wedge n v :=
  by simpa only [wedge, Function.comp_def] using
    (exteriorPower.ιMulti ℂ n).map_perm (fun i => Finsupp.single (v i) 1) σ
lemma wedge_eq_zero_of_not_injective (n : ℕ) {v : Fin n → Y}
    (hv : ¬ Function.Injective v) : wedge n v = 0 := by
  apply (exteriorPower.ιMulti ℂ n).map_eq_zero_of_not_injective
  intro h
  exact hv fun i j hij => h (by simpa only using congrArg (fun y => Finsupp.single y (1 : ℂ)) hij)
structure AltFunction (Y : Type*) (n : ℕ) (A : Type*) [AddCommGroup A] where
  toFun : (Fin n → Y) → A
  perm : ∀ v (σ : Equiv.Perm (Fin n)), toFun (v ∘ σ) = Equiv.Perm.sign σ • toFun v
  zero : ∀ v, ¬ Function.Injective v → toFun v = 0
instance {n : ℕ} : CoeFun (AltFunction Y n A) (fun _ => (Fin n → Y) → A) :=
  ⟨AltFunction.toFun⟩
variable [LinearOrder Y]
abbrev basis (n : ℕ) : Module.Basis (Set.powersetCard Y n) ℂ (Degree Y n) :=
  (Finsupp.basisSingleOne : Module.Basis Y ℂ (Y →₀ ℂ)).exteriorPower n
lemma basis_eq_wedge (n : ℕ) (s : Set.powersetCard Y n) :
    basis n s = wedge n (Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [exteriorPower.basis_apply]
  rfl
lemma exists_sorted_perm {n : ℕ} (v : Fin n → Y) (hv : Function.Injective v) :
    ∃ (s : Set.powersetCard Y n) (σ : Equiv.Perm (Fin n)),
      v = (Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ := by
  classical
  let s : Set.powersetCard Y n :=
    ⟨Finset.univ.image v, by simpa using Finset.card_image_of_injective Finset.univ hv⟩
  let w : Fin n ↪o Y := Set.powersetCard.ofFinEmbEquiv.symm s
  have hs (i : Fin n) : v i ∈ s := by simp [s]
  have hw (i : Fin n) : ∃ j, w j = v i :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (v i)).mpr (hs i)
  let f : Fin n → Fin n := fun i => (hw i).choose
  have hf (i : Fin n) : w (f i) = v i := (hw i).choose_spec
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hv
    rw [← hf i, ← hf j, hij]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨s, σ, ?_⟩
  funext i
  exact (hf i).symm
def AltFunction.lift {n : ℕ} (f : AltFunction Y n A) : Degree Y n →ₗ[ℂ] A :=
  (basis n).constr ℂ fun s => f (Set.powersetCard.ofFinEmbEquiv.symm s)
@[simp] lemma AltFunction.lift_wedge {n : ℕ} (f : AltFunction Y n A)
    (v : Fin n → Y) : f.lift (wedge n v) = f v := by
  classical
  by_cases hv : Function.Injective v
  · obtain ⟨s, σ, rfl⟩ := exists_sorted_perm v hv
    rw [wedge_perm, f.perm, ← basis_eq_wedge]
    simp only [Units.smul_def, map_zsmul, AltFunction.lift, Module.Basis.constr_basis]
  · rw [wedge_eq_zero_of_not_injective n hv, map_zero, f.zero v hv]
lemma linearMap_ext_wedge {n : ℕ} {f g : Degree Y n →ₗ[ℂ] A}
    (h : ∀ v, f (wedge n v) = g (wedge n v)) : f = g := by
  apply (basis n).ext
  intro s
  rw [basis_eq_wedge]
  exact h _
end Oriented
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y : Type*}
def d (n : ℕ) : Degree Y (n+1) →ₗ[ℂ] Degree Y n :=
  ((Chains.boundary Y).comp (Degree Y (n+1)).subtype).codRestrict _ fun x =>
    Chains.contraction_mem_exteriorPower (Chains.augmentation Y) n x.property
@[simp] lemma d_coe (n : ℕ) (x : Degree Y (n+1)) :
    (d n x : Chains.Algebra Y) = Chains.boundary Y x := rfl
lemma d_square (n : ℕ) (x : Degree Y (n+2)) : d n (d (n+1) x) = 0 := by
  ext
  exact Chains.boundary_square _ _
variable [LinearOrder Y]
omit [LinearOrder Y] in
lemma d_wedge (n : ℕ) (v : Fin (n+1) → Y) :
    d n (wedge (n+1) v) =
      ∑ i : Fin (n+1), (-1 : ℂ)^i.val • wedge n (fun j => v (i.succAbove j)) := by
  apply Subtype.ext
  change Chains.boundary Y (ExteriorAlgebra.ιMulti ℂ (n+1)
      (fun i => Finsupp.single (v i) 1)) = _
  rw [Chains.boundary, Chains.contraction_ιMulti]
  simp only [Chains.augmentation_single, mul_one, Submodule.coe_sum,
    Submodule.coe_smul, wedge, exteriorPower.ιMulti_apply_coe]
end ChainHomotopy
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse
open Set Finset
open scoped Classical
section
end
end Sparse
namespace Fundamental
section
open scoped BigOperators
open Oriented ChainHomotopy
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
def faces (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (k : ℕ) :
    Finset (Set.powersetCard E k) := by
  classical
  exact hK.toFinset.subtype fun s : Finset E => s ∈ Set.powersetCard E k
omit [LinearOrder E] in
@[simp] lemma mem_faces (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (k : ℕ) (s : Set.powersetCard E k) : s ∈ faces K hK k ↔ s.val ∈ K.faces := by
  classical
  simp only [faces,Finset.mem_subtype,Set.Finite.mem_toFinset]
end
section
end
open scoped Classical
end
open scoped BigOperators Classical
open Oriented ChainHomotopy
section
end
section
end
section
end
end Fundamental
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y Z W : Type*}
def vertexMap (f : Y → Z) : (Y →₀ ℂ) →ₗ[ℂ] (Z →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ f
def relabel (n : ℕ) (f : Y → Z) : Degree Y n →ₗ[ℂ] Degree Z n :=
  exteriorPower.map n (vertexMap f)
@[simp] lemma vertexMap_single (f : Y → Z) (y : Y) (a : ℂ) :
    vertexMap f (Finsupp.single y a) = Finsupp.single (f y) a :=
  Finsupp.mapDomain_single
@[simp] lemma relabel_wedge (n : ℕ) (f : Y → Z) (v : Fin n → Y) :
    relabel n f (wedge n v) = wedge n (f ∘ v) := by
  simp only [relabel, wedge, exteriorPower.map_apply_ιMulti, Function.comp_def,
    vertexMap_single]
end ChainHomotopy
namespace Fundamental
open scoped BigOperators Classical
open Oriented ChainHomotopy
end Fundamental
namespace Sparse
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def restrictComplex (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
  indep hs := B.indep hs.1
  inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
end Sparse
namespace Fundamental
open scoped BigOperators Classical
open Oriented ChainHomotopy
end Fundamental
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
instance {n : ℕ} : CoeFun (AltFunction Y n A) (fun _ => (Fin n → Y) → A) :=
  ⟨AltFunction.toFun⟩
end Oriented
namespace ChainHomotopy
section
open scoped BigOperators
open Oriented
variable {Y : Type*}
variable [LinearOrder Y]
structure Complex (Y : Type*) where
  faces : Set (Finset Y)
  empty_mem : ∅ ∈ faces
  down_closed : ∀ {s t}, s ∈ faces → t ⊆ s → t ∈ faces
def Complex.chains (K : Complex Y) (n : ℕ) : Submodule ℂ (Degree Y n) :=
  Submodule.span ℂ {x | ∃ v : Fin n → Y,
    (Finset.univ.image v) ∈ K.faces ∧ wedge n v = x}
lemma Complex.wedge_mem (K : Complex Y) {n : ℕ} (v : Fin n → Y)
    (hv : Finset.univ.image v ∈ K.faces) : wedge n v ∈ K.chains n :=
  Submodule.subset_span ⟨v, hv, rfl⟩
lemma Complex.d_mem (K : Complex Y) (n : ℕ) {x : Degree Y (n+1)}
    (hx : x ∈ K.chains (n+1)) : d n x ∈ K.chains n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [d_wedge]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply K.wedge_mem
    apply K.down_closed hv
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
end
section
open scoped BigOperators
open Oriented
variable {Y Z W : Type*}
lemma augmentation_vertexMap (f : Y → Z) (x : Y →₀ ℂ) :
    Chains.augmentation Z (vertexMap f x) = Chains.augmentation Y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single y c => simp
variable [LinearOrder Y]
lemma relabel_coe (n : ℕ) (f : Y → Z) (x : Degree Y n) :
    (relabel n f x : Chains.Algebra Z) =
      ExteriorAlgebra.map (vertexMap f) (x : Chains.Algebra Y) := by
  have he : (Degree Z n).subtype.comp (relabel n f) =
      (ExteriorAlgebra.map (vertexMap f)).toLinearMap.comp (Degree Y n).subtype := by
    apply linearMap_ext_wedge
    intro v
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [relabel_wedge]
    simp only [wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
      Function.comp_def, vertexMap_single]
  exact LinearMap.congr_fun he x
lemma d_relabel (n : ℕ) (f : Y → Z) (x : Degree Y (n+1)) :
    d n (relabel (n+1) f x) = relabel n f (d n x) := by
  apply Subtype.ext
  simp only [d_coe, relabel_coe]
  exact Chains.contraction_map (Chains.augmentation Y) (Chains.augmentation Z)
    (vertexMap f) (augmentation_vertexMap f) x
@[simp] lemma relabel_id (n : ℕ) : relabel n (id : Y → Y) = LinearMap.id := by
  apply linearMap_ext_wedge
  intro v
  simp only [relabel_wedge, Function.id_comp, LinearMap.id_apply]
end
open scoped BigOperators
open Oriented
variable {Y H : Type*} [LinearOrder Y] [Monoid H] [MulAction H Y]
def Complex.IsInvariant (K : Complex Y) : Prop :=
  ∀ h : H, ∀ s ∈ K.faces, s.image (fun y => h • y) ∈ K.faces
lemma Complex.relabel_mem (K : Complex Y) (hK : K.IsInvariant (H := H))
    (n : ℕ) (h : H) {x : Degree Y n} (hx : x ∈ K.chains n) :
    relabel n (fun y => h • y) x ∈ K.chains n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [relabel_wedge]
    apply K.wedge_mem
    simpa only [Finset.image_image] using hK h (Finset.univ.image v) hv
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
def Complex.relations (K : Complex Y) (hK : K.IsInvariant (H := H)) (n : ℕ) :
    Submodule ℂ (K.chains n) :=
  Submodule.span ℂ (Set.range fun p : H × K.chains n =>
    (⟨relabel n (fun y => p.1 • y) p.2, K.relabel_mem hK n p.1 p.2.property⟩ : K.chains n) - p.2)
end ChainHomotopy
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace ChainHomotopy
open scoped BigOperators
open Oriented
variable {Y H : Type*} [LinearOrder Y]
lemma tuple_image_perm {n : ℕ} (v : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    Finset.univ.image (v ∘ σ) = Finset.univ.image v := by
  classical
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩,
    fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
def Complex.projectionValues (K : Complex Y) (n : ℕ) : AltFunction Y n (K.chains n) := by
  classical
  refine {
  toFun := ?_, perm := ?_, zero := ?_ }
  · exact fun v => if hv : Finset.univ.image v ∈ K.faces then ⟨wedge n v, K.wedge_mem v hv⟩ else 0
  · intro v σ
    have he := tuple_image_perm v σ
    by_cases hv : Finset.univ.image v ∈ K.faces
    · simp only [he, dif_pos hv]
      apply Subtype.ext
      exact wedge_perm n v σ
    · simp only [he, dif_neg hv, smul_zero]
  · intro v hv
    split_ifs
    · apply Subtype.ext
      exact wedge_eq_zero_of_not_injective n hv
    · rfl
def Complex.projection (K : Complex Y) (n : ℕ) : Degree Y n →ₗ[ℂ] K.chains n :=
  (K.projectionValues n).lift
open Classical in
lemma Complex.projection_wedge (K : Complex Y) (n : ℕ) (v : Fin n → Y) :
    (K.projection n (wedge n v) : Degree Y n) =
      if Finset.univ.image v ∈ K.faces then wedge n v else 0 := by
  classical
  rw [projection, AltFunction.lift_wedge]
  dsimp only [Complex.projectionValues]
  split_ifs <;> rfl
lemma Complex.projection_self (K : Complex Y) (n : ℕ) {x : Degree Y n}
    (hx : x ∈ K.chains n) : (K.projection n x : Degree Y n) = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [K.projection_wedge, if_pos hv]
  | zero => simp only [map_zero, Submodule.coe_zero]
  | add x y _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, Submodule.coe_smul, hx]
variable [Group H] [MulAction H Y]
lemma Complex.image_mem_iff (K : Complex Y) (hK : K.IsInvariant (H := H))
    (h : H) (s : Finset Y) : s.image (fun y => h • y) ∈ K.faces ↔ s ∈ K.faces := by
  constructor
  · intro hs
    have he := hK h⁻¹ _ hs
    simpa only [Finset.image_image, Function.comp_def, inv_smul_smul, Finset.image_id'] using he
  · exact hK h s
lemma Complex.projection_relabel (K : Complex Y) (hK : K.IsInvariant (H := H))
    (n : ℕ) (h : H) (x : Degree Y n) :
    (K.projection n (relabel n (fun y => h • y) x) : Degree Y n) =
      relabel n (fun y => h • y) (K.projection n x : Degree Y n) := by
  classical
  have he : ((K.chains n).subtype.comp (K.projection n)).comp
      (relabel n (fun y => h • y)) =
      (relabel n (fun y => h • y)).comp ((K.chains n).subtype.comp (K.projection n)) := by
    apply linearMap_ext_wedge
    intro v
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, relabel_wedge,
      K.projection_wedge]
    have he : Finset.univ.image ((fun y => h • y) ∘ v) ∈ K.faces ↔
        Finset.univ.image v ∈ K.faces := by
      rw [← Finset.image_image]
      exact K.image_mem_iff hK h _
    by_cases hv : Finset.univ.image v ∈ K.faces
    · rw [if_pos (he.mpr hv), if_pos hv, relabel_wedge]
    · rw [if_neg (mt he.mp hv), if_neg hv, map_zero]
  exact LinearMap.congr_fun he x
end ChainHomotopy
namespace BarycentricChains
open scoped BigOperators
open Oriented ChainHomotopy
end BarycentricChains
end BassTrace
end
end OAI
end

section
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def cell {I : Type*} (a : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
  {x | ∀ i, a i x ≤ b i}
section BoundedRay
end BoundedRay
end BassTrace.Sparse.Cuts
end OAI
end

section
namespace OAI
namespace BassTrace.Sparse.Cuts
open Set Finset
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
section Restriction
def restrictComplex (B : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ B.faces ∧ (s : Set E) ⊆ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨B.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨B.down_closed hs.1 hts ht, fun _ hx => hs.2 (hts hx)⟩
  indep hs := B.indep hs.1
  inter_subset_convexHull hs ht := B.inter_subset_convexHull hs.1 ht.1
end Restriction
section Trace
def RespectsSet (B : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
  ∀ s ∈ B.faces, convexHull ℝ (s : Set E) ∩ P = convexHull ℝ ((s : Set E) ∩ P)
end Trace
section GeneralBoundary
end GeneralBoundary
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def SupportingFace (Q P : Set V) : Prop :=
  ∃ (f : V →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧
    Q = P ∩ {x | f x = b}
lemma SupportingFace.subset {Q P : Set V} (h : SupportingFace Q P) : Q ⊆ P := by
  obtain ⟨f, b, _, rfl⟩ := h
  exact Set.inter_subset_left
structure CellData (P : Set V) where
  n : ℕ
  a : Fin n → V →ₗ[ℝ] ℝ
  b : Fin n → ℝ
  eq_cell : P = cell a b
  bounded : Bornology.IsBounded P
  center : V
  center_mem : center ∈ P
  center_support : ∀ (f : V →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ P, f x ≤ d) →
    f center = d → ∀ x ∈ P, f x = d
structure FiniteCellFamily (F : Finset (Set V)) : Prop where
  data : ∀ P ∈ F, Nonempty (CellData P)
  faces : ∀ P ∈ F, ∀ Q, SupportingFace Q P → Q.Nonempty → Q ∈ F
  inter : ∀ P ∈ F, ∀ Q ∈ F, SupportingFace (P ∩ Q) P
def familySpace (F : Finset (Set V)) : Set V := {x | ∃ P ∈ F, x ∈ P}
structure CellTriangulation (F : Finset (Set V)) where
  complex : Geometry.SimplicialComplex ℝ V
  finite : complex.faces.Finite
  space : complex.space = familySpace F
  trace : ∀ P ∈ F, RespectsSet complex P
  carrier : ∀ s ∈ complex.faces, ∃ P ∈ F, convexHull ℝ (s : Set V) ⊆ P
open scoped Classical
end BassTrace.Sparse.Cuts
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse
open Set
open scoped Topology
end Sparse
namespace Sparse.Cuts
section
end
section
open Set Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def geometricRestriction (K : Geometry.SimplicialComplex ℝ E) (P : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
def IsMarked (K : Geometry.SimplicialComplex ℝ E) (P : Set E) : Prop :=
  ∀ x ∈ P, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
    convexHull ℝ (s : Set E) ⊆ P
end
section
open Set
end
section
open Set Finset
end
section
open Set Finset
section
namespace LocalCutData
end LocalCutData
end
open Set Finset
namespace LocalCutData
end LocalCutData
end
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
open scoped Classical
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma coe_filter_mem (s : Finset V) (P : Set V) :
    ((s.filter (· ∈ P) : Finset V) : Set V) = (s : Set V) ∩ P := by
  ext x
  simp
lemma respectsSet_face {K : Geometry.SimplicialComplex ℝ V} {P : Set V}
    (hP : RespectsSet K P) {s : Finset V} (hs : s ∈ K.faces)
    (hne : (convexHull ℝ (s : Set V) ∩ P).Nonempty) :
    s.filter (· ∈ P) ∈ K.faces := by
  classical
  apply K.down_closed hs (Finset.filter_subset _ _)
  have hh := hP s hs
  rw [hh] at hne
  rw [← coe_filter_mem s P] at hne
  exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hne)
namespace LocalCutData
end LocalCutData
namespace UniversalCuts
end UniversalCuts
end Sparse.Cuts
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace.Sparse.Cuts
open Set Finset
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
structure Subdivision (K : Geometry.SimplicialComplex ℝ V) where
  complex : Geometry.SimplicialComplex ℝ V
  space_eq : complex.space = K.space
  carrier : ∀ s ∈ complex.faces, ∃ t ∈ K.faces,
    convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V)
  respects : ∀ s ∈ K.faces, RespectsSet complex (convexHull ℝ (s : Set V))
  finite : ∀ s ∈ K.faces,
    (restrictComplex complex (convexHull ℝ (s : Set V))).faces.Finite
namespace Subdivision
end Subdivision
namespace UniversalCuts
end UniversalCuts
structure SubdivisionFamily (X : Type*) [TopologicalSpace X]
    (K : Geometry.SimplicialComplex ℝ V) where
  val : X → Subdivision K
  localConstancy : ∀ s ∈ K.faces, IsLocallyConstant
    (fun x => (restrictComplex (val x).complex (convexHull ℝ (s : Set V))).faces)
namespace UniversalCuts
end UniversalCuts
end
section
namespace SubdivisionFamily
end SubdivisionFamily
end
section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X]
variable {K : Geometry.SimplicialComplex ℝ V}
def Refines (L K : Geometry.SimplicialComplex ℝ V) : Prop :=
  ∃ S : Subdivision K, S.complex = L
structure MarkedFamily (T : SubdivisionFamily X K) where
  val : X → Set V
  marked : ∀ x, IsMarked (T.val x).complex (val x)
  localConstancy : ∀ s ∈ K.faces, IsLocallyConstant (fun x =>
    (restrictComplex (geometricRestriction (T.val x).complex (val x))
      (convexHull ℝ (s : Set V))).faces)
def ComponentDiameter (ρ : V → V → ℝ) (P : Set V) (R : ℝ) : Prop :=
  ∀ C : Set V, IsPreconnected C → C ⊆ P →
    ∀ p ∈ C, ∀ q ∈ C, ρ p q ≤ R
def DimensionDrop (T S : Geometry.SimplicialComplex ℝ V) (P Z : Set V) : Prop :=
  ∀ F ∈ T.faces, convexHull ℝ (F : Set V) ⊆ P →
    ∀ E ∈ S.faces, convexHull ℝ (E : Set V) ⊆ convexHull ℝ (F : Set V) ∩ Z →
      E.card < F.card
structure AdmissibleStep (ρ : V → V → ℝ) (R : ℝ)
    (T : SubdivisionFamily X K) (P : MarkedFamily T) where
  next : SubdivisionFamily X K
  finer : ∀ x, Refines (next.val x).complex (T.val x).complex
  oldMarked : ∀ x, IsMarked (next.val x).complex (P.val x)
  zero : MarkedFamily next
  subset : ∀ x, zero.val x ⊆ P.val x
  dimensionDrop : ∀ x, DimensionDrop (T.val x).complex (next.val x).complex (P.val x) (zero.val x)
  diameter : ∀ x, ComponentDiameter ρ (P.val x \ zero.val x) (2*R)
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Subdivision
variable {K : Geometry.SimplicialComplex ℝ V} (S : Subdivision K)
lemma carrier_in {P : Set V} (hP : RespectsSet K P) {s : Finset V}
    (hs : s ∈ S.complex.faces) (hsp : (s : Set V) ⊆ P) :
    ∃ t ∈ K.faces, (t : Set V) ⊆ P ∧ convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) := by
  classical
  obtain ⟨t,ht,hst⟩ := S.carrier s hs
  have hv := Set.subset_inter ((subset_convexHull ℝ _).trans hst) hsp
  have hne := (S.complex.nonempty_of_mem_faces hs).to_set.mono hv
  refine ⟨t.filter (· ∈ P),respectsSet_face hP ht hne,?_,?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · apply convexHull_min _ (convex_convexHull ℝ _)
    simpa only [coe_filter_mem] using (hP t ht ▸ hv)
lemma preserves_respects {P : Set V} (hP : RespectsSet K P) : RespectsSet S.complex P := by
  classical
  intro s hs
  obtain ⟨t,ht,hst⟩ := S.carrier s hs
  by_cases hh : (convexHull ℝ (t : Set V) ∩ P).Nonempty
  · let u := t.filter (· ∈ P)
    have hu : u ∈ K.faces := respectsSet_face hP ht hh
    have he : convexHull ℝ (u : Set V) = convexHull ℝ (t : Set V) ∩ P := by
      simpa only [u,coe_filter_mem] using (hP t ht).symm
    have htrace := S.respects u hu s hs
    have hc : convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) =
        convexHull ℝ (s : Set V) ∩ P := by
      rw [he,← Set.inter_assoc,Set.inter_eq_left.mpr hst]
    have hv : (s : Set V) ∩ convexHull ℝ (u : Set V) = (s : Set V) ∩ P := by
      rw [he,← Set.inter_assoc,Set.inter_eq_left.mpr ((subset_convexHull ℝ _).trans hst)]
    simpa only [hc,hv] using htrace
  · have hc : convexHull ℝ (s : Set V) ∩ P = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hh ⟨x,hst hx.1,hx.2⟩)
    have hv : (s : Set V) ∩ P = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hh ⟨x,hst (subset_convexHull ℝ _ hx.1),hx.2⟩)
    rw [hc,hv,convexHull_empty]
lemma finite_on_respected {P : Set V} (hP : RespectsSet K P)
    (hf : (restrictComplex K P).faces.Finite) : (restrictComplex S.complex P).faces.Finite := by
  have hh : (⋃ t ∈ (restrictComplex K P).faces,
      (restrictComplex S.complex (convexHull ℝ (t : Set V))).faces).Finite :=
    hf.biUnion (fun t ht => S.finite t ht.1)
  apply hh.subset
  intro s hs
  obtain ⟨t,ht,htP,hst⟩ := S.carrier_in hP hs.1 hs.2
  exact Set.mem_iUnion₂.mpr ⟨t,⟨ht,htP⟩,hs.1,(subset_convexHull ℝ _).trans hst⟩
def trans {L : Geometry.SimplicialComplex ℝ V} (T : Subdivision L)
    (h : T.complex = K) : Subdivision L where
  complex := S.complex
  space_eq := S.space_eq.trans (h ▸ T.space_eq)
  carrier := by
    intro s hs
    obtain ⟨t,ht,hst⟩ := S.carrier s hs
    obtain ⟨u,hu,htu⟩ := T.carrier t (h.symm ▸ ht)
    exact ⟨u,hu,hst.trans htu⟩
  respects := fun s hs => S.preserves_respects (h ▸ T.respects s hs)
  finite := fun s hs => S.finite_on_respected (h ▸ T.respects s hs) (h ▸ T.finite s hs)
end Subdivision
lemma Refines.trans {K L M : Geometry.SimplicialComplex ℝ V}
    (hML : Refines M L) (hLK : Refines L K) : Refines M K := by
  obtain ⟨S,rfl⟩ := hML
  obtain ⟨T,hT⟩ := hLK
  exact ⟨S.trans T hT,rfl⟩
end BassTrace.Sparse.Cuts
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace.Sparse.Cuts
section
open Set Finset
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
structure PointFiltration (K : Geometry.SimplicialComplex ℝ V) (n : ℕ) where
  T : ℕ → Geometry.SimplicialComplex ℝ V
  Z : ℕ → Set V
  top : T n = K
  top_space : Z n = K.space
  marked : ∀ i, i ≤ n → IsMarked (T i) (Z i)
  finer : ∀ i, i < n → Refines (T i) (T (i+1))
  nested : ∀ i, i < n → Z i ⊆ Z (i+1)
  drop : ∀ i, i < n → DimensionDrop (T (i+1)) (T i) (Z (i+1)) (Z i)
namespace PointFiltration
variable {K : Geometry.SimplicialComplex ℝ V} {n : ℕ} (Q : PointFiltration K n)
lemma subset {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) : Q.Z j ⊆ Q.Z i := by
  induction i, hji using Nat.le_induction with
  | base => exact subset_rfl
  | succ i hji ih => exact (ih (by omega)).trans (Q.nested i (by omega))
end PointFiltration
end
section
open Set Finset
end
section
open Set Finset
namespace UniversalCuts
end UniversalCuts
end
open Set Finset
open scoped Classical Topology
namespace MarkedFamily
end MarkedFamily
end BassTrace.Sparse.Cuts
end
end OAI
end

section
namespace OAI
namespace BassTrace.Sparse
open Finset
structure FinProbability (Y : Type*) where
  coeff : Y →₀ ℝ
  nonneg : ∀ y, 0 ≤ coeff y
  total : coeff.sum (fun _ r => r) = 1
namespace FinProbability
variable {Y : Type*}
theorem ext_coeff {p q : FinProbability Y} (h : p.coeff = q.coeff) : p = q := by
  cases p
  cases q
  cases h
  rfl
end FinProbability
end BassTrace.Sparse
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse.GraphGeometry
section
open scoped BigOperators
open FinProbability
variable {Y : Type*} (Γ : SimpleGraph Y)
abbrev graphMetric (hΓ : Γ.Connected) : MetricSpace Y where
  dist a b := (Γ.dist a b : ℝ)
  dist_self a := by simp
  dist_comm a b := by rw [Γ.dist_comm]
  dist_triangle a b c := by
    exact_mod_cast (hΓ.preconnected a b).dist_triangle_left c
  eq_of_dist_eq_zero {a b} hab := by
    exact (hΓ.preconnected a b).dist_eq_zero_iff.mp (by exact_mod_cast hab)
end
open Set Finset
end Sparse.GraphGeometry
namespace Sparse
open Set Finset
open scoped BassTrace.Sparse
end Sparse
namespace Sparse.GraphGeometry
open Set Finset
open scoped BassTrace.Sparse Topology
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace.Sparse.FinProbability
open Set Finset
variable {Y Z W : Type*}
def push (e : Y ≃ Z) (p : FinProbability Y) : FinProbability Z where
  coeff := Finsupp.equivMapDomain e p.coeff
  nonneg z := p.nonneg (e.symm z)
  total := by
    classical
    change ∑ z ∈ p.coeff.support.map e.toEmbedding, p.coeff (e.symm z) = 1
    rw [Finset.sum_map]
    simpa [Finsupp.sum] using p.total
@[simp] lemma push_coeff_apply (e : Y ≃ Z) (p : FinProbability Y) (z : Z) :
    (push e p).coeff z = p.coeff (e.symm z) := rfl
@[simp] lemma push_refl (p : FinProbability Y) : push (Equiv.refl Y) p = p := by
  apply FinProbability.ext_coeff
  ext y
  rfl
@[simp] lemma push_symm_push (e : Y ≃ Z) (p : FinProbability Y) :
    push e.symm (push e p) = p := by
  apply FinProbability.ext_coeff
  ext y
  simp
end BassTrace.Sparse.FinProbability
namespace BassTrace.Sparse
open scoped Pointwise
variable {H Y : Type*} [Group H] [MulAction H Y]
scoped instance probabilityMulAction : MulAction H (FinProbability Y) where
  smul h p := p.push (MulAction.toPerm h)
  one_smul p := by
    apply FinProbability.ext_coeff
    ext y
    change p.coeff ((1 : H)⁻¹ • y) = p.coeff y
    simp
  mul_smul h k p := by
    apply FinProbability.ext_coeff
    ext y
    change p.coeff ((h * k)⁻¹ • y) = p.coeff (k⁻¹ • (h⁻¹ • y))
    simp [mul_smul]
open scoped BassTrace.Sparse
@[simp] lemma smul_probability_coeff (h : H) (p : FinProbability Y) (y : Y) :
    (h • p).coeff y = p.coeff (h⁻¹ • y) := rfl
end BassTrace.Sparse
namespace BassTrace.Sparse.OrbitForms
open Set Finset
variable {H Y I : Type*} [Group H] [MulAction H Y]
structure Data (I : Type*) (Y : Type*) where
  form : I → (Y →₀ ℝ) →ₗ[ℝ] ℝ
  support : I → Finset Y
  vanish : ∀ i p, (∀ y ∈ support i, p y = 0) → form i p = 0
end BassTrace.Sparse.OrbitForms
namespace BassTrace.Sparse.BallOrbitForms
open Set Finset
open scoped BassTrace.Sparse
end BassTrace.Sparse.BallOrbitForms
namespace BassTrace.Sparse.OrbitForms
open Set Finset
open scoped BassTrace.Sparse
end BassTrace.Sparse.OrbitForms
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse.Cuts
open Set Finset MeasureTheory
open scoped ENNReal
end Sparse.Cuts
namespace Sparse
section
open Set MeasureTheory
open scoped ENNReal
end
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical Pointwise
variable {H Y X : Type*} [Group H] [MulAction H Y] [IsCancelSMul H Y]
  [DecidableEq Y] [TopologicalSpace X] [CompactSpace X] [MulAction H X]
  [MeasurableSpace X] [BorelSpace X]
def SourceTop (K : PreAbstractSimplicialComplex Y) (n : ℕ) :=
  {s : Finset Y // s ∈ K.faces ∧ s.card=n+1}
instance (K : PreAbstractSimplicialComplex Y) (n : ℕ) : DecidableEq (SourceTop K n) :=
  inferInstanceAs (DecidableEq {s : Finset Y // s ∈ K.faces ∧ s.card=n+1})
end
end Sparse
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
namespace Sparse
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse ENNReal Classical
end
open Finset Set
open scoped Pointwise Classical
variable {H Y : Type*} [Group H] [MulAction H Y] [DecidableEq Y]
variable (K : PreAbstractSimplicialComplex Y) (n : ℕ)
variable (hact : ∀ (h : H) s, s ∈ K.faces → s.map (MulAction.toPerm h).toEmbedding ∈ K.faces)
lemma smul_finset_eq_map (h : H) (s : Finset Y) :
    h • s=s.map (MulAction.toPerm h).toEmbedding := by
  ext y
  simp only [Finset.mem_smul_finset,Finset.mem_map]
  rfl
abbrev sourceTopAction : MulAction H (SourceTop K n) where
  smul h σ := ⟨h • σ.val,by rw [smul_finset_eq_map]; exact hact h σ.val σ.property.1,
    by simpa only [Finset.card_smul_finset] using σ.property.2⟩
  one_smul σ := Subtype.ext (one_smul H σ.val)
  mul_smul h k σ := Subtype.ext (mul_smul h k σ.val)
lemma sourceTop_stabilizer_eq (σ : SourceTop K n) :
    letI := sourceTopAction K n hact
    MulAction.stabilizer H σ=MulAction.stabilizer H σ.val := by
  let := sourceTopAction K n hact
  ext h
  change (h • σ=σ) ↔ h • σ.val=σ.val
  exact ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩
lemma finite_sourceTop_stabilizer [IsCancelSMul H Y] (σ : SourceTop K n) :
    letI := sourceTopAction K n hact
    Finite (MulAction.stabilizer H σ) := by
  let := sourceTopAction K n hact
  rw [sourceTop_stabilizer_eq K n hact]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [σ.property.2]; omega : 0<σ.val.card)
  let f : MulAction.stabilizer H σ.val → σ.val := fun h => ⟨h.val • v,by
    have hh := Finset.smul_mem_smul_finset (a := h.val) hv
    rw [h.property] at hh
    exact hh⟩
  apply Finite.of_injective f
  intro h k he
  exact Subtype.ext (IsCancelSMul.right_cancel h.val k.val v (congrArg Subtype.val he))
end Sparse
namespace Sparse.OrbitAreas
section
open scoped BigOperators Pointwise ENNReal
end
section
open MeasureTheory Set
open scoped ENNReal
end
open Set Finset MeasureTheory
open scoped Pointwise ENNReal Classical
end Sparse.OrbitAreas
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Sparse
def volumeThreshold (D : ℕ) : ℕ := (4 * D ^ 3 + D + 3) ^ 2
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
end Sparse.GraphGeometry
namespace Sparse
open Set MeasureTheory
open scoped ENNReal
end Sparse
namespace Sparse.GraphGeometry
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
variable {H Y X : Type*} [Group H] [MulAction H Y] [DecidableEq Y] [Countable Y]
  [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [CompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
end Sparse.GraphGeometry
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Paths
open scoped BigOperators
section
variable {G ι : Type*} [Group G] [Fintype ι]
abbrev GroupMatrix := Matrix ι ι (MonoidAlgebra ℂ G)
abbrev ScalarMatrix := Matrix ι ι ℂ
def coefficient (e : GroupMatrix (G := G) (ι := ι)) (s : G) : ScalarMatrix (ι := ι) :=
  fun i j => (e i j).coeff s
def support (e : GroupMatrix (G := G) (ι := ι)) : Finset G := by
  classical
  exact Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (e i j).coeff.support
omit [Group G] in
lemma mem_support (e : GroupMatrix (G := G) (ι := ι)) (s : G) :
    s ∈ support e ↔ coefficient e s ≠ 0 := by
  classical
  simp only [support, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finsupp.mem_support_iff]
  constructor
  · rintro ⟨i,j,h⟩ he
    exact h (congrFun (congrFun he i) j)
  · intro h
    by_contra he
    apply h
    ext i j
    by_contra hij
    exact he ⟨i,j,hij⟩
omit [Group G] in
lemma entry_support_subset (e : GroupMatrix (G := G) (ι := ι)) (i j : ι) :
    (e i j).coeff.support ⊆ support e := by
  classical
  intro s hs
  simp only [support, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨i,j,hs⟩
lemma coefficient_mul (e f : GroupMatrix (G := G) (ι := ι)) (t : G) :
    coefficient (e*f) t = ∑ s ∈ support e, coefficient e s * coefficient f (s⁻¹*t) := by
  classical
  ext i j
  simp only [coefficient, Matrix.mul_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.sum_apply, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_subset (entry_support_subset e i k)
  intro s _ hs
  rw [Finsupp.notMem_support_iff.mp hs, zero_mul]
def kernel (e : GroupMatrix (G := G) (ι := ι)) (h k : G) : ScalarMatrix (ι := ι) :=
  coefficient e (h⁻¹*k)
lemma kernel_row_finite (e : GroupMatrix (G := G) (ι := ι)) (h : G) :
    Function.HasFiniteSupport (kernel e h) := by
  classical
  apply (support e).finite_toSet.image (fun s => h*s) |>.subset
  intro k hk
  refine ⟨h⁻¹*k, (mem_support e _).mpr hk, ?_⟩
  simp
lemma kernel_idempotent (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e) (h k : G) :
    (∑ s ∈ support e, kernel e h (h*s) * kernel e (h*s) k) = kernel e h k := by
  have hh := coefficient_mul e e (h⁻¹*k)
  rw [he] at hh
  simpa only [kernel, mul_inv_rev, inv_mul_cancel_left, mul_assoc] using hh.symm
lemma kernel_idempotent_finsum (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (h k : G) :
    (∑ᶠ u, kernel e h u * kernel e u k) = kernel e h k := by
  classical
  have hs : Function.support (fun u => kernel e h u * kernel e u k) ⊆
      (fun s => h*s) '' (support e : Set G) := by
    intro u hu
    refine ⟨h⁻¹*u, (mem_support e _).mpr ?_, by simp⟩
    intro hz
    exact hu (by change coefficient e (h⁻¹*u) * _ = 0; rw [hz, zero_mul])
  rw [finsum_eq_finsetSum_of_support_subset (f := fun u : G => kernel e h u * kernel e u k) (s := (support e).image (fun s => h*s))
    (by simpa only [Finset.coe_image] using hs)]
  rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel hab)]
  exact kernel_idempotent e he h k
end
section
variable {G : Type*} [Group G]
def pathSetoid (g : G) (n : ℕ) : Setoid (Fin (n+1) → G) where
  r h k := ∃ c : Subgroup.centralizer ({g} : Set G), ∀ i, (c : G)*h i = k i
  iseqv := ⟨fun h => ⟨1, by simp⟩, by
    rintro h k ⟨c,hc⟩
    refine ⟨c⁻¹, fun i => ?_⟩
    rw [← hc i]
    simp,
    by
    rintro h k l ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨d*c, fun i => ?_⟩
    change ((d:G)*(c:G))*h i = l i
    rw [mul_assoc,hc,hd]⟩
abbrev Orbit (g : G) (n : ℕ) := Quotient (pathSetoid g n)
def increment (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin (n+1)) : G :=
  (h i)⁻¹ * (if i = Fin.last n then g*h 0 else h (finRotate (n+1) i))
lemma increment_castSucc (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin n) :
    increment g n h i.castSucc = (h i.castSucc)⁻¹*h i.succ := by
  simp [increment,Fin.castSucc_ne_last]
lemma increment_last (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    increment g n h (Fin.last n) = (h (Fin.last n))⁻¹*g*h 0 := by
  simp [increment,mul_assoc]
lemma increment_invariant (g : G) (n : ℕ)
    (c : Subgroup.centralizer ({g} : Set G)) (h : Fin (n+1) → G) :
    increment g n (fun i => c*h i) = increment g n h := by
  funext i
  have hc := Subgroup.mem_centralizer_singleton_iff.mp c.property
  simp only [increment]
  split_ifs
  · rw [← mul_assoc g, ← hc, mul_assoc (c:G)]
    simp [mul_assoc]
  · simp [mul_assoc]
lemma increment_eq_imp_related (g : G) (n : ℕ) (h k : Fin (n+1) → G)
    (he : increment g n h = increment g n k) : pathSetoid g n h k := by
  let c : G := k 0*(h 0)⁻¹
  have hk (i : Fin (n+1)) : k i = c*h i := by
    induction i using Fin.induction with
    | zero => simp [c]
    | succ i hi =>
      have hi' := congrFun he i.castSucc
      rw [increment_castSucc,increment_castSucc,hi] at hi'
      have hm := congrArg (fun z => (c*h i.castSucc)*z) hi'
      simpa [mul_assoc] using hm.symm
  have ht := congrFun he (Fin.last n)
  rw [increment_last,increment_last,hk (Fin.last n),hk 0] at ht
  have hcg := congrArg (fun z => h (Fin.last n)*z*(h 0)⁻¹) ht
  have hc' : g = c⁻¹*g*c := by simpa [mul_inv_rev,mul_assoc] using hcg
  have hc : c*g = g*c := by
    calc c*g = c*(c⁻¹*g*c) := congrArg (c*·) hc'
         _ = g*c := by group
  exact ⟨⟨c,Subgroup.mem_centralizer_singleton_iff.mpr hc⟩,fun i => (hk i).symm⟩
def orbitIncrement (g : G) (n : ℕ) : Orbit g n → (Fin (n+1) → G) :=
  Quotient.lift (increment g n) (by
    rintro h k ⟨c,hc⟩
    have hk : k = fun i => c*h i := funext fun i => (hc i).symm
    rw [hk,increment_invariant])
lemma orbitIncrement_injective (g : G) (n : ℕ) :
    Function.Injective (orbitIncrement g n) := by
  intro q r
  induction q using Quotient.inductionOn with | _ h =>
    induction r using Quotient.inductionOn with | _ k =>
      exact fun he => Quotient.sound (increment_eq_imp_related g n h k he)
variable {ι : Type*} [Fintype ι]
def weight (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) : ℂ := by
  classical
  exact Matrix.trace (List.ofFn (fun i => coefficient e (increment g n h i))).prod
lemma weight_invariant (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (c : Subgroup.centralizer ({g} : Set G)) (h : Fin (n+1) → G) :
    weight e g n (fun i => c*h i) = weight e g n h := by
  classical
  simp only [weight,increment_invariant]
lemma weight_ne_zero_support (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) (hw : weight e g n h ≠ 0) (i : Fin (n+1)) :
    increment g n h i ∈ support e := by
  classical
  apply (mem_support e _).mpr
  intro hi
  apply hw
  have hz : (0 : ScalarMatrix (ι := ι)) ∈
      List.ofFn (fun j => coefficient e (increment g n h j)) := by
    exact List.mem_ofFn.mpr ⟨i,hi⟩
  simp only [weight,List.prod_eq_zero hz,Matrix.trace_zero]
def orbitWeight (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Orbit g n → ℂ := Quotient.lift (weight e g n) (by
  rintro h k ⟨c,hc⟩
  have hk : k = fun i => c*h i := funext fun i => (hc i).symm
  rw [hk,weight_invariant])
lemma orbitWeight_finite (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Function.HasFiniteSupport (orbitWeight e g n) := by
  classical
  have hfinite : {f : Fin (n+1) → G | ∀ i, f i ∈ support e}.Finite := by
    exact Set.Finite.pi' (fun _ => (support e).finite_toSet)
  apply (hfinite.preimage (orbitIncrement_injective g n).injOn).subset
  intro q hq
  induction q using Quotient.inductionOn with | _ h =>
    exact weight_ne_zero_support e g n h hq
def pathVector (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Orbit g n →₀ ℂ := Finsupp.ofSupportFinite (orbitWeight e g n) (orbitWeight_finite e g n)
end
section
variable {G : Type*} [Group G]
def twist (g : G) (n : ℕ) (h : Fin (n+1) → G) : Fin (n+1) → G :=
  Fin.snoc (fun i : Fin n => h i.succ) (g*h 0)
@[simp] lemma twist_castSucc (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin n) :
    twist g n h i.castSucc = h i.succ := by simp [twist]
@[simp] lemma twist_last (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    twist g n h (Fin.last n) = g*h 0 := by simp [twist]
lemma rotate_castSucc (n : ℕ) (i : Fin n) :
    finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
lemma increment_twist (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    increment g n (twist g n h) = increment g n h ∘ finRotate (n+1) := by
  funext i
  cases n with
  | zero =>
    have hi : i = Fin.last 0 := Fin.ext (by omega)
    subst i
    simp only [Function.comp_apply,finRotate_last,increment_last,twist_last]
    have hz : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hz,increment_last]
    simp [mul_assoc]
    exact twist_last g 0 h
  | succ n =>
    induction i using Fin.lastCases with
    | last =>
      simp only [increment_last,twist_last,Function.comp_apply,finRotate_last]
      have hz : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
      rw [hz,twist_castSucc,increment_castSucc]
      simp [mul_assoc]
    | cast i =>
      rw [increment_castSucc]
      simp only [Function.comp_apply,rotate_castSucc,twist_castSucc]
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.succ_last,twist_last,increment_last,mul_assoc]
      | cast i =>
        rw [← Fin.castSucc_succ,twist_castSucc,increment_castSucc]
variable {ι : Type*} [Fintype ι]
lemma weight_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) : weight e g n (twist g n h) = weight e g n h := by
  classical
  simp only [weight,increment_twist,Function.comp_apply]
  rw [List.ofFn_succ',List.ofFn_succ]
  simp only [rotate_castSucc,finRotate_last,List.prod_concat,List.prod_cons]
  exact Matrix.trace_mul_comm _ _
end
variable {G ι : Type*} [Group G] [Fintype ι]
def prefixProduct (e : GroupMatrix (G := G) (ι := ι)) {n : ℕ}
    (h : Fin (n+1) → G) : ScalarMatrix (ι := ι) := by
  classical
  exact (List.ofFn (fun i : Fin n => kernel e (h i.castSucc) (h i.succ))).prod
lemma weight_eq_prefix (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) : weight e g n h =
      Matrix.trace (prefixProduct e h * kernel e (h (Fin.last n)) (g*h 0)) := by
  classical
  rw [weight,List.ofFn_succ',List.prod_concat]
  simp only [increment_castSucc,increment_last,prefixProduct,kernel,mul_assoc]
lemma prefixProduct_snoc (e : GroupMatrix (G := G) (ι := ι)) (n : ℕ)
    (h : Fin (n+1) → G) (u : G) :
    prefixProduct e (Fin.snoc h u) = prefixProduct e h * kernel e (h (Fin.last n)) u := by
  classical
  unfold prefixProduct
  rw [List.ofFn_succ',List.prod_concat]
  congr 1
  · congr 2
    funext i
    simp [← Fin.castSucc_succ]
  · simp
lemma weight_snoc (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (h : Fin (n+1) → G) (u : G) : weight e g (n+1) (Fin.snoc h u) =
    Matrix.trace (prefixProduct e h *
      (kernel e (h (Fin.last n)) u * kernel e u (g*h 0))) := by
  classical
  rw [weight_eq_prefix,prefixProduct_snoc]
  have hz : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
  simp only [Fin.snoc_last,mul_assoc,hz,Fin.snoc_castSucc]
lemma weight_snoc_finsum (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    (∑ᶠ u : G, weight e g (n+1) (Fin.snoc h u)) = weight e g n h := by
  classical
  let f : ScalarMatrix (ι := ι) →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ (prefixProduct e h))
  have hs : Function.HasFiniteSupport (fun u =>
      kernel e (h (Fin.last n)) u * kernel e u (g*h 0)) := by
    apply (kernel_row_finite e (h (Fin.last n))).subset
    intro u hu hz
    apply hu
    dsimp only
    rw [hz,zero_mul]
  simp only [weight_snoc]
  rw [weight_eq_prefix]
  change (∑ᶠ u : G, f (kernel e (h (Fin.last n)) u * kernel e u (g*h 0))) = _
  rw [← map_finsum f hs,kernel_idempotent_finsum e he]
  rfl
end BassTrace.Paths
end
end OAI
end

section
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Paths
open scoped BigOperators
section
lemma mapDomain_apply_of_fibre {A B C M : Type*} [AddCommMonoid M]
    (v : A →₀ M) (d : A → B) (b : B) (j : C → A)
    (hj : Function.Injective j) (hf : ∀ a, d a = b ↔ a ∈ Set.range j) :
    (v.mapDomain d) b = ∑ᶠ c : C, v (j c) := by
  classical
  have hs : Function.support (fun a => if d a = b then v a else 0) ⊆ (v.support : Set A) := by
    intro a ha
    by_contra hnot
    apply ha
    simp [Finsupp.notMem_support_iff.mp hnot]
  calc
    (v.mapDomain d) b = ∑ a ∈ v.support, if d a = b then v a else 0 := by
      simp [Finsupp.mapDomain,Finsupp.sum,Finsupp.single_apply,eq_comm]
    _ = ∑ᶠ a : A, if d a = b then v a else 0 :=
      (finsum_eq_finsetSum_of_support_subset _ hs).symm
    _ = ∑ᶠ a ∈ Set.range j, v a := by simp only [finsum_eq_if,← hf]
    _ = ∑ᶠ c : C, v (j c) := finsum_mem_range hj
variable {G : Type*} [Group G]
def deleteLast (g : G) (n : ℕ) : Orbit g (n+1) → Orbit g n :=
  Quotient.map (fun h i => h i.castSucc) (by
    rintro h k ⟨c,hc⟩
    exact ⟨c,fun i => hc i.castSucc⟩)
def insertOrbit (g : G) (n : ℕ) (h : Fin (n+1) → G) (u : G) : Orbit g (n+1) :=
  Quotient.mk _ (Fin.snoc h u)
@[simp] lemma deleteLast_insertOrbit (g : G) (n : ℕ) (h : Fin (n+1) → G) (u : G) :
    deleteLast g n (insertOrbit g n h u) = Quotient.mk _ h := by
  change Quotient.mk (pathSetoid g n) (fun i : Fin (n+1) => Fin.snoc (α := fun _ => G) h u i.castSucc) = Quotient.mk (pathSetoid g n) h
  congr 1
  funext i
  exact Fin.snoc_castSucc (α := fun _ => G) u h i
lemma insertOrbit_injective (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    Function.Injective (insertOrbit g n h) := by
  intro u v huv
  obtain ⟨c,hc⟩ := Quotient.exact huv
  have h0 := hc ((0 : Fin (n+1)).castSucc)
  simp only [Fin.snoc_castSucc] at h0
  have hc1 : (c:G) = 1 := mul_right_cancel (h0.trans (one_mul _).symm)
  have hl := hc (Fin.last (n+1))
  simpa only [Fin.snoc_last,hc1,one_mul] using hl
lemma deleteLast_fibre (g : G) (n : ℕ) (h : Fin (n+1) → G) (q : Orbit g (n+1)) :
    deleteLast g n q = Quotient.mk _ h ↔ q ∈ Set.range (insertOrbit g n h) := by
  constructor
  · induction q using Quotient.inductionOn with | _ k =>
      intro hq
      obtain ⟨c,hc⟩ := Quotient.exact hq
      refine ⟨c*k (Fin.last (n+1)), ?_⟩
      apply Eq.symm
      apply Quotient.sound
      refine ⟨c,fun i => ?_⟩
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simpa only [Fin.snoc_castSucc] using hc i
  · rintro ⟨u,rfl⟩
    exact deleteLast_insertOrbit g n h u
variable {ι : Type*} [Fintype ι]
lemma pathVector_deleteLast (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) :
    (pathVector e g (n+1)).mapDomain (deleteLast g n) = pathVector e g n := by
  classical
  ext q
  induction q using Quotient.inductionOn with | _ h =>
    rw [mapDomain_apply_of_fibre _ _ _ (insertOrbit g n h)
      (insertOrbit_injective g n h) (deleteLast_fibre g n h)]
    change (∑ᶠ u, weight e g (n+1) (Fin.snoc h u)) = weight e g n h
    exact weight_snoc_finsum e he g n h
end
section
variable {G ι : Type*} [Group G] [Fintype ι]
def totalWeight (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) : ℂ :=
  (pathVector e g n).sum fun _ z => z
lemma totalWeight_succ (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : totalWeight e g (n+1) = totalWeight e g n := by
  unfold totalWeight
  rw [← pathVector_deleteLast e he g n]
  exact (Finsupp.sum_mapDomain_index (h := fun (_ : Orbit g n) (z : ℂ) => z)
    (fun _ => rfl) (fun _ _ _ => rfl)).symm
lemma totalWeight_eq_zeroDegree (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : totalWeight e g n = totalWeight e g 0 := by
  induction n with
  | zero => rfl
  | succ n hn => rw [totalWeight_succ e he,hn]
def zeroConjugate (g : G) (q : Orbit g 0) : G := orbitIncrement g 0 q 0
lemma zeroConjugate_mk (g h : G) :
    zeroConjugate g (Quotient.mk _ (fun _ => h)) = h⁻¹*g*h := by
  change increment g 0 (fun _ => h) (Fin.last 0) = _
  exact increment_last g 0 _
lemma zeroConjugate_injective (g : G) : Function.Injective (zeroConjugate g) := by
  intro a b hab
  apply orbitIncrement_injective g 0
  funext i
  have hi : i = (0 : Fin 1) := Fin.ext (by omega)
  subst i
  exact hab
lemma range_zeroConjugate (g : G) : Set.range (zeroConjugate g) = {s | IsConj s g} := by
  ext s
  constructor
  · rintro ⟨q,rfl⟩
    induction q using Quotient.inductionOn with | _ h =>
      change IsConj (increment g 0 h (Fin.last 0)) g
      rw [increment_last]
      apply isConj_iff.mpr
      refine ⟨h 0, ?_⟩
      have hl : Fin.last 0 = (0 : Fin 1) := rfl
      rw [hl]
      group
  · intro hs
    obtain ⟨h,hh⟩ := isConj_iff.mp hs
    refine ⟨Quotient.mk _ (fun _ => h), ?_⟩
    rw [zeroConjugate_mk,← hh]
    group
lemma orbitWeight_zeroDegree (e : GroupMatrix (G := G) (ι := ι)) (g : G)
    (q : Orbit g 0) : orbitWeight e g 0 q = Matrix.trace (coefficient e (zeroConjugate g q)) := by
  classical
  induction q using Quotient.inductionOn with | _ h =>
    change weight e g 0 h = _
    simp only [weight,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
    rfl
lemma totalWeight_finsum (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    totalWeight e g n = ∑ᶠ q, orbitWeight e g n q := by
  classical
  exact (finsum_eq_finsetSum_of_support_subset _ (by
    intro q hq
    exact (Finsupp.mem_support_iff.mpr hq : q ∈ (pathVector e g n).support))).symm
lemma totalWeight_conjugacy (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : totalWeight e g n =
    ∑ᶠ s ∈ {s : G | IsConj s g}, Matrix.trace (coefficient e s) := by
  rw [totalWeight_eq_zeroDegree e he,totalWeight_finsum]
  simp only [orbitWeight_zeroDegree]
  rw [← finsum_mem_range (f := fun s => Matrix.trace (coefficient e s)) (zeroConjugate_injective g),range_zeroConjugate]
end
variable {G : Type*} [Group G]
lemma twist_equivariant (g : G) (n : ℕ) (c : Subgroup.centralizer ({g} : Set G))
    (h : Fin (n+1) → G) : twist g n (fun i => c*h i) = fun i => c*twist g n h i := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [twist_last]
    rw [← mul_assoc,← Subgroup.mem_centralizer_singleton_iff.mp c.property,mul_assoc]
  | cast i => simp only [twist_castSucc]
def orbitTwist (g : G) (n : ℕ) : Orbit g n → Orbit g n :=
  Quotient.map (twist g n) (by
    rintro h k ⟨c,hc⟩
    have hk : k = fun i => c*h i := funext fun i => (hc i).symm
    rw [hk,twist_equivariant]
    exact ⟨c,fun _ => rfl⟩)
lemma orbitIncrement_twist (g : G) (n : ℕ) (q : Orbit g n) :
    orbitIncrement g n (orbitTwist g n q) = orbitIncrement g n q ∘ finRotate (n+1) := by
  induction q using Quotient.inductionOn with | _ h => exact increment_twist g n h
lemma orbitTwist_injective (g : G) (n : ℕ) : Function.Injective (orbitTwist g n) := by
  intro a b hab
  apply orbitIncrement_injective g n
  have he := congrArg (orbitIncrement g n) hab
  rw [orbitIncrement_twist,orbitIncrement_twist] at he
  funext i
  obtain ⟨j,rfl⟩ := (finRotate (n+1)).surjective i
  exact congrFun he j
lemma twist_surjective (g : G) (n : ℕ) : Function.Surjective (twist g n) := by
  intro h
  refine ⟨Fin.cons (α := fun _ => G) (g⁻¹*h (Fin.last n)) (fun i => h i.castSucc), ?_⟩
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp
lemma orbitTwist_surjective (g : G) (n : ℕ) : Function.Surjective (orbitTwist g n) := by
  intro q
  induction q using Quotient.inductionOn with | _ h =>
    obtain ⟨k,rfl⟩ := twist_surjective g n h
    exact ⟨Quotient.mk _ k,rfl⟩
variable {ι : Type*} [Fintype ι]
lemma orbitWeight_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (q : Orbit g n) : orbitWeight e g n (orbitTwist g n q) = orbitWeight e g n q := by
  induction q using Quotient.inductionOn with | _ h => exact weight_twist e g n h
lemma pathVector_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    (pathVector e g n).mapDomain (orbitTwist g n) = pathVector e g n := by
  ext q
  obtain ⟨p,rfl⟩ := orbitTwist_surjective g n q
  rw [Finsupp.mapDomain_apply (orbitTwist_injective g n)]
  exact (orbitWeight_twist e g n p).symm
omit [Fintype ι] in
lemma delete_twist_tuple (g : G) (n : ℕ) (h : Fin (n+2) → G) (i : Fin (n+1)) :
    (fun j => twist g (n+1) h (i.castSucc.succAbove j)) =
      twist g n (fun j => h (i.succ.succAbove j)) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i),twist_last,
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
  | cast j =>
    rw [Fin.castSucc_succAbove_castSucc]
    simp only [twist_castSucc,Fin.succ_succAbove_succ]
def deleteEntry (g : G) (n : ℕ) (i : Fin (n+2)) : Orbit g (n+1) → Orbit g n :=
  Quotient.map (fun h j => h (i.succAbove j)) (by
    rintro h k ⟨c,hc⟩
    exact ⟨c,fun j => hc (i.succAbove j)⟩)
omit [Fintype ι] in
lemma deleteEntry_zero (g : G) (n : ℕ) :
    deleteEntry g n 0 = deleteLast g n ∘ orbitTwist g (n+1) := by
  funext q
  induction q using Quotient.inductionOn with | _ h =>
    change Quotient.mk (pathSetoid g n) (fun j => h j.succ) =
      Quotient.mk (pathSetoid g n) (fun j => twist g (n+1) h j.castSucc)
    simp only [twist_castSucc]
omit [Fintype ι] in
lemma deleteEntry_castSucc_twist (g : G) (n : ℕ) (i : Fin (n+1)) :
    deleteEntry g n i.castSucc ∘ orbitTwist g (n+1) =
      orbitTwist g n ∘ deleteEntry g n i.succ := by
  funext q
  induction q using Quotient.inductionOn with | _ h =>
    change Quotient.mk (pathSetoid g n) (fun j => twist g (n+1) h (i.castSucc.succAbove j)) =
      Quotient.mk (pathSetoid g n) (twist g n (fun j => h (i.succ.succAbove j)))
    rw [delete_twist_tuple]
lemma pathVector_deleteEntry (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) (i : Fin (n+2)) :
    (pathVector e g (n+1)).mapDomain (deleteEntry g n i) = pathVector e g n := by
  induction i using Fin.induction with
  | zero =>
    rw [deleteEntry_zero,Finsupp.mapDomain_comp,pathVector_twist,pathVector_deleteLast e he]
  | succ i hi =>
    apply Finsupp.mapDomain_injective (orbitTwist_injective g n)
    rw [← Finsupp.mapDomain_comp,← deleteEntry_castSucc_twist,Finsupp.mapDomain_comp,
      pathVector_twist,hi,pathVector_twist]
end BassTrace.Paths
end
end OAI
end

section
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Detector
section
open scoped BigOperators
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
lemma ι_mul_ι_neg (u v : M) :
    ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
lemma ι_commute_two (u v w : M) :
    Commute (ExteriorAlgebra.ι R u)
      (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) := by
  change _ * _ = _ * _
  calc
    _ = (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) * ExteriorAlgebra.ι R w :=
      (mul_assoc _ _ _).symm
    _ = -(ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w)) := by
      rw [ι_mul_ι_neg u v, neg_mul, mul_assoc]
    _ = ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R u) := by
      rw [ι_mul_ι_neg u w, mul_neg, neg_neg]
    _ = _ := (mul_assoc _ _ _).symm
lemma ι_commute_degree_two (u : M) {b : ExteriorAlgebra R M} (hb : b ∈ ⋀[R]^2 M) :
    Commute (ExteriorAlgebra.ι R u) b := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R 2] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨v, rfl⟩ := hb
    simpa [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      Matrix.vecTail] using ι_commute_two u (v 0) (v 1)
  | zero => exact Commute.zero_right _
  | add b c _ _ hb hc => exact hb.add_right hc
  | smul a b _ hb =>
    show ExteriorAlgebra.ι R u * (a • b) = (a • b) * ExteriorAlgebra.ι R u
    rw [mul_smul_comm, smul_mul_assoc, hb.eq]
lemma gauge_invariance (u v : M) {b : ExteriorAlgebra R M}
    (hb : b ∈ ⋀[R]^2 M) (m : ℕ) :
    ExteriorAlgebra.ι R u *
        (b + ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v)^m =
      ExteriorAlgebra.ι R u * b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ, ← mul_assoc]
    have hcomm := (ι_commute_degree_two u hb).pow_right m
    have hz : ExteriorAlgebra.ι R u * b^m *
        (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
      rw [hcomm.eq, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R u),
        ExteriorAlgebra.ι_sq_zero, zero_mul, mul_zero]
    simp only [mul_assoc] at hz ⊢
    rw [hz, add_zero]
end
open scoped BigOperators
section
variable {I : Type*} [Fintype I]
abbrev CoordinateSpace (I : Type*) := I →₀ ℂ
abbrev CoordinateAlgebra (I : Type*) := ExteriorAlgebra ℂ (CoordinateSpace I)
def coordinate (i : I) : CoordinateSpace I := Finsupp.single i 1
def coordinateVector (a : I → ℂ) : CoordinateSpace I := ∑ i, a i • coordinate i
def rawTwoForm (B : I → I → ℂ) : CoordinateAlgebra I :=
  ∑ i, ∑ j, B i j • (ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinate j))
def twoForm (B : I → I → ℂ) : CoordinateAlgebra I := (2 : ℂ)⁻¹ • rawTwoForm B
lemma rawTwoForm_add (A B : I → I → ℂ) :
    rawTwoForm (fun i j => A i j + B i j) = rawTwoForm A + rawTwoForm B := by
  simp only [rawTwoForm, add_smul, Finset.sum_add_distrib]
lemma rawTwoForm_sub (A B : I → I → ℂ) :
    rawTwoForm (fun i j => A i j - B i j) = rawTwoForm A - rawTwoForm B := by
  simp only [rawTwoForm, sub_smul, Finset.sum_sub_distrib]
lemma rawTwoForm_rank_one (a b : I → ℂ) :
    rawTwoForm (fun i j => a i * b j) =
      ExteriorAlgebra.ι ℂ (coordinateVector a) * ExteriorAlgebra.ι ℂ (coordinateVector b) := by
  simp only [rawTwoForm, coordinateVector, map_sum, map_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
lemma twoForm_add (A B : I → I → ℂ) :
    twoForm (fun i j => A i j + B i j) = twoForm A + twoForm B := by
  simp only [twoForm, rawTwoForm_add, smul_add]
lemma twoForm_decomposable (a b : I → ℂ) :
    twoForm (fun i j => a i * b j - b i * a j) =
      ExteriorAlgebra.ι ℂ (coordinateVector a) * ExteriorAlgebra.ι ℂ (coordinateVector b) := by
  rw [twoForm, rawTwoForm_sub, rawTwoForm_rank_one, rawTwoForm_rank_one,
    ι_mul_ι_neg (coordinateVector b) (coordinateVector a), sub_neg_eq_add]
  module
lemma twoForm_mem (B : I → I → ℂ) : twoForm B ∈ ⋀[ℂ]^2 (CoordinateSpace I) := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  change _ ∈ (ExteriorAlgebra.ι ℂ).range^2
  rw [pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
lemma twoForm_lift_change (B : I → I → ℂ) (r : I → ℂ) :
    twoForm (fun i j => B i j + r j - r i) = twoForm B +
      ExteriorAlgebra.ι ℂ (coordinateVector (fun _ : I => 1)) *
        ExteriorAlgebra.ι ℂ (coordinateVector r) := by
  have he : (fun i j => B i j + r j - r i) =
      (fun i j => B i j + ((1 : ℂ)*r j-r i*1)) := by funext i j; ring
  rw [he, twoForm_add, twoForm_decomposable]
lemma detector_form_lift_independent (B : I → I → ℂ) (r : I → ℂ) (m : ℕ) :
    ExteriorAlgebra.ι ℂ (coordinateVector (fun _ : I => 1)) *
        ((m.factorial : ℂ)⁻¹ • (twoForm (fun i j => B i j + r j - r i))^m) =
      ExteriorAlgebra.ι ℂ (coordinateVector (fun _ : I => 1)) *
        ((m.factorial : ℂ)⁻¹ • (twoForm B)^m) := by
  rw [twoForm_lift_change, mul_smul_comm, mul_smul_comm,
    gauge_invariance _ _ (twoForm_mem B)]
def coordinateMap {J : Type*} (f : I → J) : CoordinateSpace I →ₗ[ℂ] CoordinateSpace J :=
  Finsupp.lmapDomain ℂ ℂ f
omit [Fintype I] in
@[simp] lemma coordinateMap_coordinate {J : Type*} (f : I → J) (i : I) :
    coordinateMap f (coordinate i) = coordinate (f i) := Finsupp.mapDomain_single
lemma coordinateMap_vector {J : Type*} [Fintype J] (f : I ≃ J) (a : I → ℂ) :
    coordinateMap f (coordinateVector a) = coordinateVector (a ∘ f.symm) := by
  simp only [coordinateVector, map_sum, map_smul, coordinateMap_coordinate]
  simpa only [Equiv.symm_apply_apply, Function.comp_def] using
    Equiv.sum_comp f (fun j => a (f.symm j) • coordinate j)
lemma twoForm_map {J : Type*} [Fintype J] (f : I ≃ J) (B : J → J → ℂ) :
    ExteriorAlgebra.map (coordinateMap f) (twoForm (fun i j => B (f i) (f j))) =
      twoForm B := by
  simp only [twoForm, rawTwoForm, map_smul, map_sum, map_mul,
    ExteriorAlgebra.map_apply_ι, coordinateMap_coordinate]
  apply congrArg (fun x : CoordinateAlgebra J => (2 : ℂ)⁻¹ • x)
  calc
    _ = ∑ i : I, ∑ j : J, B (f i) j •
        (ExteriorAlgebra.ι ℂ (coordinate (f i)) * ExteriorAlgebra.ι ℂ (coordinate j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp f (fun j : J => B (f i) j •
        (ExteriorAlgebra.ι ℂ (coordinate (f i)) * ExteriorAlgebra.ι ℂ (coordinate j)))
    _ = _ := Equiv.sum_comp f (fun i : J => ∑ j : J, B i j •
        (ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinate j)))
end
section
abbrev coordinateBasis (n : ℕ) : Module.Basis (Fin n) ℂ (CoordinateSpace (Fin n)) :=
  Finsupp.basisSingleOne
def topIndex (n : ℕ) : Set.powersetCard (Fin n) n :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
lemma topIndex_val (n : ℕ) : (topIndex n).val = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  change i ∈ Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨i, rfl⟩
lemma topIndex_unique (n : ℕ) (s : Set.powersetCard (Fin n) n) : s = topIndex n := by
  apply Subtype.ext
  rw [topIndex_val]
  apply Finset.eq_univ_of_card
  simp only [Fintype.card_fin]
  exact s.property
abbrev topBasis (n : ℕ) := (coordinateBasis n).exteriorPower n
def topVolume (n : ℕ) : ⋀[ℂ]^n (CoordinateSpace (Fin n)) :=
  exteriorPower.ιMulti ℂ n coordinate
lemma topBasis_topIndex (n : ℕ) : topBasis n (topIndex n) = topVolume n := by
  rw [exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, topIndex, Equiv.symm_apply_apply]
  rfl
def topCoefficient (n : ℕ) : (⋀[ℂ]^n (CoordinateSpace (Fin n))) →ₗ[ℂ] ℂ :=
  (topBasis n).coord (topIndex n)
lemma topCoefficient_topVolume (n : ℕ) : topCoefficient n (topVolume n) = 1 := by
  rw [← topBasis_topIndex]
  change (topBasis n).repr (topBasis n (topIndex n)) (topIndex n) = 1
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]
lemma top_scalar (n : ℕ) (x : ⋀[ℂ]^n (CoordinateSpace (Fin n))) :
    x = topCoefficient n x • topVolume n := by
  classical
  have hsum : (∑ s : Set.powersetCard (Fin n) n,
      (topBasis n).repr x s • topBasis n s) =
      (topBasis n).repr x (topIndex n) • topBasis n (topIndex n) := by
    apply Finset.sum_eq_single (topIndex n)
    · intro s _ hs; exact (hs (topIndex_unique n s)).elim
    · simp
  calc
    x = ∑ s, (topBasis n).repr x s • topBasis n s := ((topBasis n).sum_repr x).symm
    _ = _ := hsum
    _ = _ := by rw [topBasis_topIndex]; rfl
lemma homogeneous_mul {I : Type*} {n m : ℕ} {x y : CoordinateAlgebra I}
    (hx : x ∈ ⋀[ℂ]^n (CoordinateSpace I)) (hy : y ∈ ⋀[ℂ]^m (CoordinateSpace I)) :
    x*y ∈ ⋀[ℂ]^(n+m) (CoordinateSpace I) := by
  change _ ∈ (ExteriorAlgebra.ι ℂ).range^(n+m)
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy
lemma homogeneous_pow {I : Type*} {n : ℕ} {x : CoordinateAlgebra I}
    (hx : x ∈ ⋀[ℂ]^n (CoordinateSpace I)) (m : ℕ) :
    x^m ∈ ⋀[ℂ]^(n*m) (CoordinateSpace I) := by
  induction m with
  | zero => simp [ExteriorAlgebra.exteriorPower]
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact homogeneous_mul ih hx
def pfaffian (m : ℕ) (B : Fin (2*m) → Fin (2*m) → ℂ) : ℂ :=
  topCoefficient (2*m) ⟨(m.factorial : ℂ)⁻¹ • (twoForm B)^m,
    Submodule.smul_mem _ _ (homogeneous_pow (twoForm_mem B) m)⟩
lemma topVolume_map_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    exteriorPower.map n (coordinateMap σ) (topVolume n) =
      σ.sign • topVolume n := by
  simp only [topVolume, exteriorPower.map_apply_ιMulti]
  have he : (coordinateMap σ) ∘ coordinate = coordinate ∘ σ := by
    funext i
    exact coordinateMap_coordinate _ _
  rw [he]
  exact (exteriorPower.ιMulti ℂ n).map_perm coordinate σ
lemma topCoefficient_map_perm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ⋀[ℂ]^n (CoordinateSpace (Fin n))) :
    topCoefficient n (exteriorPower.map n (coordinateMap σ) x) =
      σ.sign • topCoefficient n x := by
  conv_lhs => rw [top_scalar n x]
  rw [map_smul, topVolume_map_perm]
  simp only [Units.smul_def, map_zsmul, map_smul, topCoefficient_topVolume, smul_eq_mul]
  ring
end
lemma exteriorMap_coe {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (n : ℕ) (f : M →ₗ[ℂ] N) (x : ⋀[ℂ]^n M) :
    (exteriorPower.map n f x : ExteriorAlgebra ℂ N) =
      ExteriorAlgebra.map f (x : ExteriorAlgebra ℂ M) := by
  have he : (⋀[ℂ]^n N).subtype.comp (exteriorPower.map n f) =
      (ExteriorAlgebra.map f).toLinearMap.comp (⋀[ℂ]^n M).subtype := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, AlgHom.toLinearMap_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun he x
def multiplyVector {I : Type*} (n : ℕ) (v : CoordinateSpace I) :
    (⋀[ℂ]^n (CoordinateSpace I)) →ₗ[ℂ] ⋀[ℂ]^(n+1) (CoordinateSpace I) where
  toFun x := ⟨ExteriorAlgebra.ι ℂ v * x, by
    change _ ∈ (ExteriorAlgebra.ι ℂ).range ^ (n+1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨v, rfl⟩) x.property⟩
  map_add' x y := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' a x := by apply Subtype.ext; exact mul_smul_comm _ _ _
@[simp] lemma multiplyVector_coe {I : Type*} (n : ℕ) (v : CoordinateSpace I)
    (x : ⋀[ℂ]^n (CoordinateSpace I)) :
    (multiplyVector n v x : CoordinateAlgebra I) = ExteriorAlgebra.ι ℂ v * x := rfl
def insertCoordinate {n : ℕ} (i : Fin (n+1)) :
    (⋀[ℂ]^n (CoordinateSpace (Fin n))) →ₗ[ℂ] ⋀[ℂ]^(n+1) (CoordinateSpace (Fin (n+1))) :=
  (multiplyVector n (coordinate i)).comp (exteriorPower.map n (coordinateMap i.succAbove))
lemma insertCoordinate_topVolume {n : ℕ} (i : Fin (n+1)) :
    insertCoordinate i (topVolume n) = (-1 : ℂ)^i.val • topVolume (n+1) := by
  apply Subtype.ext
  simp only [insertCoordinate, LinearMap.comp_apply, multiplyVector_coe,
    exteriorMap_coe, topVolume, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti, Submodule.coe_smul]
  have he : (coordinateMap i.succAbove) ∘ coordinate = fun j => coordinate (i.succAbove j) := by
    funext j
    exact coordinateMap_coordinate _ _
  rw [he]
  have hi : i.insertNth (coordinate i) (fun j => coordinate (i.succAbove j)) = coordinate := by
    exact Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  have hh := (ExteriorAlgebra.ιMulti ℂ (n+1)).neg_one_pow_smul_map_insertNth i
    (coordinate i) (fun j => coordinate (i.succAbove j))
  rw [hi, ← Int.cast_smul_eq_zsmul ℂ] at hh
  simpa only [ExteriorAlgebra.ιMulti_succ_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.vecTail, Function.comp_def, Int.cast_pow, Int.cast_neg, Int.cast_one] using hh.symm
lemma topCoefficient_insertCoordinate {n : ℕ} (i : Fin (n+1))
    (x : ⋀[ℂ]^n (CoordinateSpace (Fin n))) :
    topCoefficient (n+1) (insertCoordinate i x) = (-1 : ℂ)^i.val * topCoefficient n x := by
  conv_lhs => rw [top_scalar n x]
  rw [map_smul, insertCoordinate_topVolume, map_smul, map_smul, topCoefficient_topVolume]
  simp only [smul_eq_mul, one_mul, mul_comm]
def pfaffianForm {I : Type*} [Fintype I] (m : ℕ) (B : I → I → ℂ) :
    ⋀[ℂ]^(2*m) (CoordinateSpace I) :=
  ⟨(m.factorial : ℂ)⁻¹ • (twoForm B)^m,
    Submodule.smul_mem _ _ (homogeneous_pow (twoForm_mem B) m)⟩
def detectorForm {I : Type*} [Fintype I] (m : ℕ) (B : I → I → ℂ) :
    ⋀[ℂ]^(2*m+1) (CoordinateSpace I) :=
  multiplyVector (2*m) (coordinateVector (fun _ => 1)) (pfaffianForm m B)
def detector (m : ℕ) (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) : ℂ :=
  topCoefficient (2*m+1) (detectorForm m B)
lemma detector_lift_independent (m : ℕ)
    (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) (r : Fin (2*m+1) → ℂ) :
    detector m (fun i j => B i j + r j - r i) = detector m B := by
  apply congrArg (topCoefficient (2*m+1))
  apply Subtype.ext
  exact detector_form_lift_independent B r m
lemma pfaffianForm_map {I J : Type*} [Fintype I] [Fintype J] (f : I ≃ J)
    (m : ℕ) (B : J → J → ℂ) :
    exteriorPower.map (2*m) (coordinateMap f) (pfaffianForm m (fun i j => B (f i) (f j))) =
      pfaffianForm m B := by
  apply Subtype.ext
  simp only [exteriorMap_coe, pfaffianForm, map_smul, map_pow, twoForm_map]
lemma detectorForm_map {I J : Type*} [Fintype I] [Fintype J] (f : I ≃ J)
    (m : ℕ) (B : J → J → ℂ) :
    exteriorPower.map (2*m+1) (coordinateMap f) (detectorForm m (fun i j => B (f i) (f j))) =
      detectorForm m B := by
  apply Subtype.ext
  simp only [exteriorMap_coe, detectorForm, multiplyVector_coe, map_mul,
    ExteriorAlgebra.map_apply_ι, coordinateMap_vector, pfaffianForm, map_smul, map_pow, twoForm_map]
  rfl
lemma pfaffian_perm (m : ℕ) (B : Fin (2*m) → Fin (2*m) → ℂ) (σ : Equiv.Perm (Fin (2*m))) :
    pfaffian m (fun i j => B (σ i) (σ j)) = σ.sign • pfaffian m B := by
  have he := congrArg (topCoefficient (2*m)) (pfaffianForm_map σ m B)
  rw [topCoefficient_map_perm] at he
  change σ.sign • pfaffian m (fun i j => B (σ i) (σ j)) = pfaffian m B at he
  rw [← he, smul_smul, Int.units_mul_self, one_smul]
lemma detector_perm (m : ℕ) (B : Fin (2*m+1) → Fin (2*m+1) → ℂ)
    (σ : Equiv.Perm (Fin (2*m+1))) :
    detector m (fun i j => B (σ i) (σ j)) = σ.sign • detector m B := by
  have he := congrArg (topCoefficient (2*m+1)) (detectorForm_map σ m B)
  rw [topCoefficient_map_perm] at he
  change σ.sign • detector m (fun i j => B (σ i) (σ j)) = detector m B at he
  rw [← he, smul_smul, Int.units_mul_self, one_smul]
end BassTrace.Detector
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Detector
open scoped BigOperators
lemma rawTwoForm_map {I J : Type*} [Fintype I] (f : I → J) (B : I → I → ℂ) :
    ExteriorAlgebra.map (coordinateMap f) (rawTwoForm B) =
      ∑ i, ∑ j, B i j • (ExteriorAlgebra.ι ℂ (coordinate (f i)) *
        ExteriorAlgebra.ι ℂ (coordinate (f j))) := by
  simp only [rawTwoForm, map_sum, map_smul, map_mul,
    ExteriorAlgebra.map_apply_ι, coordinateMap_coordinate]
lemma twoForm_row {n : ℕ} (B : Fin (n+1) → Fin (n+1) → ℂ)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (n+1)) :
    twoForm B =
      ExteriorAlgebra.map (coordinateMap i.succAbove)
        (twoForm (fun k l => B (i.succAbove k) (i.succAbove l))) +
      ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinateVector (B i)) := by
  let a (k l : Fin (n+1)) : CoordinateAlgebra (Fin (n+1)) :=
    B k l • (ExteriorAlgebra.ι ℂ (coordinate k) * ExteriorAlgebra.ι ℂ (coordinate l))
  have ha (k l) : a k l = a l k := by
    dsimp only [a]
    rw [hB k l, ι_mul_ι_neg (coordinate k) (coordinate l), neg_smul, smul_neg, neg_neg]
  have hai : a i i = 0 := by simp only [a, ExteriorAlgebra.ι_sq_zero, smul_zero]
  have hsum : (∑ k, ∑ l, a k l) =
      (∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l)) +
        (∑ l, a i l) + (∑ l, a i l) := by
    rw [Fin.sum_univ_succAbove (fun k => ∑ l, a k l) i]
    have he : (∑ k : Fin n, ∑ l, a (i.succAbove k) l) =
        (∑ k : Fin n, a (i.succAbove k) i) +
          ∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l) := by
      simp_rw [Fin.sum_univ_succAbove (fun l => a (i.succAbove _) l) i]
      rw [Finset.sum_add_distrib]
    rw [he]
    have hr : (∑ k : Fin n, a (i.succAbove k) i) = ∑ l, a i l := by
      conv_rhs => rw [Fin.sum_univ_succAbove (a i) i, hai, zero_add]
      exact Finset.sum_congr rfl fun k _ => ha _ _
    rw [hr]
    abel
  have hrow : (∑ l, a i l) =
      ExteriorAlgebra.ι ℂ (coordinate i) * ExteriorAlgebra.ι ℂ (coordinateVector (B i)) := by
    simp only [coordinateVector, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, a]
  simp only [twoForm, map_smul, rawTwoForm_map]
  change (2 : ℂ)⁻¹ • (∑ k, ∑ l, a k l) = _
  rw [hsum, hrow]
  change (2 : ℂ)⁻¹ • (_ + _ + _) = (2 : ℂ)⁻¹ •
    (∑ k : Fin n, ∑ l : Fin n, a (i.succAbove k) (i.succAbove l)) + _
  module
lemma multiplyVector_pfaffian_minor (m : ℕ)
    (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) (hB : ∀ i j, B i j = -B j i)
    (i : Fin (2*m+1)) :
    multiplyVector (2*m) (coordinate i) (pfaffianForm m B) =
      insertCoordinate i (pfaffianForm m (fun k l => B (i.succAbove k) (i.succAbove l))) := by
  apply Subtype.ext
  simp only [multiplyVector_coe, insertCoordinate, LinearMap.comp_apply, exteriorMap_coe,
    pfaffianForm, map_smul, map_pow]
  rw [twoForm_row B hB i, mul_smul_comm, mul_smul_comm]
  congr 1
  apply gauge_invariance
  have h := (exteriorPower.map 2 (coordinateMap i.succAbove)
    (⟨twoForm (fun k l => B (i.succAbove k) (i.succAbove l)), twoForm_mem _⟩ :
      ⋀[ℂ]^2 (CoordinateSpace (Fin (2*m))))).property
  simpa only [exteriorMap_coe] using h
lemma detector_pfaffian_sum (m : ℕ)
    (B : Fin (2*m+1) → Fin (2*m+1) → ℂ) (hB : ∀ i j, B i j = -B j i) :
    detector m B = ∑ i : Fin (2*m+1), (-1 : ℂ)^i.val *
      pfaffian m (fun k l => B (i.succAbove k) (i.succAbove l)) := by
  have he : detectorForm m B = ∑ i : Fin (2*m+1),
      multiplyVector (2*m) (coordinate i) (pfaffianForm m B) := by
    apply Subtype.ext
    simp only [detectorForm, multiplyVector_coe, Submodule.coe_sum, coordinateVector,
      one_smul, map_sum, Finset.sum_mul]
  unfold detector
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [multiplyVector_pfaffian_minor m B hB i, topCoefficient_insertCoordinate]
  rfl
end Detector
namespace Oriented
open scoped BigOperators
variable {Y A : Type*} [AddCommGroup A] [Module ℂ A]
instance {n : ℕ} : CoeFun (AltFunction Y n A) (fun _ => (Fin n → Y) → A) :=
  ⟨AltFunction.toFun⟩
end Oriented
namespace Detector
open scoped BigOperators
lemma scalar_alt_zero {Y : Type*} {n : ℕ} (f : (Fin n → Y) → ℂ)
    (hf : ∀ v (σ : Equiv.Perm (Fin n)), f (v ∘ σ) = σ.sign • f v)
    (v : Fin n → Y) (hv : ¬ Function.Injective v) : f v = 0 := by
  classical
  obtain ⟨i, j, hvij, hij⟩ := Function.not_injective_iff.mp hv
  have he : v ∘ Equiv.swap i j = v := by
    funext k
    by_cases hki : k = i
    · subst k; simp [hvij]
    by_cases hkj : k = j
    · subst k; simp [hvij]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hh := hf v (Equiv.swap i j)
  rw [he, Equiv.Perm.sign_swap hij] at hh
  change f v = (-1 : ℤ) • f v at hh
  have hn : f v = - f v := by simpa only [neg_one_zsmul] using hh
  linear_combination (1 / 2 : ℂ) * hn
def pfaffianAlt {Y : Type*} (m : ℕ) (β : Y → Y → ℂ) :
    Oriented.AltFunction Y (2*m) ℂ where
  toFun v := pfaffian m (fun i j => β (v i) (v j))
  perm v σ := pfaffian_perm m (fun i j => β (v i) (v j)) σ
  zero v hv := scalar_alt_zero (fun w => pfaffian m (fun i j => β (w i) (w j)))
    (fun w σ => pfaffian_perm m (fun i j => β (w i) (w j)) σ) v hv
def detectorAlt {Y : Type*} (m : ℕ) (β : Y → Y → ℂ) :
    Oriented.AltFunction Y (2*m+1) ℂ where
  toFun v := detector m (fun i j => β (v i) (v j))
  perm v σ := detector_perm m (fun i j => β (v i) (v j)) σ
  zero v hv := scalar_alt_zero (fun w => detector m (fun i j => β (w i) (w j)))
    (fun w σ => detector_perm m (fun i j => β (w i) (w j)) σ) v hv
open scoped BigOperators
open Oriented ChainHomotopy
variable {Y : Type*} [LinearOrder Y]
def cocycle (m : ℕ) (β : Y → Y → ℂ) : Degree Y (2*m+1) →ₗ[ℂ] ℂ :=
  (detectorAlt m β).lift
lemma cocycle_wedge (m : ℕ) (β : Y → Y → ℂ) (v : Fin (2*m+1) → Y) :
    cocycle m β (wedge (2*m+1) v) = detector m (fun i j => β (v i) (v j)) :=
  (detectorAlt m β).lift_wedge v
lemma cocycle_eq_coboundary (m : ℕ) (β : Y → Y → ℂ)
    (hβ : ∀ y z, β y z = -β z y) :
    cocycle m β = (pfaffianAlt m β).lift.comp (d (2*m)) := by
  apply linearMap_ext_wedge
  intro v
  rw [cocycle_wedge, detector_pfaffian_sum m _ (fun i j => hβ (v i) (v j))]
  simp only [LinearMap.comp_apply, d_wedge, map_sum, map_smul,
    AltFunction.lift_wedge, smul_eq_mul]
  rfl
lemma cocycle_closed (m : ℕ) (β : Y → Y → ℂ)
    (hβ : ∀ y z, β y z = -β z y) (x : Degree Y (2*m+2)) :
    cocycle m β (d (2*m+1) x) = 0 := by
  rw [cocycle_eq_coboundary m β hβ, LinearMap.comp_apply, d_square, map_zero]
end Detector
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace RelativeExponents
lemma exists_affine_function {L P : Type*} [Group L] [MulAction L P]
    (χ : L → ℝ) (hχ : ∀ a b, χ (a*b) = χ a + χ b)
    (hstab : ∀ (a : L) (p : P), a • p = p → χ a = 0) :
    ∃ B : P → ℝ, ∀ (a : L) (p : P), B (a • p) = B p + χ a := by
  classical
  let q (p : P) : MulAction.orbitRel.Quotient L P := Quotient.mk _ p
  have ht (p : P) : ∃ a : L, a • (q p).out = p := by
    exact Quotient.exact (Quotient.out_eq (q p)).symm
  let t (p : P) : L := (ht p).choose
  have htp (p : P) : t p • (q p).out = p := (ht p).choose_spec
  have hq (a : L) (p : P) : q (a • p) = q p := Quotient.sound ⟨a, rfl⟩
  have h1 : χ 1 = 0 := by have hh := hχ 1 1; simpa using hh
  have hinv (a : L) : χ a⁻¹ = -χ a := by
    have hh := hχ a⁻¹ a
    rw [inv_mul_cancel, h1] at hh
    linarith
  refine ⟨fun p => χ (t p), ?_⟩
  intro a p
  have he : ((t (a • p))⁻¹ * (a * t p)) • (q p).out = (q p).out := by
    rw [mul_smul, mul_smul, htp]
    have hr := htp (a • p)
    rw [hq] at hr
    calc
      _ = (t (a • p))⁻¹ • (t (a • p) • (q p).out) := congrArg _ hr.symm
      _ = _ := inv_smul_smul _ _
  have hz := hstab _ _ he
  rw [hχ, hχ, hinv] at hz
  linarith
variable {G : Type*} [Group G]
abbrev Positions (g : G) :=
  (Multiplicative ℤ × Multiplicative ℤ) × Subgroup.centralizer ({g} : Set G)
lemma centralizer_commutes (g : G) (c : Subgroup.centralizer ({g} : Set G)) :
    Commute g (c : G) :=
  (Subgroup.mem_centralizer_singleton_iff.mp c.property).symm
def positionHom (g : G) : Positions g →* G × G where
  toFun a := (g ^ Multiplicative.toAdd a.1.1 * a.2,
    g ^ Multiplicative.toAdd a.1.2 * a.2)
  map_one' := by simp
  map_mul' a b := by
    apply Prod.ext
    · change g ^ (Multiplicative.toAdd a.1.1 + Multiplicative.toAdd b.1.1) *
          ((a.2 : G) * b.2) = (g ^ Multiplicative.toAdd a.1.1 * a.2) *
          (g ^ Multiplicative.toAdd b.1.1 * b.2)
      rw [zpow_add]
      have hc := (centralizer_commutes g a.2).symm.zpow_right
        (Multiplicative.toAdd b.1.1)
      simp only [mul_assoc]
      rw [← mul_assoc (a.2 : G), hc.eq, mul_assoc]
    · change g ^ (Multiplicative.toAdd a.1.2 + Multiplicative.toAdd b.1.2) *
          ((a.2 : G) * b.2) = (g ^ Multiplicative.toAdd a.1.2 * a.2) *
          (g ^ Multiplicative.toAdd b.1.2 * b.2)
      rw [zpow_add]
      have hc := (centralizer_commutes g a.2).symm.zpow_right
        (Multiplicative.toAdd b.1.2)
      simp only [mul_assoc]
      rw [← mul_assoc (a.2 : G), hc.eq, mul_assoc]
def character (g : G) (a : Positions g) : ℝ :=
  ((Multiplicative.toAdd a.1.2 : ℤ) : ℝ) - ((Multiplicative.toAdd a.1.1 : ℤ) : ℝ)
lemma character_mul (g : G) (a b : Positions g) :
    character g (a*b) = character g a + character g b := by
  change (((Multiplicative.toAdd a.1.2 + Multiplicative.toAdd b.1.2 : ℤ) : ℝ) -
    ((Multiplicative.toAdd a.1.1 + Multiplicative.toAdd b.1.1 : ℤ) : ℝ)) = _
  simp only [character, Int.cast_add]
  ring
theorem exists_beta (g : G) (hg : ¬ IsOfFinOrder g) :
    ∃ β : G → G → ℝ,
      (∀ h k, β k h = -β h k) ∧
      (∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
        β (c*h) (c*k) = β h k) ∧
      (∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r) := by
  let : MulAction (Positions g) (G × G) := MulAction.compHom (G × G) (positionHom g)
  have hstab (a : Positions g) (p : G × G) (h : a • p = p) : character g a = 0 := by
    have hleft := congrArg Prod.fst h
    have hright := congrArg Prod.snd h
    change (g ^ Multiplicative.toAdd a.1.1 * a.2) * p.1 = p.1 at hleft
    change (g ^ Multiplicative.toAdd a.1.2 * a.2) * p.2 = p.2 at hright
    have hl : g ^ Multiplicative.toAdd a.1.1 * a.2 = 1 := by simpa only [mul_eq_right] using hleft
    have hr : g ^ Multiplicative.toAdd a.1.2 * a.2 = 1 := by simpa only [mul_eq_right] using hright
    have he : Multiplicative.toAdd a.1.1 = Multiplicative.toAdd a.1.2 :=
      injective_zpow_iff_not_isOfFinOrder.mpr hg (mul_right_cancel (hl.trans hr.symm))
    simp [character, he]
  obtain ⟨B, hB⟩ := exists_affine_function (character g) (character_mul g) hstab
  have hBc (c : Subgroup.centralizer ({g} : Set G)) (h k : G) :
      B (c*h,c*k) = B (h,k) := by
    have he := hB ((1,1),c) (h,k)
    simpa [positionHom, MulAction.compHom_smul_def, character] using he
  have hBp (r s : ℤ) (h k : G) : B (g^r*h,g^s*k) = B (h,k) + s - r := by
    have he := hB ((Multiplicative.ofAdd r,Multiplicative.ofAdd s),1) (h,k)
    simpa [positionHom, MulAction.compHom_smul_def, character, sub_eq_add_neg, add_assoc] using he
  refine ⟨fun h k => (B (h,k) - B (k,h))/2, ?_, ?_, ?_⟩
  · intro h k; ring
  · intro c h k; dsimp only; rw [hBc, hBc]
  · intro r s h k; dsimp only; rw [hBp, hBp]; ring
end RelativeExponents
namespace Detector
section
open scoped BigOperators
open Oriented ChainHomotopy
variable {G : Type*} [Group G]
def Vertex (g : G) := Quotient (QuotientGroup.rightRel (Subgroup.zpowers g))
def project (g : G) (h : G) : Vertex g := Quotient.mk _ h
def sectionLift (g : G) (y : Vertex g) : G := y.out
lemma project_sectionLift (g : G) (y : Vertex g) :
    project g (sectionLift g y) = y := Quotient.out_eq y
lemma project_eq_iff (g h k : G) :
    project g h = project g k ↔ ∃ r : ℤ, g^r*h = k := by
  constructor
  · intro he
    have hr := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hr
    exact ⟨r, (eq_mul_inv_iff_mul_eq.mp hr)⟩
  · rintro ⟨r, rfl⟩
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp only [mul_inv_cancel_right]
    exact (Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) r
lemma exists_section_power (g h : G) :
    ∃ r : ℤ, g^r*h = sectionLift g (project g h) := by
  apply (project_eq_iff g _ _).mp
  exact (project_sectionLift g _).symm
def centralizerAct (g : G) (c : Subgroup.centralizer ({g} : Set G)) :
    Vertex g → Vertex g := Quotient.lift (fun h => project g (c*h)) (by
  intro h k hhk
  obtain ⟨r, hr⟩ := (project_eq_iff g h k).mp (Quotient.sound hhk)
  apply (project_eq_iff g _ _).mpr
  refine ⟨r, ?_⟩
  have hc := (RelativeExponents.centralizer_commutes g c).zpow_left r
  rw [← mul_assoc, hc.eq, mul_assoc, hr])
@[simp] lemma centralizerAct_project (g : G)
    (c : Subgroup.centralizer ({g} : Set G)) (h : G) :
    centralizerAct g c (project g h) = project g (c*h) := rfl
lemma centralizerAct_one (g : G) (y : Vertex g) :
    centralizerAct g 1 y = y := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g ((1:G)*h) = project g h
    rw [one_mul]
lemma centralizerAct_mul (g : G) (c d : Subgroup.centralizer ({g} : Set G))
    (y : Vertex g) : centralizerAct g (c*d) y =
      centralizerAct g c (centralizerAct g d y) := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g (((c:G)*d)*h) = project g (c*(d*h))
    rw [mul_assoc]
lemma exists_complex_beta (g : G) (hg : ¬ IsOfFinOrder g) :
    ∃ β : G → G → ℂ,
      (∀ h k, β h k = -β k h) ∧
      (∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
        β (c*h) (c*k) = β h k) ∧
      (∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r) := by
  obtain ⟨β, hβ, hc, hl⟩ := RelativeExponents.exists_beta g hg
  refine ⟨fun h k => (β h k : ℂ), ?_, ?_, ?_⟩
  · intro h k
    simpa only [Complex.ofReal_neg] using congrArg Complex.ofReal (hβ k h)
  · intro c h k
    exact congrArg Complex.ofReal (hc c h k)
  · intro r s h k
    simp only [hl, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_intCast]
lemma detector_section (g : G) (β : G → G → ℂ)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (m : ℕ) (h : Fin (2*m+1) → G) :
    detector m (fun i j => β (sectionLift g (project g (h i)))
      (sectionLift g (project g (h j)))) =
      detector m (fun i j => β (h i) (h j)) := by
  choose r hr using fun i => exists_section_power g (h i)
  have hb : (fun i j => β (sectionLift g (project g (h i)))
      (sectionLift g (project g (h j)))) =
      (fun i j => β (h i) (h j) + (r j : ℂ) - (r i : ℂ)) := by
    funext i j
    rw [← hr i, ← hr j, hl]
  rw [hb]
  exact detector_lift_independent m (fun i j => β (h i) (h j)) (fun i => (r i : ℂ))
lemma detector_section_invariant (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
      β (c*h) (c*k) = β h k)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (m : ℕ) (c : Subgroup.centralizer ({g} : Set G)) (v : Fin (2*m+1) → Vertex g) :
    detector m (fun i j => β (sectionLift g (centralizerAct g c (v i)))
      (sectionLift g (centralizerAct g c (v j)))) =
      detector m (fun i j => β (sectionLift g (v i)) (sectionLift g (v j))) := by
  have hp (i) : centralizerAct g c (v i) =
      project g (c*sectionLift g (v i)) := by
    rw [← centralizerAct_project, project_sectionLift]
  simp only [hp]
  rw [detector_section g β hl m (fun i => c*sectionLift g (v i))]
  simp only [hc]
end
section
open Oriented ChainHomotopy
variable {G : Type*} [Group G]
def cosetCocycle (g : G) (m : ℕ) (β : G → G → ℂ) :
    Degree (Vertex g) (2*m+1) →ₗ[ℂ] ℂ := by
  classical
  letI : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  exact cocycle m (fun y z => β (sectionLift g y) (sectionLift g z))
lemma cosetCocycle_wedge (g : G) (m : ℕ) (β : G → G → ℂ)
    (v : Fin (2*m+1) → Vertex g) :
    cosetCocycle g m β (wedge (2*m+1) v) =
      detector m (fun i j => β (sectionLift g (v i)) (sectionLift g (v j))) := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  unfold cosetCocycle
  exact cocycle_wedge _ _ _
lemma cosetCocycle_lifts (g : G) (m : ℕ) (β : G → G → ℂ)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (h : Fin (2*m+1) → G) :
    cosetCocycle g m β (wedge (2*m+1) (project g ∘ h)) =
      detector m (fun i j => β (h i) (h j)) := by
  rw [cosetCocycle_wedge]
  exact detector_section g β hl m h
lemma cosetCocycle_closed (g : G) (m : ℕ) (β : G → G → ℂ)
    (hβ : ∀ y z, β y z = -β z y)
    (x : Degree (Vertex g) (2*m+2)) :
    cosetCocycle g m β (d (2*m+1) x) = 0 := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  unfold cosetCocycle
  exact cocycle_closed m _ (fun y z => hβ _ _) x
lemma cosetCocycle_invariant (g : G) (m : ℕ) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k,
      β (c*h) (c*k) = β h k)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k + s - r)
    (c : Subgroup.centralizer ({g} : Set G))
    (x : Degree (Vertex g) (2*m+1)) :
    cosetCocycle g m β (relabel (2*m+1) (centralizerAct g c) x) =
      cosetCocycle g m β x := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  have he : (cosetCocycle g m β).comp (relabel (2*m+1) (centralizerAct g c)) =
      cosetCocycle g m β := by
    apply linearMap_ext_wedge
    intro v
    simp only [LinearMap.comp_apply, relabel_wedge, cosetCocycle_wedge,
      Function.comp_apply]
    exact detector_section_invariant g β hc hl m c v
  exact LinearMap.congr_fun he x
end
open scoped BigOperators
lemma square_decomposable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u v : M) :
    (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) *
      (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R v), ι_mul_ι_neg v u,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul, zero_mul, neg_zero]
lemma nilpotent_binomial {A : Type*} [Ring A] (b c : A) (hc : Commute c b)
    (hz : c*c = 0) (m : ℕ) :
    (b+c)^(m+1) = b^(m+1) + (m+1) • (c*b^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlast : c*b^m*c = 0 := by
      rw [(hc.pow_right m).eq, mul_assoc, hz, mul_zero]
    calc
      (b+c)^(m+1+1) = (b^(m+1)+(m+1) • (c*b^m)) * (b+c) := by
        rw [pow_succ, ih]
      _ = b^(m+1+1) + c*b^(m+1) + (m+1) • (c*b^(m+1)) := by
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, hlast,
          nsmul_zero, add_zero, ← pow_succ, (hc.pow_right (m+1)).eq.symm]
        simp only [mul_assoc, ← pow_succ]
      _ = b^(m+1+1) + (m+1+1) • (c*b^(m+1)) := by
        simp only [add_nsmul, one_nsmul]
        abel
lemma factorial_cancel (m : ℕ) :
    ((m+1).factorial : ℂ)⁻¹ * (m+1 : ℂ) = (m.factorial : ℂ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
  field_simp
lemma normalized_decomposable_update {I : Type*} (b : CoordinateAlgebra I)
    (hb : b ∈ ⋀[ℂ]^2 (CoordinateSpace I)) (u v : CoordinateSpace I) (m : ℕ) :
    ((m+1).factorial : ℂ)⁻¹ • (b+ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v)^(m+1) =
      ((m+1).factorial : ℂ)⁻¹ • b^(m+1) +
        (m.factorial : ℂ)⁻¹ • (ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v*b^m) := by
  have hc : Commute (ExteriorAlgebra.ι ℂ u*ExteriorAlgebra.ι ℂ v) b :=
    (ι_commute_degree_two u hb).mul_left (ι_commute_degree_two v hb)
  rw [nilpotent_binomial _ _ hc (square_decomposable u v), smul_add,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [factorial_cancel]
lemma coordinateVector_minor {n : ℕ} (i : Fin (n+1)) :
    coordinateVector (fun _ : Fin (n+1) => (1 : ℂ)) = coordinate i +
      coordinateMap i.succAbove (coordinateVector (fun _ : Fin n => (1 : ℂ))) := by
  simp only [coordinateVector, one_smul, map_sum, coordinateMap_coordinate]
  exact Fin.sum_univ_succAbove coordinate i
lemma coordinateVector_indicator {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    coordinateVector (fun j => if j = i then (1 : ℂ) else 0) = coordinate i := by
  simp [coordinateVector, ite_smul]
lemma pfaffianForm_lift_basis (m : ℕ)
    (B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ)
    (hB : ∀ k l, B k l = -B l k) (i : Fin (2*m+1+1)) :
    pfaffianForm (m+1) (fun k l => B k l + (if l = i then 1 else 0) -
      (if k = i then 1 else 0)) =
      pfaffianForm (m+1) B - insertCoordinate i
        (detectorForm m (fun k l => B (i.succAbove k) (i.succAbove l))) := by
  classical
  apply Subtype.ext
  let b := twoForm (fun k l => B (i.succAbove k) (i.succAbove l))
  let u := coordinateVector (fun _ : Fin (2*m+1+1) => (1 : ℂ))
  let u' := coordinateVector (fun _ : Fin (2*m+1) => (1 : ℂ))
  have hm : ExteriorAlgebra.map (coordinateMap i.succAbove) b ∈
      ⋀[ℂ]^2 (CoordinateSpace (Fin (2*m+1+1))) := by
    have h := (exteriorPower.map 2 (coordinateMap i.succAbove)
      (⟨b, twoForm_mem _⟩ : ⋀[ℂ]^2 (CoordinateSpace (Fin (2*m+1))))).property
    simpa only [exteriorMap_coe] using h
  have hc : ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ (coordinate i) =
      -(ExteriorAlgebra.ι ℂ (coordinate i) *
        ExteriorAlgebra.ι ℂ (coordinateMap i.succAbove u')) := by
    rw [ι_mul_ι_neg, show u = coordinate i + coordinateMap i.succAbove u' from
      coordinateVector_minor i, map_add, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add]
  have hcorr : ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ (coordinate i) * (twoForm B)^m =
      -(ExteriorAlgebra.ι ℂ (coordinate i) *
        (ExteriorAlgebra.ι ℂ (coordinateMap i.succAbove u') *
          (ExteriorAlgebra.map (coordinateMap i.succAbove) b)^m)) := by
    rw [mul_assoc, twoForm_row B hB i, gauge_invariance _ _ hm,
      ← mul_assoc, hc, neg_mul, mul_assoc]
  simp only [pfaffianForm, Submodule.coe_sub, insertCoordinate, LinearMap.comp_apply,
    multiplyVector_coe, exteriorMap_coe, detectorForm, map_mul, map_smul, map_pow,
    ExteriorAlgebra.map_apply_ι]
  rw [twoForm_lift_change B (fun k => if k = i then 1 else 0), coordinateVector_indicator,
    normalized_decomposable_update _ (twoForm_mem B)]
  change _ + (m.factorial : ℂ)⁻¹ •
      (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ (coordinate i) * (twoForm B)^m) = _
  rw [hcorr, smul_neg, sub_eq_add_neg]
  congr 1
  rw [mul_smul_comm, mul_smul_comm]
lemma pfaffian_lift_basis (m : ℕ)
    (B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ)
    (hB : ∀ k l, B k l = -B l k) (i : Fin (2*m+1+1)) :
    pfaffian (m+1) (fun k l => B k l + (if l = i then 1 else 0) -
      (if k = i then 1 else 0)) =
      pfaffian (m+1) B - (-1 : ℂ)^i.val *
        detector m (fun k l => B (i.succAbove k) (i.succAbove l)) := by
  have he := congrArg (topCoefficient (2*(m+1))) (pfaffianForm_lift_basis m B hB i)
  rw [map_sub] at he
  change pfaffian (m+1) _ = pfaffian (m+1) B -
    topCoefficient (2*m+1+1) (insertCoordinate i
      (detectorForm m (fun k l => B (i.succAbove k) (i.succAbove l)))) at he
  rw [topCoefficient_insertCoordinate] at he
  exact he
end Detector
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace Detector
open scoped BigOperators
variable {G : Type*} [Group G]
def twistedRotation (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin (n+1)) : G :=
  g ^ (if i = Fin.last n then (1 : ℤ) else 0) * h (finRotate (n+1) i)
lemma finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n+1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt
lemma twistedRotation_castSucc (g : G) (n : ℕ) (h : Fin (n+1) → G) (i : Fin n) :
    twistedRotation g n h i.castSucc = h i.succ := by
  simp [twistedRotation, Fin.castSucc_ne_last]
lemma twistedRotation_last (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    twistedRotation g n h (Fin.last n) = g*h 0 := by
  simp [twistedRotation]
lemma complex_sign_odd (m : ℕ) : (-1 : ℂ)^(2*m+1) = -1 := by
  rw [pow_add, pow_mul]
  norm_num
lemma rotation_pfaffian (m : ℕ) (B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ) :
    pfaffian (m+1) (fun i j => B (finRotate _ i) (finRotate _ j)) =
      -pfaffian (m+1) B := by
  refine (pfaffian_perm (m+1) B (finRotate (2*m+1+1))).trans ?_
  change Equiv.Perm.sign (finRotate (2*m+1+1)) • pfaffian (m+1) B = _
  rw [sign_finRotate]
  have he : 2*m+1+1-1 = 2*m+1 := by omega
  rw [he, pow_add, pow_mul]
  norm_num [Units.smul_def]
lemma twisted_pfaffian (g : G) (β : G → G → ℂ)
    (hβ : ∀ x y, β x y = -β y x)
    (hlift : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y + s - r)
    (m : ℕ) (h : Fin (2*m+1+1) → G) :
    pfaffian (m+1) (fun i j => β (twistedRotation g (2*m+1) h i)
        (twistedRotation g (2*m+1) h j)) =
      -pfaffian (m+1) (fun i j => β (h i) (h j)) +
        detector m (fun i j => β (h i.succ) (h j.succ)) := by
  classical
  let B : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ :=
    fun i j => β (h (finRotate _ i)) (h (finRotate _ j))
  have he : (fun i j => β (twistedRotation g (2*m+1) h i)
      (twistedRotation g (2*m+1) h j)) =
      (fun i j => B i j + (if j = Fin.last (2*m+1) then 1 else 0) -
        (if i = Fin.last (2*m+1) then 1 else 0)) := by
    funext i j
    simp only [twistedRotation, hlift, B, Int.cast_ite, Int.cast_one, Int.cast_zero]
  change pfaffian (m+1) ((fun i j => β (twistedRotation g (2*m+1) h i)
    (twistedRotation g (2*m+1) h j)) : Fin (2*m+1+1) → Fin (2*m+1+1) → ℂ) = _
  rw [he]
  refine (pfaffian_lift_basis m B (fun i j => hβ _ _) (Fin.last (2*m+1))).trans ?_
  have hm : (fun i j => B ((Fin.last (2*m+1)).succAbove i)
      ((Fin.last (2*m+1)).succAbove j)) = (fun i j => β (h i.succ) (h j.succ)) := by
    simp only [B, Fin.succAbove_last, finRotate_castSucc]
  rw [hm, Fin.val_last, complex_sign_odd, neg_one_mul, sub_neg_eq_add]
  exact congrArg (fun z => z + _) (rotation_pfaffian m (fun i j => β (h i) (h j)))
end Detector
namespace Paths
open scoped BigOperators
def weightedSum {A : Type*} (v : A →₀ ℂ) (f : A → ℂ) : ℂ :=
  v.sum fun a z => z*f a
lemma weightedSum_congr {A : Type*} (v : A →₀ ℂ) {f g : A → ℂ}
    (h : ∀ a, f a = g a) : weightedSum v f = weightedSum v g := by
  exact congrArg (weightedSum v) (funext h)
lemma weightedSum_add {A : Type*} (v : A →₀ ℂ) (f g : A → ℂ) :
    weightedSum v (fun a => f a+g a) = weightedSum v f+weightedSum v g := by
  simp only [weightedSum,Finsupp.sum,mul_add,Finset.sum_add_distrib]
lemma weightedSum_neg {A : Type*} (v : A →₀ ℂ) (f : A → ℂ) :
    weightedSum v (fun a => -f a) = -weightedSum v f := by
  simp only [weightedSum,Finsupp.sum,mul_neg,Finset.sum_neg_distrib]
lemma weightedSum_sum {A I : Type*} (v : A →₀ ℂ) (s : Finset I) (f : I → A → ℂ) :
    weightedSum v (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, weightedSum v (f i) := by
  simp only [weightedSum,Finsupp.sum,Finset.mul_sum]
  rw [Finset.sum_comm]
lemma weightedSum_const_mul {A : Type*} (v : A →₀ ℂ) (c : ℂ) (f : A → ℂ) :
    weightedSum v (fun a => c*f a) = c*weightedSum v f := by
  simp only [weightedSum,Finsupp.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring
lemma weightedSum_mapDomain {A B : Type*} (v : A →₀ ℂ) (f : A → B) (p : B → ℂ) :
    weightedSum (v.mapDomain f) p = weightedSum v (p ∘ f) := by
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
variable {G ι : Type*} [Group G] [Fintype ι]
lemma weightedSum_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (p : Orbit g n → ℂ) :
    weightedSum (pathVector e g n) (p ∘ orbitTwist g n) = weightedSum (pathVector e g n) p := by
  rw [← weightedSum_mapDomain,pathVector_twist]
lemma weightedSum_deleteEntry (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) (i : Fin (n+2)) (p : Orbit g n → ℂ) :
    weightedSum (pathVector e g (n+1)) (p ∘ deleteEntry g n i) =
      weightedSum (pathVector e g n) p := by
  rw [← weightedSum_mapDomain,pathVector_deleteEntry e he]
end Paths
namespace Detector
open scoped BigOperators
open BassTrace.Paths
section
variable {G : Type*} [Group G]
lemma twist_eq_twistedRotation (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    twist g n h = twistedRotation g n h := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [twist_last,twistedRotation_last]
  | cast i => simp only [twist_castSucc,twistedRotation_castSucc]
variable (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k, β (c*h) (c*k) = β h k)
def orbitPfaffian (m : ℕ) : Orbit g (2*m+1) → ℂ :=
  Quotient.lift (fun h => pfaffian (m+1) (fun i j => β (h i) (h j))) (by
    rintro h k ⟨c,hh⟩
    have hk : k = fun i => c*h i := funext fun i => (hh i).symm
    rw [hk]
    simp only [hc])
def orbitDetector (m : ℕ) : Orbit g (2*m) → ℂ :=
  Quotient.lift (fun h => detector m (fun i j => β (h i) (h j))) (by
    rintro h k ⟨c,hh⟩
    have hk : k = fun i => c*h i := funext fun i => (hh i).symm
    rw [hk]
    simp only [hc])
lemma orbitPfaffian_twist (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r)
    (m : ℕ) (q : Orbit g (2*m+1)) :
    orbitPfaffian g β hc m (orbitTwist g (2*m+1) q) =
      -orbitPfaffian g β hc m q +
        orbitDetector g β hc m (deleteEntry g (2*m) 0 q) := by
  induction q using Quotient.inductionOn with | _ h =>
    change pfaffian (m+1) (fun i j => β (twist g (2*m+1) h i) (twist g (2*m+1) h j)) = _
    rw [twist_eq_twistedRotation,twisted_pfaffian g β hβ hl]
    rfl
variable {ι : Type*} [Fintype ι]
def pfaffianSum (e : GroupMatrix (G := G) (ι := ι)) : ℕ → ℂ
  | 0 => totalWeight e g 0
  | m+1 => weightedSum (pathVector e g (2*m+1)) (orbitPfaffian g β hc m)
def detectorSum (e : GroupMatrix (G := G) (ι := ι)) (m : ℕ) : ℂ :=
  weightedSum (pathVector e g (2*m)) (orbitDetector g β hc m)
lemma pfaffianSum_twist (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    2*pfaffianSum g β hc e (m+1) = detectorSum g β hc e m := by
  have ht := weightedSum_twist e g (2*m+1) (orbitPfaffian g β hc m)
  have hv : weightedSum (pathVector e g (2*m+1))
      ((orbitPfaffian g β hc m) ∘ orbitTwist g (2*m+1)) =
      -pfaffianSum g β hc e (m+1) + detectorSum g β hc e m := by
    simp only [Function.comp_def]
    rw [weightedSum_congr _ (fun q => orbitPfaffian_twist g β hc hβ hl m q),
      weightedSum_add,weightedSum_neg]
    change -pfaffianSum g β hc e (m+1) + weightedSum _
      (orbitDetector g β hc m ∘ deleteEntry g (2*m) 0) = _
    rw [weightedSum_deleteEntry e he]
    rfl
  change _ = pfaffianSum g β hc e (m+1) at ht
  rw [ht] at hv
  linear_combination hv
end
lemma pfaffian_zero (B : Fin (2*0) → Fin (2*0) → ℂ) : pfaffian 0 B = 1 := by
  have ht : (⟨((0 : ℕ).factorial : ℂ)⁻¹ • (twoForm B)^0,
      Submodule.smul_mem _ _ (homogeneous_pow (twoForm_mem B) 0)⟩ :
      ⋀[ℂ]^(2*0) (CoordinateSpace (Fin (2*0)))) = topVolume 0 := by
    apply Subtype.ext
    simp [topVolume]
  exact (congrArg (topCoefficient 0) ht).trans (topCoefficient_topVolume 0)
lemma detector_zero (B : Fin (2*0+1) → Fin (2*0+1) → ℂ)
    (hB : ∀ i j, B i j = -B j i) : detector 0 B = 1 := by
  rw [detector_pfaffian_sum 0 B hB]
  simp [pfaffian_zero]
lemma alternating_sum_odd (m : ℕ) : ∑ i : Fin (2*m+1), (-1:ℂ)^i.val = 1 := by
  induction m with
  | zero => simp
  | succ m hm =>
    change (∑ i : Fin (2*m+1+1+1), (-1:ℂ)^i.val) = 1
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,hm,pow_succ]
    ring
variable {G : Type*} [Group G] (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k, β (c*h) (c*k) = β h k)
lemma orbitDetector_zero (hβ : ∀ x y, β x y = -β y x) (q : Orbit g 0) :
    orbitDetector g β hc 0 q = 1 := by
  induction q using Quotient.inductionOn with | _ h =>
    exact detector_zero _ (fun i j => hβ _ _)
lemma orbitDetector_succ (hβ : ∀ x y, β x y = -β y x) (m : ℕ)
    (q : Orbit g (2*(m+1))) : orbitDetector g β hc (m+1) q =
      ∑ i : Fin (2*(m+1)+1), (-1:ℂ)^i.val *
        orbitPfaffian g β hc m (deleteEntry g (2*m+1) i q) := by
  induction q using Quotient.inductionOn with | _ h =>
    exact detector_pfaffian_sum (m+1) _ (fun i j => hβ _ _)
variable {ι : Type*} [Fintype ι]
lemma detectorSum_eq_pfaffianSum (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x) (m : ℕ) :
    detectorSum g β hc e m = pfaffianSum g β hc e m := by
  cases m with
  | zero =>
    unfold detectorSum
    rw [weightedSum_congr _ (orbitDetector_zero g β hc hβ)]
    simp only [weightedSum,mul_one,pfaffianSum,totalWeight]
  | succ m =>
    unfold detectorSum
    rw [weightedSum_congr _ (orbitDetector_succ g β hc hβ m),weightedSum_sum]
    simp only [weightedSum_const_mul]
    have hv (i : Fin (2*(m+1)+1)) : weightedSum (pathVector e g (2*(m+1)))
        (fun q => orbitPfaffian g β hc m (deleteEntry g (2*m+1) i q)) =
        pfaffianSum g β hc e (m+1) := by
      exact weightedSum_deleteEntry e he g (2*m+1) i (orbitPfaffian g β hc m)
    simp_rw [hv]
    rw [← Finset.sum_mul,alternating_sum_odd,one_mul]
lemma pfaffianSum_recurrence (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    2*pfaffianSum g β hc e (m+1) = pfaffianSum g β hc e m := by
  rw [pfaffianSum_twist g β hc e he hβ hl,detectorSum_eq_pfaffianSum g β hc e he hβ]
lemma pfaffianSum_value (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    pfaffianSum g β hc e m = (2:ℂ)⁻¹^m*totalWeight e g 0 := by
  induction m with
  | zero => simp [pfaffianSum]
  | succ m hm =>
    have hr := pfaffianSum_recurrence g β hc e he hβ hl m
    rw [hm] at hr
    rw [pow_succ]
    linear_combination (1/2:ℂ)*hr
lemma detectorSum_value (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ x y, β x y = -β y x)
    (hl : ∀ (r s : ℤ) x y, β (g^r*x) (g^s*y) = β x y+s-r) (m : ℕ) :
    detectorSum g β hc e m = (2:ℂ)⁻¹^m*totalWeight e g 0 := by
  rw [detectorSum_eq_pfaffianSum g β hc e he hβ,pfaffianSum_value g β hc e he hβ hl]
end Detector
end BassTrace
end
end OAI
end

section
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.PathChains
section
open scoped BigOperators
open Oriented ChainHomotopy Paths Detector
variable {G : Type*} [Group G]
def relations (g : G) (n : ℕ) : Submodule ℂ (Degree (Vertex g) n) :=
  Submodule.span ℂ (Set.range fun p : Subgroup.centralizer ({g} : Set G) ×
    Degree (Vertex g) n => relabel n (centralizerAct g p.1) p.2-p.2)
abbrev Coinvariant (g : G) (n : ℕ) := Degree (Vertex g) n ⧸ relations g n
def quotientMap (g : G) (n : ℕ) : Degree (Vertex g) n →ₗ[ℂ] Coinvariant g n :=
  (relations g n).mkQ
lemma quotientMap_invariant (g : G) (n : ℕ)
    (c : Subgroup.centralizer ({g} : Set G)) (x : Degree (Vertex g) n) :
    quotientMap g n (relabel n (centralizerAct g c) x) = quotientMap g n x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨(c,x),rfl⟩)
lemma d_relations (g : G) (n : ℕ) {x : Degree (Vertex g) (n+1)}
    (hx : x ∈ relations g (n+1)) : d n x ∈ relations g n := by
  classical
  let : LinearOrder (Vertex g) := linearOrderOfSTO WellOrderingRel
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨c,y⟩,rfl⟩ := hx
    rw [map_sub,d_relabel]
    exact Submodule.subset_span ⟨(c,d n y),rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
def quotientD (g : G) (n : ℕ) : Coinvariant g (n+1) →ₗ[ℂ] Coinvariant g n :=
  (relations g (n+1)).liftQ ((quotientMap g n).comp (d n)) (by
    intro x hx
    change quotientMap g n (d n x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (d_relations g n hx))
@[simp] lemma quotientD_mk (g : G) (n : ℕ) (x : Degree (Vertex g) (n+1)) :
    quotientD g n (quotientMap g (n+1) x) = quotientMap g n (d n x) := rfl
def pathProjection (g : G) (n : ℕ) : Orbit g n → Coinvariant g (n+1) :=
  Quotient.lift (fun h => quotientMap g (n+1) (wedge (n+1) (project g ∘ h))) (by
    intro h k hhk
    obtain ⟨c,hc⟩ := hhk
    have he : k = fun i => (c:G)*h i := funext fun i => (hc i).symm
    rw [he]
    simpa only [relabel_wedge, Function.comp_def, centralizerAct_project] using
      (quotientMap_invariant g (n+1) c (wedge (n+1) (project g ∘ h))).symm)
@[simp] lemma pathProjection_mk (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    pathProjection g n (Quotient.mk _ h) =
      quotientMap g (n+1) (wedge (n+1) (project g ∘ h)) := rfl
lemma projected_twist (g : G) (n : ℕ) (h : Fin (n+1) → G) :
    project g ∘ twist g n h = (project g ∘ h) ∘ finRotate (n+1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply,twist_last,finRotate_last]
    apply (project_eq_iff g _ _).mpr
    exact ⟨-1,by simp [← mul_assoc]⟩
  · simp only [Function.comp_apply,twist_castSucc,rotate_castSucc]
lemma pathProjection_twist (g : G) (n : ℕ) (q : Orbit g n) :
    pathProjection g n (orbitTwist g n q) = (-1:ℂ)^n • pathProjection g n q := by
  induction q using Quotient.inductionOn with | _ h =>
    change quotientMap g (n+1) (wedge (n+1) (project g ∘ twist g n h)) = _
    rw [projected_twist,wedge_perm]
    simp [sign_finRotate,Units.smul_def,← Int.cast_smul_eq_zsmul ℂ]
variable {ι : Type*} [Fintype ι]
def pathChain (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    Coinvariant g (n+1) :=
  Finsupp.linearCombination ℂ (pathProjection g n) (pathVector e g n)
lemma pathChain_twist (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    pathChain e g n = (-1:ℂ)^n • pathChain e g n := by
  have hv := congrArg (Finsupp.linearCombination ℂ (pathProjection g n))
    (pathVector_twist e g n)
  rw [Finsupp.linearCombination_apply,Finsupp.sum_mapDomain_index] at hv
  swap
  · intro q; simp
  swap
  · intro q a b; exact add_smul a b _
  simp only [pathProjection_twist] at hv
  simp_rw [smul_comm _ ((-1:ℂ)^n)] at hv
  have hh : (pathVector e g n).sum (fun a b =>
      (-1:ℂ)^n • (b • pathProjection g n a)) = (-1:ℂ)^n • pathChain e g n := by
    simp only [pathChain,Finsupp.linearCombination_apply,Finsupp.sum,Finset.smul_sum]
  rw [hh] at hv
  exact hv.symm
lemma pathChain_odd (e : GroupMatrix (G := G) (ι := ι)) (g : G) (m : ℕ) :
    pathChain e g (2*m+1) = 0 := by
  have ht := pathChain_twist e g (2*m+1)
  rw [complex_sign_odd m,neg_one_smul] at ht
  have hz : (2:ℂ) • pathChain e g (2*m+1) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp ht
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
end
open scoped BigOperators
open Oriented ChainHomotopy Paths Detector
variable {G : Type*} [Group G]
lemma pathProjection_boundary (g : G) (n : ℕ) (q : Orbit g (n+1)) :
    quotientD g (n+1) (pathProjection g (n+1) q) =
      ∑ i : Fin (n+2), (-1:ℂ)^i.val • pathProjection g n (deleteEntry g n i q) := by
  induction q using Quotient.inductionOn with | _ h =>
    change quotientMap g (n+1) (d (n+1) (wedge (n+2) (project g ∘ h))) = _
    rw [d_wedge,map_sum]
    simp only [map_smul]
    rfl
variable {ι : Type*} [Fintype ι]
lemma pathChain_boundary (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (n : ℕ) : quotientD g (n+1) (pathChain e g (n+1)) =
      ∑ i : Fin (n+2), (-1:ℂ)^i.val • pathChain e g n := by
  classical
  unfold pathChain
  rw [LinearMap.map_finsupp_linearCombination]
  simp only [Function.comp_apply,pathProjection_boundary,Finsupp.linearCombination_apply,Finsupp.sum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [smul_comm _ ((-1:ℂ)^i.val)]
  have heq : (Finsupp.linearCombination ℂ ((pathProjection g n) ∘ deleteEntry g n i))
      (pathVector e g (n+1)) = (Finsupp.linearCombination ℂ (pathProjection g n))
      (pathVector e g n) := by
    rw [← Finsupp.linearCombination_mapDomain, pathVector_deleteEntry e he]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply] at heq
  simpa only [Finset.smul_sum] using congrArg (fun x => (-1:ℂ)^i.val • x) heq
theorem pathChain_even_cycle (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (g : G) (m : ℕ) : quotientD g (2*m+2) (pathChain e g (2*(m+1))) = 0 := by
  change quotientD g ((2*m+1)+1) (pathChain e g ((2*m+1)+1)) = 0
  rw [pathChain_boundary e he]
  simp only [pathChain_odd,smul_zero,Finset.sum_const_zero]
variable (g : G) (β : G → G → ℂ)
    (hc : ∀ (c : Subgroup.centralizer ({g} : Set G)) h k, β (c*h) (c*k) = β h k)
    (hl : ∀ (r s : ℤ) h k, β (g^r*h) (g^s*k) = β h k+s-r)
def quotientCocycle (m : ℕ) : Coinvariant g (2*m+1) →ₗ[ℂ] ℂ :=
  (relations g (2*m+1)).liftQ (cosetCocycle g m β) (by
    intro x hx
    change cosetCocycle g m β x = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨c,y⟩,rfl⟩ := hx
      rw [map_sub,cosetCocycle_invariant g m β hc hl,sub_self]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | smul a x _ hx => rw [map_smul,hx,smul_zero])
lemma quotientCocycle_pathProjection (m : ℕ) (q : Orbit g (2*m)) :
    quotientCocycle g β hc hl m (pathProjection g (2*m) q) = orbitDetector g β hc m q := by
  induction q using Quotient.inductionOn with | _ h =>
    exact cosetCocycle_lifts g m β hl h
lemma quotientCocycle_pairing (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (hβ : ∀ h k, β h k = -β k h) (m : ℕ) :
    quotientCocycle g β hc hl m (pathChain e g (2*m)) =
      (2:ℂ)⁻¹^m*totalWeight e g 0 := by
  unfold pathChain
  rw [LinearMap.map_finsupp_linearCombination]
  simp only [Function.comp_apply,quotientCocycle_pathProjection,Finsupp.linearCombination_apply,smul_eq_mul]
  exact detectorSum_value g β hc e he hβ hl m
end BassTrace.PathChains
end
end OAI
end

section
namespace OAI
noncomputable section
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
namespace BassTrace.Detector
section
variable {G : Type*} [Group G]
lemma SubtypeCentralizer_commutes (g : G) (c : Subgroup.centralizer ({g} : Set G)) :
    Commute g (c : G) := (Subgroup.mem_centralizer_singleton_iff.mp c.property).symm
abbrev Centralizer (g : G) := Subgroup.centralizer ({g} : Set G)
def generator (g : G) : Centralizer g :=
  ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
@[simp] lemma generator_coe (g : G) : (generator g : G) = g := rfl
lemma generator_commutes (g : G) (c : Centralizer g) : Commute (generator g) c := by
  apply Subtype.ext
  exact (SubtypeCentralizer_commutes g c).eq
def cyclic (g : G) : Subgroup (Centralizer g) := Subgroup.zpowers (generator g)
instance cyclic_normal (g : G) : (cyclic g).Normal where
  conj_mem a ha c := by
    obtain ⟨r,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hc := (generator_commutes g c).zpow_left r
    rw [← hc.eq,mul_inv_cancel_right]
    exact (Subgroup.zpowers (generator g)).zpow_mem (Subgroup.mem_zpowers _) r
abbrev ActingGroup (g : G) := Centralizer g ⧸ cyclic g
def centralizerPerm (g : G) : Centralizer g →* Equiv.Perm (Vertex g) where
  toFun c := {
    toFun := centralizerAct g c
    invFun := centralizerAct g c⁻¹
    left_inv y := by rw [← centralizerAct_mul,inv_mul_cancel,centralizerAct_one]
    right_inv y := by rw [← centralizerAct_mul,mul_inv_cancel,centralizerAct_one] }
  map_one' := Equiv.ext (centralizerAct_one g)
  map_mul' c d := Equiv.ext (centralizerAct_mul g c d)
lemma cyclic_le_ker (g : G) : cyclic g ≤ (centralizerPerm g).ker := by
  rintro c hc
  obtain ⟨r,rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  apply Equiv.ext
  intro y
  induction y using Quotient.inductionOn with | _ h =>
    change project g (g^r*h) = project g h
    apply (project_eq_iff g _ _).mpr
    refine ⟨-r, ?_⟩
    simp [← mul_assoc]
def quotientPerm (g : G) : ActingGroup g →* Equiv.Perm (Vertex g) :=
  QuotientGroup.lift (cyclic g) (centralizerPerm g) (cyclic_le_ker g)
instance vertexAction (g : G) : MulAction (ActingGroup g) (Vertex g) :=
  MulAction.compHom (Vertex g) (quotientPerm g)
@[simp] lemma quotient_smul_project (g : G) (c : Centralizer g) (h : G) :
    (QuotientGroup.mk c : ActingGroup g) • project g h = project g (c*h) := rfl
lemma vertex_action_free (g : G) (a : ActingGroup g) (y : Vertex g)
    (ha : a • y = y) : a = 1 := by
  induction a using Quotient.inductionOn with | _ c =>
    induction y using Quotient.inductionOn with | _ h =>
      apply (QuotientGroup.eq_one_iff c).mpr
      change project g ((c:G)*h) = project g h at ha
      obtain ⟨r,hr⟩ := (project_eq_iff g _ _).mp ha
      have he : g^r*(c:G) = 1 := by
        apply mul_right_cancel (b := h)
        simpa only [mul_assoc,one_mul] using hr
      have hc : c = (generator g)^(-r) := by
        apply Subtype.ext
        change (c:G) = g^(-r)
        rw [zpow_neg]
        exact eq_inv_of_mul_eq_one_right he
      rw [hc]
      exact (cyclic g).zpow_mem (Subgroup.mem_zpowers _) _
lemma actingGroup_injective_orbit (g : G) (y : Vertex g) :
    Function.Injective (fun a : ActingGroup g => a • y) := by
  intro a b hab
  change a • y = b • y at hab
  have hh : (b⁻¹*a) • y = y := by rw [mul_smul,hab,inv_smul_smul]
  exact (inv_mul_eq_one.mp (vertex_action_free g _ y hh)).symm
end
open Set Finset
variable {G : Type*} [Group G]
def rightMul (g s : G) : Vertex g → Vertex g :=
  Quotient.map' (fun h => h*s) (by
    intro h k hk
    obtain ⟨r,hr⟩ := (project_eq_iff g h k).mp (Quotient.sound hk)
    apply Quotient.exact
    apply (project_eq_iff g _ _).mpr
    exact ⟨r,by rw [← mul_assoc,hr]⟩)
@[simp] lemma rightMul_project (g s h : G) : rightMul g s (project g h) = project g (h*s) := rfl
@[simp] lemma rightMul_one (g : G) (y : Vertex g) : rightMul g 1 y = y := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g (h*1) = project g h
    rw [mul_one]
lemma rightMul_mul (g s t : G) (y : Vertex g) :
    rightMul g (s*t) y = rightMul g t (rightMul g s y) := by
  induction y using Quotient.inductionOn with | _ h =>
    change project g (h*(s*t)) = project g ((h*s)*t)
    rw [mul_assoc]
lemma smul_rightMul (g : G) (a : ActingGroup g) (s : G) (y : Vertex g) :
    a • rightMul g s y = rightMul g s (a • y) := by
  induction a using Quotient.inductionOn with | _ c =>
    induction y using Quotient.inductionOn with | _ h =>
      change project g ((c:G)*(h*s)) = project g (((c:G)*h)*s)
      rw [mul_assoc]
def supportGraph (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph (Vertex g) where
  Adj y z := y ≠ z ∧ ∃ s ∈ S, rightMul g s y = z
  symm := ⟨by
    rintro y z ⟨hne,s,hs,rfl⟩
    refine ⟨hne.symm,s⁻¹,hS s hs,?_⟩
    rw [← rightMul_mul,mul_inv_cancel,rightMul_one]⟩
  loopless := ⟨by rintro y ⟨h,_⟩; exact h rfl⟩
lemma supportGraph_adj (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S) (y z : Vertex g) :
    (supportGraph g S hS).Adj y z ↔ y ≠ z ∧ ∃ s ∈ S, rightMul g s y = z := Iff.rfl
lemma supportGraph_smul (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (a : ActingGroup g) (y z : Vertex g) :
    (supportGraph g S hS).Adj (a • y) (a • z) ↔ (supportGraph g S hS).Adj y z := by
  simp only [supportGraph_adj,Ne,smul_left_cancel_iff]
  constructor
  · rintro ⟨hne,s,hs,he⟩
    exact ⟨hne,s,hs,(MulAction.injective a) (by change a • rightMul g s y = a • z; rw [smul_rightMul]; exact he)⟩
  · rintro ⟨hne,s,hs,he⟩
    exact ⟨hne,s,hs,by rw [← smul_rightMul,he]⟩
lemma supportGraph_finite_neighbors (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (y : Vertex g) : ((supportGraph g S hS).neighborSet y).Finite := by
  classical
  apply (S.image (fun s => rightMul g s y)).finite_toSet.subset
  rintro z ⟨_,s,hs,rfl⟩
  exact Finset.mem_image_of_mem _ hs
scoped instance supportGraphLocallyFinite (g : G) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) : (supportGraph g S hS).LocallyFinite :=
  fun y => (supportGraph_finite_neighbors g S hS y).fintype
open scoped BassTrace.Detector
lemma supportGraph_degree_le (g : G) (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (y : Vertex g) : (supportGraph g S hS).degree y ≤ S.card := by
  classical
  calc (supportGraph g S hS).degree y = ((supportGraph g S hS).neighborFinset y).card := rfl
    _ ≤ (S.image (fun s => rightMul g s y)).card := Finset.card_le_card (by
      intro z hz
      obtain ⟨_,s,hs,rfl⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      exact Finset.mem_image_of_mem _ hs)
    _ ≤ S.card := Finset.card_image_le
lemma supportGraph_reachable_rightMul (g : G) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (s : G) (hs : s ∈ Subgroup.closure (S : Set G)) :
    ∀ y, (supportGraph g S hS).Reachable y (rightMul g s y) := by
  induction hs using Subgroup.closure_induction with
  | mem s hs =>
    intro y
    by_cases he : y = rightMul g s y
    · rw [← he]
    · exact (show (supportGraph g S hS).Adj y (rightMul g s y) from ⟨he,s,hs,rfl⟩).reachable
  | one => intro y; rw [rightMul_one]
  | mul a b ha hb ia ib =>
    intro y
    rw [rightMul_mul]
    exact (ia y).trans (ib (rightMul g a y))
  | inv a ha ia =>
    intro y
    have h := (ia (rightMul g a⁻¹ y)).symm
    simpa [← rightMul_mul] using h
lemma supportGraph_connected (g : G) (S : Finset G)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    (supportGraph g S hS).Connected := by
  have : Nonempty (Vertex g) := ⟨project g 1⟩
  refine ⟨?_⟩
  intro y z
  induction y using Quotient.inductionOn with | _ a =>
    induction z using Quotient.inductionOn with | _ b =>
      have h := supportGraph_reachable_rightMul g S hS (a⁻¹*b) (by rw [hgen]; trivial) (project g a)
      change (supportGraph g S hS).Reachable (project g a) (project g b)
      simpa [mul_assoc] using h
scoped instance vertexIsCancelSMul (g : G) : IsCancelSMul (ActingGroup g) (Vertex g) where
  left_cancel' a _ _ he := (MulAction.injective a) he
  right_cancel' _ _ x he := (actingGroup_injective_orbit g x) he
end BassTrace.Detector
end
end OAI
end

section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.FreeParameter
open Set MeasureTheory
open scoped Pointwise
universe u v
variable {H : Type u} [Group H] (S : Subgroup H)
noncomputable def residue (t : H) : S :=
  ⟨(Quotient.out (QuotientGroup.mk t : H ⧸ S))⁻¹ * t,
    QuotientGroup.leftRel_apply.mp
      (@Quotient.exact' _ (QuotientGroup.leftRel S) _ _ (Quotient.out_eq' _))⟩
lemma residue_out (q : H ⧸ S) : residue S q.out = 1 := by
  apply Subtype.ext
  simp [residue]
lemma residue_mul (t : H) (s : S) : residue S (t * s) = residue S t * s := by
  apply Subtype.ext
  simp [residue, QuotientGroup.mk_mul_of_mem _ s.property, mul_assoc]
lemma out_mul_residue (t : H) :
    (Quotient.out (QuotientGroup.mk t : H ⧸ S)) * residue S t = t := by
  simp [residue]
variable {C : Type v} [Group C] (χ : S →* C)
abbrev Offsets := (H ⧸ S) → C
noncomputable def encode (ω : Offsets S (C := C)) (t : H) : C :=
  ω (QuotientGroup.mk t) * χ (residue S t)
lemma encode_out (ω : Offsets S (C := C)) (q : H ⧸ S) :
    encode S χ ω q.out = ω q := by
  simp [encode, residue_out]
lemma encode_mul (ω : Offsets S (C := C)) (t : H) (s : S) :
    encode S χ ω (t * s) = encode S χ ω t * χ s := by
  simp [encode, QuotientGroup.mk_mul_of_mem _ s.property, residue_mul, mul_assoc]
lemma encode_injective : Function.Injective (encode S χ) := by
  intro ω η h
  funext q
  simpa only [encode_out] using congrFun h q.out
noncomputable def shift (h : H) (ω : Offsets S (C := C)) : Offsets S (C := C) :=
  fun q => encode S χ ω (h⁻¹ * q.out)
lemma encode_shift (h : H) (ω : Offsets S (C := C)) (t : H) :
    encode S χ (shift S χ h ω) t = encode S χ ω (h⁻¹ * t) := by
  change encode S χ ω (h⁻¹ * (QuotientGroup.mk t : H ⧸ S).out) *
    χ (residue S t) = _
  rw [← encode_mul, mul_assoc, out_mul_residue]
lemma shift_one (ω : Offsets S (C := C)) : shift S χ 1 ω = ω := by
  apply encode_injective S χ
  funext t
  simp [encode_shift]
lemma shift_mul (h k : H) (ω : Offsets S (C := C)) :
    shift S χ (h * k) ω = shift S χ h (shift S χ k ω) := by
  apply encode_injective S χ
  funext t
  simp [encode_shift, mul_assoc]
lemma shift_not_fixed (a : S) (ha : χ a ≠ 1) (ω : Offsets S (C := C)) :
    shift S χ (a : H) ω ≠ ω := by
  intro h
  have he := congrArg (fun η => encode S χ η (a : H)) h
  rw [encode_shift, inv_mul_cancel] at he
  have hm := encode_mul S χ ω 1 a
  simp only [one_mul] at hm
  rw [hm] at he
  exact ha ((mul_left_cancel (a := encode S χ ω 1)) (by simpa using he.symm))
lemma continuous_shift [TopologicalSpace C] [ContinuousMul C] (h : H) :
    Continuous (shift S χ h) := by
  apply continuous_pi
  intro q
  exact (continuous_apply _).mul continuous_const
lemma measurable_shift [MeasurableSpace C] [MeasurableMul₂ C] (h : H) :
    Measurable (shift S χ h) := by
  apply measurable_pi_lambda
  intro q
  exact (measurable_pi_apply _).mul measurable_const
section Probability
variable [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
noncomputable def uniform : Measure C := (PMF.uniformOfFintype C).toMeasure
instance uniform_probability : IsProbabilityMeasure (uniform (C := C)) := by
  unfold uniform
  infer_instance
lemma uniform_map_equiv (e : C ≃ C) :
    (uniform (C := C)).map e = uniform := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton c)]
  have he : e ⁻¹' {c} = {e.symm c} := by
    ext x
    exact e.eq_symm_apply.symm
  rw [he]
  change (PMF.uniformOfFintype C).toMeasure {e.symm c} =
    (PMF.uniformOfFintype C).toMeasure {c}
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp
noncomputable def offsetMeasure : Measure (Offsets S (C := C)) :=
  Measure.infinitePi (fun _ : H ⧸ S => uniform (C := C))
instance offsetMeasure_probability : IsProbabilityMeasure (offsetMeasure S (C := C)) := by
  unfold offsetMeasure
  infer_instance
omit [MeasurableSingletonClass C] in
lemma reindex_measure (h : H) :
    (offsetMeasure S (C := C)).map (fun ω q => ω (h⁻¹ • q)) = offsetMeasure S := by
  have hr := Measure.infinitePi_map_piCongrLeft
    (fun _ : H ⧸ S => uniform (C := C)) (MulAction.toPerm (β := H ⧸ S) h)
  unfold offsetMeasure
  rw [← hr]
  congr 1
  funext ω q
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
lemma offsetMeasure_shift (h : H) :
    (offsetMeasure S (C := C)).map (shift S χ h) = offsetMeasure S := by
  let m : (H ⧸ S) → C := fun q => χ (residue S (h⁻¹ * q.out))
  have hm : ∀ q, Measurable (fun c : C => c * m q) :=
    fun _ => measurable_of_finite _
  have hp : (offsetMeasure S (C := C)).map (fun ω q => ω q * m q) =
      offsetMeasure S := by
    rw [offsetMeasure, Measure.infinitePi_map_pi _ hm]
    congr 1
    funext q
    exact uniform_map_equiv (Equiv.mulRight (m q))
  have hf : shift S χ h = (fun ω q => ω q * m q) ∘
      (fun ω q => ω (h⁻¹ • q)) := by
    funext ω q
    change ω (QuotientGroup.mk (h⁻¹ * q.out)) * _ = ω (h⁻¹ • q) * _
    rw [show (QuotientGroup.mk (h⁻¹ * q.out) : H ⧸ S) = h⁻¹ • q from
      MulAction.Quotient.mk_smul_out S h⁻¹ q]
  have hm' : Measurable (fun ω : Offsets S (C := C) => fun q => ω q * m q) :=
    measurable_pi_lambda _ (fun q => (hm q).comp (measurable_pi_apply q))
  have hr' : Measurable (fun ω : Offsets S (C := C) => fun q => ω (h⁻¹ • q)) :=
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  rw [hf, ← Measure.map_map hm' hr', reindex_measure, hp]
end Probability
structure Character (a : H) where
  Color : Type u
  [group : Group Color]
  [finite : Finite Color]
  value : Subgroup.zpowers a →* Color
  detects : value ⟨a, Subgroup.mem_zpowers a⟩ ≠ 1
instance Character.instGroupColor {a : H} (F : Character a) : Group F.Color := F.group
instance Character.instFiniteColor {a : H} (F : Character a) : Finite F.Color := F.finite
lemma zpowers_subtype_generator (a : H) :
    Subgroup.zpowers (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) = ⊤ := by
  apply top_unique
  intro s _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp s.property
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨j, ?_⟩
  apply Subtype.ext
  exact hj
noncomputable def character (a : H) (ha : a ≠ 1) : Character a := by
  classical
  by_cases hf : IsOfFinOrder a
  · letI : Finite (Subgroup.zpowers a) := hf.finite_zpowers
    exact { Color := Subgroup.zpowers a
            group := inferInstance
            finite := inferInstance
            value := MonoidHom.id _
            detects := fun h => ha (congrArg Subtype.val h) }
  · letI : Infinite (Subgroup.zpowers a) := (infinite_zpowers.mpr hf).to_subtype
    let e := intEquivOfZPowersEqTop
      (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) (zpowers_subtype_generator a)
    let f : Subgroup.zpowers a →* ULift.{u} (Multiplicative (ZMod 2)) :=
      MulEquiv.ulift.symm.toMonoidHom.comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp e.symm.toMonoidHom)
    refine { Color := ULift.{u} (Multiplicative (ZMod 2))
             group := inferInstance
             finite := inferInstance
             value := f
             detects := ?_ }
    intro he
    have he' := congrArg (fun z : ULift (Multiplicative (ZMod 2)) => z.down.toAdd) he
    have hx : e.symm ⟨a, Subgroup.mem_zpowers a⟩ = Multiplicative.ofAdd 1 :=
      intEquivOfZPowersEqTop_symm_self (zpowers_subtype_generator a)
    norm_num [f, hx] at he'
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) he'
namespace Character
variable {a : H} (F : Character a)
instance colorTopology : TopologicalSpace F.Color := ⊥
instance colorDiscrete : DiscreteTopology F.Color := ⟨rfl⟩
instance colorMeasurable : MeasurableSpace F.Color := ⊤
instance colorSingleton : MeasurableSingletonClass F.Color := ⟨fun _ => trivial⟩
instance colorBorel : BorelSpace F.Color := ⟨borel_eq_top_of_discrete.symm⟩
noncomputable instance colorFintype : Fintype F.Color := Fintype.ofFinite _
end Character
variable (H)
abbrev Space := (a : {a : H // a ≠ 1}) →
  Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)
instance spaceTopology : TopologicalSpace (Space H) :=
  inferInstanceAs (TopologicalSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceMeasurable : MeasurableSpace (Space H) :=
  inferInstanceAs (MeasurableSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceCompact : CompactSpace (Space H) :=
  inferInstanceAs (CompactSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceT2 : T2Space (Space H) :=
  inferInstanceAs (T2Space ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceTotallyDisconnected : TotallyDisconnectedSpace (Space H) :=
  inferInstanceAs (TotallyDisconnectedSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance quotientCountable [Countable H] (S : Subgroup H) : Countable (H ⧸ S) :=
  (QuotientGroup.mk_surjective (s := S)).countable
instance spaceMetrizable [Countable H] : TopologicalSpace.MetrizableSpace (Space H) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
instance spaceBorel [Countable H] : BorelSpace (Space H) :=
  inferInstanceAs (BorelSpace ((a : {a : H // a ≠ 1}) →
    Offsets (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)))
noncomputable instance spaceAction : MulAction H (Space H) where
  smul h ω a := shift _ (character a.val a.property).value h (ω a)
  one_smul ω := funext fun a => shift_one _ _ (ω a)
  mul_smul h k ω := funext fun a => shift_mul _ _ h k (ω a)
instance spaceContinuous : ContinuousConstSMul H (Space H) where
  continuous_const_smul h := by
    apply continuous_pi
    intro a
    exact (continuous_shift _ _ h).comp (continuous_apply a)
instance spaceFree : IsCancelSMul H (Space H) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro h ω he
  by_contra hn
  let a : {a : H // a ≠ 1} := ⟨h, hn⟩
  exact shift_not_fixed _ (character h hn).value
    ⟨h, Subgroup.mem_zpowers h⟩ (character h hn).detects (ω a) (congrFun he a)
noncomputable def probability : Measure (Space H) :=
  Measure.infinitePi (fun a : {a : H // a ≠ 1} =>
    offsetMeasure (Subgroup.zpowers a.val) (C := (character a.val a.property).Color))
instance probability_isProbability : IsProbabilityMeasure (probability H) := by
  have : ∀ a : {a : H // a ≠ 1}, IsProbabilityMeasure
      (offsetMeasure (Subgroup.zpowers a.val) (C := (character a.val a.property).Color)) :=
    fun a => offsetMeasure_probability _
  unfold probability
  infer_instance
lemma probability_preserving (h : H) :
    MeasurePreserving (fun ω : Space H => h • ω) (probability H) (probability H) := by
  have hm : ∀ a : {a : H // a ≠ 1},
      Measurable (shift (Subgroup.zpowers a.val) (character a.val a.property).value h) :=
    fun a => measurable_shift _ _ h
  refine ⟨measurable_pi_lambda _ (fun a => (hm a).comp (measurable_pi_apply a)), ?_⟩
  change Measure.map (fun (ω : Space H) (a : {a : H // a ≠ 1}) =>
    shift _ (character a.val a.property).value h (ω a)) _ = _
  rw [probability, Measure.infinitePi_map_pi _ hm]
  congr 1
  funext a
  exact offsetMeasure_shift _ _ h
end BassTrace.FreeParameter
end
end OAI
end

section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace
section
open scoped Classical BigOperators
variable {G : Type*} [Group G]
omit [Group G] in
lemma trace_coeff {ι : Type*} [Fintype ι] (e : Paths.GroupMatrix (G := G) (ι := ι)) (s : G) :
    (Matrix.trace e).coeff s=Matrix.trace (Paths.coefficient e s) := by
  simp only [Matrix.trace,Matrix.diag,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Paths.coefficient]
lemma classCoefficient_eq_finsum (g : G) (a : MonoidAlgebra ℂ G) :
    classCoefficient g a=∑ᶠ s∈{s : G|IsConj s g},a.coeff s := by
  unfold classCoefficient
  simp only [Set.mem_ofPred_eq,finsum_eq_if]
  symm
  apply finsum_eq_sum_of_support_subset
  intro s hs
  by_contra h
  have hz := Finsupp.notMem_support_iff.mp h
  simp [hz] at hs
lemma totalWeight_eq_classCoefficient {ι : Type*} [Fintype ι]
    (e : Paths.GroupMatrix (G := G) (ι := ι)) (he : e*e=e) (g : G) :
    Paths.totalWeight e g 0=classCoefficient g (Matrix.trace e) := by
  rw [Paths.totalWeight_conjugacy e he g 0,classCoefficient_eq_finsum]
  simp only [trace_coeff]
lemma sum_conjugacy_invariant_zero (a : MonoidAlgebra ℂ G) (P : G→Prop)
    (hinv : ∀h k,IsConj h k→(P h↔P k))
    (hz : ∀h,P h→classCoefficient h a=0) :
    a.coeff.sum (fun h z=>if P h then z else 0)=0 := by
  rw [Finsupp.sum]
  rw [←Finset.sum_fiberwise_of_maps_to (s := a.coeff.support)
      (t := a.coeff.support.image ConjClasses.mk)
      (fun i hi=>Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hq
  by_cases hp : P h
  · have he : (∑i∈a.coeff.support with ConjClasses.mk i=ConjClasses.mk h,
        if P i then a.coeff i else 0)=classCoefficient h a := by
      rw [classCoefficient,Finsupp.sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ConjClasses.mk_eq_mk_iff_isConj]
      by_cases hc : IsConj i h
      · simp only [hc,↓reduceIte,(hinv i h hc).mpr hp]
      · simp only [hc,ite_false]
    rw [he,hz h hp]
  · apply Finset.sum_eq_zero
    intro i hi
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hi).2
    simp only [(hinv i h hc).not.mpr hp,ite_false]
end
open scoped Classical BigOperators
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
lemma exists_symmetric_generators [Group.FG G] (e : Paths.GroupMatrix (G := G) (ι := ι)) :
    ∃S : Finset G,(∀s∈S,s⁻¹∈S) ∧ Subgroup.closure (S : Set G)=⊤ ∧ Paths.support e⊆S := by
  obtain ⟨T,hT,hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let U := hfin.toFinset ∪ Paths.support e
  let S := U ∪ U.image Inv.inv
  refine ⟨S,?_,?_,?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with hs|hs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_union_left _ (by simpa only [inv_inv] using hu)
  · apply top_unique
    rw [←hT]
    apply Subgroup.closure_mono
    intro s hs
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hs))
  · intro s hs
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
def restrictMatrix (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι)) :
    Paths.GroupMatrix (G := K) (ι := ι) :=
  fun i j=>MonoidAlgebra.comapDomain Subtype.val Subtype.val_injective (e i j)
lemma restrictMatrix_map (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι))
    (hs : ∀s∈Paths.support e,s∈K) :
    (restrictMatrix K e).map (MonoidAlgebra.mapDomainRingHom ℂ K.subtype)=e := by
  apply Matrix.ext
  intro i j
  apply MonoidAlgebra.mapDomain_comapDomain
  intro s hs'
  exact ⟨⟨s,hs s (Paths.entry_support_subset e i j hs')⟩,rfl⟩
lemma restrictMatrix_idempotent (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι))
    (he : e*e=e) (hs : ∀s∈Paths.support e,s∈K) :
    restrictMatrix K e * restrictMatrix K e=restrictMatrix K e := by
  have hi := MonoidAlgebra.mapDomain_injective (R := ℂ) (f := (K.subtype : K→G)) Subtype.val_injective
  have hh : (restrictMatrix K e * restrictMatrix K e).map (MonoidAlgebra.mapDomainRingHom ℂ K.subtype)=
      (restrictMatrix K e).map (MonoidAlgebra.mapDomainRingHom ℂ K.subtype) := by
    rw [Matrix.map_mul,restrictMatrix_map K e hs,he]
  apply Matrix.ext
  intro i j
  apply hi
  exact congrFun (congrFun hh i) j
lemma map_trace_restrict (K : Subgroup G) (e : Paths.GroupMatrix (G := G) (ι := ι))
    (hs : ∀s∈Paths.support e,s∈K) :
    MonoidAlgebra.mapDomainRingHom ℂ K.subtype (Matrix.trace (restrictMatrix K e))=Matrix.trace e := by
  simp only [Matrix.trace,Matrix.diag,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun (restrictMatrix_map K e hs) i) i
lemma classCoefficient_map_subgroup (K : Subgroup G) (a : MonoidAlgebra ℂ K) (g : G) :
    classCoefficient g (MonoidAlgebra.mapDomainRingHom ℂ K.subtype a)=
      a.coeff.sum (fun h z=>if IsConj (h : G) g then z else 0) := by
  unfold classCoefficient
  rw [MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.coeff_mapDomain]
  apply Finsupp.sum_mapDomain_index
  · intro h; simp
  · intro h z w; split_ifs <;> simp
end BassTrace
end
end OAI
end

section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.Sparse
section
open Set Finset
open scoped Classical Pointwise
variable {H Y : Type*} [Group H] [MulAction H Y]
def generatedComplex (T : Finset (Finset Y)) : PreAbstractSimplicialComplex Y where
  faces := {s | s.Nonempty ∧ ∃h : H,∃t∈T,s⊆h • t}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro t hts ht
    obtain ⟨h,u,hu,hsu⟩ := hs.2
    exact ⟨ht,h,u,hu,hts.trans hsu⟩
lemma generatedComplex_invariant (T : Finset (Finset Y)) (h : H) s
    (hs : s∈(generatedComplex (H := H) T).faces) :
    s.map (MulAction.toPerm h).toEmbedding∈(generatedComplex (H := H) T).faces := by
  rw [←smul_finset_eq_map]
  obtain ⟨hne,k,t,ht,hst⟩ := hs
  refine ⟨Finset.smul_finset_nonempty.mpr hne,h*k,t,ht,?_⟩
  rw [mul_smul]
  exact Finset.smul_finset_subset_smul_finset hst
lemma generatedComplex_top_mem (T : Finset (Finset Y)) {t : Finset Y}
    (ht : t∈T) (hne : t.Nonempty) : t∈(generatedComplex (H := H) T).faces :=
  ⟨hne,1,t,ht,by simp only [one_smul,Finset.Subset.refl]⟩
lemma connected_smul (Γ : SimpleGraph Y)
    (ha : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
    (h : H) (t : Finset Y) (hc : (Γ.induce (t : Set Y)).Connected) :
    (Γ.induce (↑(h • t) : Set Y)).Connected := by
  let f : Γ.induce (t : Set Y) →g Γ.induce (↑(h • t) : Set Y) := {
    toFun := fun y=>⟨h•y.val,Finset.smul_mem_smul_finset (a := h) y.property⟩
    map_rel' := fun hy=>(ha h _ _).mpr hy }
  apply hc.map f
  intro y
  obtain ⟨z,hz,he⟩ := Finset.mem_smul_finset.mp y.property
  exact ⟨⟨z,hz⟩,Subtype.ext he⟩
lemma generatedComplex_pure (T : Finset (Finset Y)) (n : ℕ) (Γ : SimpleGraph Y)
    (ha : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
    (hT : ∀t∈T,t.card=n+1 ∧ (Γ.induce (t : Set Y)).Connected) :
    ∀s∈(generatedComplex (H := H) T).faces,∃σ∈(generatedComplex (H := H) T).faces,
      s⊆σ ∧ σ.card=n+1 ∧ (Γ.induce (σ : Set Y)).Connected := by
  intro s hs
  obtain ⟨hne,h,t,ht,hst⟩ := hs
  refine ⟨h•t,⟨hne.mono hst,h,t,ht,subset_rfl⟩,hst,?_,connected_smul Γ ha h t (hT t ht).2⟩
  simpa only [Finset.card_smul_finset] using (hT t ht).1
def generatedReps (T : Finset (Finset Y)) : Finset (Finset Y) :=
  (T.biUnion Finset.powerset).filter (·.Nonempty)
lemma generatedReps_mem (T : Finset (Finset Y)) {s : Finset Y}
    (hs : s∈generatedReps T) : s∈(generatedComplex (H := H) T).faces := by
  obtain ⟨hs,hne⟩ := Finset.mem_filter.mp hs
  obtain ⟨t,ht,hst⟩ := Finset.mem_biUnion.mp hs
  exact ⟨hne,1,t,ht,by simpa only [one_smul] using Finset.mem_powerset.mp hst⟩
lemma generatedReps_complete (T : Finset (Finset Y)) {s : Finset Y}
    (hs : s∈(generatedComplex (H := H) T).faces) :
    ∃h : H,∃t∈generatedReps T,s=t.map (MulAction.toPerm h).toEmbedding := by
  obtain ⟨hne,h,t,ht,hst⟩ := hs
  refine ⟨h,h⁻¹•s,?_,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_powerset.mpr ?_⟩,
      Finset.smul_finset_nonempty.mpr hne⟩
    have hh := Finset.smul_finset_subset_smul_finset (a := h⁻¹) hst
    simpa only [inv_smul_smul] using hh
  · rw [←smul_finset_eq_map,smul_inv_smul]
lemma generatedTop_finite (T : Finset (Finset Y)) (n : ℕ)
    (hT : ∀t∈T,t.card=n+1) :
    letI := sourceTopAction (generatedComplex (H := H) T) n (generatedComplex_invariant T)
    Finite (MulAction.orbitRel.Quotient H (SourceTop (generatedComplex (H := H) T) n)) := by
  let := sourceTopAction (generatedComplex (H := H) T) n (generatedComplex_invariant T)
  let f : T → MulAction.orbitRel.Quotient H (SourceTop (generatedComplex (H := H) T) n) :=
    fun t=>Quotient.mk _ ⟨t.val,generatedComplex_top_mem T t.property
      (Finset.card_pos.mp (by rw [hT t t.property]; omega)),hT t t.property⟩
  apply Finite.of_surjective f
  intro q
  induction q using Quotient.inductionOn with | _ σ =>
    obtain ⟨hne,h,t,ht,hst⟩ := σ.property.1
    have he : σ.val=h•t := Finset.eq_of_subset_of_card_le hst (by
      rw [Finset.card_smul_finset,hT t ht,σ.property.2])
    refine ⟨⟨t,ht⟩,Quotient.sound ?_⟩
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨h⁻¹,Subtype.ext ?_⟩
    change h⁻¹ • σ.val=t
    rw [he,inv_smul_smul]
end
section
open Set Finset
open scoped BassTrace.Sparse Classical
end
open Set Finset
open scoped BassTrace.Sparse Classical
end BassTrace.Sparse
namespace BassTrace.SubdivisionChains
section
open Set Finset
open scoped BassTrace.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental
end
open Set Finset
open scoped BassTrace.Sparse Classical
open Sparse Oriented ChainHomotopy Fundamental
end BassTrace.SubdivisionChains
end
end OAI
end

section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.BarycentricChains
open scoped BigOperators
open Oriented ChainHomotopy
end BassTrace.BarycentricChains
namespace BassTrace.Sparse
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical
open Oriented ChainHomotopy Fundamental BarycentricChains SubdivisionChains
variable {H Y X : Type*} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [TopologicalSpace X] [MulAction H X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ} {R : ℝ}
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
def augmentedComplex (K : PreAbstractSimplicialComplex Y) : ChainHomotopy.Complex Y where
  faces := insert ∅ K.faces
  empty_mem := Set.mem_insert _ _
  down_closed := by
    intro s t hs hts
    by_cases ht : t.Nonempty
    · rcases hs with rfl | hs
      · exact False.elim (ht.ne_empty (Finset.subset_empty.mp hts))
      · exact Set.mem_insert_of_mem _ ((K.isRelLowerSet_faces hs).2 hts ht)
    · exact Set.mem_insert_iff.mpr (Or.inl (Finset.not_nonempty_iff_eq_empty.mp ht))
end BassTrace.Sparse
namespace BassTrace.PathChains
section
open Set Finset Oriented ChainHomotopy Paths Detector Sparse BarycentricChains
open scoped Classical Pointwise BassTrace.Detector
variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
lemma tuple_connected {Y : Type*} (Γ : SimpleGraph Y) (n : ℕ) (v : Fin (n+1) → Y)
    (hstep : ∀i : Fin n,v i.castSucc=v i.succ ∨ Γ.Adj (v i.castSucc) (v i.succ)) :
    (Γ.induce (↑(Finset.univ.image v) : Set Y)).Connected := by
  let u (i : Fin (n+1)) : (↑(Finset.univ.image v) : Set Y) :=
    ⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  have hr (i : Fin (n+1)) : (Γ.induce (↑(Finset.univ.image v) : Set Y)).Reachable (u 0) (u i) := by
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i hi =>
      apply hi.trans
      rcases hstep i with he|ha
      · have he' : u i.castSucc=u i.succ := Subtype.ext he
        rw [he']
      · exact (show (Γ.induce (↑(Finset.univ.image v) : Set Y)).Adj (u i.castSucc) (u i.succ) from ha).reachable
  have : Nonempty (↑(Finset.univ.image v) : Set Y) := ⟨u 0⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp y.property
  have hx : u i=x := Subtype.ext hi
  have hy : u j=y := Subtype.ext hj
  rw [←hx,←hy]
  exact (hr i).symm.trans (hr j)
lemma path_tuple_connected (e : GroupMatrix (G := G) (ι := ι)) (g : G)
    (S : Finset G) (hS : ∀s∈S,s⁻¹∈S) (heS : support e⊆S) (n : ℕ)
    (q : Orbit g n) (hq : q∈(pathVector e g n).support) :
    ((supportGraph g S hS).induce (↑(Finset.univ.image (project g ∘ q.out)) : Set (Vertex g))).Connected := by
  apply tuple_connected
  intro i
  by_cases he : project g (q.out i.castSucc)=project g (q.out i.succ)
  · exact Or.inl he
  · apply Or.inr
    refine ⟨he,increment g n q.out i.castSucc,heS ?_,?_⟩
    · apply weight_ne_zero_support e g n q.out
      have hw : orbitWeight e g n q ≠ 0 := Finsupp.mem_support_iff.mp hq
      rw [←Quotient.out_eq q] at hw
      exact hw
    · rw [increment_castSucc]
      change project g (q.out i.castSucc * ((q.out i.castSucc)⁻¹*q.out i.succ))=project g (q.out i.succ)
      rw [mul_inv_cancel_left]
def topPaths (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) : Finset (Finset (Vertex g)) :=
  (((pathVector e g n).support).filter (fun q=>Function.Injective (project g ∘ q.out))).image
    (fun q=>Finset.univ.image (project g ∘ q.out))
lemma topPaths_mem (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    (q : Orbit g n) (hq : q∈(pathVector e g n).support)
    (hi : Function.Injective (project g ∘ q.out)) :
    Finset.univ.image (project g ∘ q.out) ∈ topPaths e g n := by
  exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hi⟩,rfl⟩
def pathSupport (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    PreAbstractSimplicialComplex (Vertex g) := generatedComplex (H := ActingGroup g) (topPaths e g n)
lemma topPaths_card (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ)
    {t : Finset (Vertex g)} (ht : t∈topPaths e g n) : t.card=n+1 := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hq).2,Finset.card_univ,Fintype.card_fin]
lemma pathSupport_pure (e : GroupMatrix (G := G) (ι := ι)) (g : G)
    (S : Finset G) (hS : ∀s∈S,s⁻¹∈S) (heS : support e⊆S) (n : ℕ) :
    ∀s∈(pathSupport e g n).faces,∃σ∈(pathSupport e g n).faces,s⊆σ ∧ σ.card=n+1 ∧
      ((supportGraph g S hS).induce (σ : Set (Vertex g))).Connected := by
  apply generatedComplex_pure
  · exact supportGraph_smul g S hS
  · intro t ht
    refine ⟨topPaths_card e g n ht,?_⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact path_tuple_connected e g S hS heS n q (Finset.mem_filter.mp hq).1
def liftPath (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) : Degree (Vertex g) (n+1) :=
  Finsupp.linearCombination ℂ (fun q : Orbit g n=>wedge (n+1) (project g ∘ q.out)) (pathVector e g n)
lemma liftPath_quotient (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) :
    quotientMap g (n+1) (liftPath e g n)=pathChain e g n := by
  unfold liftPath pathChain
  rw [LinearMap.map_finsupp_linearCombination]
  congr 2
  funext q
  change quotientMap g (n+1) (wedge (n+1) (project g ∘ q.out))=pathProjection g n q
  rw [←pathProjection_mk,Quotient.out_eq]
lemma liftPath_mem (e : GroupMatrix (G := G) (ι := ι)) (g : G) (n : ℕ) [LinearOrder (Vertex g)] :
    liftPath e g n∈(augmentedComplex (pathSupport e g n)).chains (n+1) := by
  classical
  unfold liftPath Finsupp.linearCombination
  simp only [Finsupp.lsum_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro q hq
  change (pathVector e g n) q • wedge (n+1) (project g ∘ q.out) ∈ _
  by_cases hi : Function.Injective (project g ∘ q.out)
  · apply Submodule.smul_mem
    apply Complex.wedge_mem
    apply Set.mem_insert_of_mem
    apply generatedComplex_top_mem (topPaths e g n)
    · convert topPaths_mem e g n q hq hi using 1
      congr 1
      exact Subsingleton.elim _ _
    · exact Finset.image_nonempty.mpr Finset.univ_nonempty
  · simp only [wedge_eq_zero_of_not_injective _ hi,smul_zero]
    exact Submodule.zero_mem _
end
open Oriented ChainHomotopy Paths Detector Sparse BarycentricChains
open scoped Classical BassTrace.Detector
variable {G : Type*} [Group G]
lemma projection_path_relations (g : G) [LinearOrder (Vertex g)]
    (K : Complex (Vertex g)) (hK : K.IsInvariant (H := ActingGroup g)) (n : ℕ)
    (x : Degree (Vertex g) n) (hx : x∈relations g n) :
    K.projection n x∈K.relations hK n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨c,z⟩,rfl⟩ := hx
    let h : ActingGroup g := QuotientGroup.mk c
    change K.projection n (relabel n (fun y=>h•y) z-z)∈K.relations hK n
    have hh : K.projection n (relabel n (fun y=>h•y) z-z)=
        (⟨relabel n (fun y=>h•y) (K.projection n z),K.relabel_mem hK n h (K.projection n z).property⟩ : K.chains n)-K.projection n z := by
      apply Subtype.ext
      simp only [map_sub,Submodule.coe_sub,K.projection_relabel hK]
    rw [hh]
    exact Submodule.subset_span ⟨(h,K.projection n z),rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
lemma internal_path_cycle {ι : Type*} [Fintype ι]
    (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e) (g : G) (m : ℕ)
    [LinearOrder (Vertex g)]
    (hInv : (augmentedComplex (pathSupport e g (2*(m+1)))).IsInvariant (H := ActingGroup g)) :
    (⟨d (2*(m+1)) (liftPath e g (2*(m+1))),
      (augmentedComplex (pathSupport e g (2*(m+1)))).d_mem _ (liftPath_mem e g _)⟩ :
      (augmentedComplex (pathSupport e g (2*(m+1)))).chains (2*(m+1)))∈
      (augmentedComplex (pathSupport e g (2*(m+1)))).relations hInv (2*(m+1)) := by
  let K := augmentedComplex (pathSupport e g (2*(m+1)))
  have hcycle : quotientD g (2*(m+1)) (pathChain e g (2*(m+1)))=0 := by
    convert pathChain_even_cycle e he g m using 1
    all_goals first | rfl | ring_nf
  have hz : quotientMap g (2*(m+1)) (d (2*(m+1)) (liftPath e g (2*(m+1))))=0 := by
    rw [←quotientD_mk,liftPath_quotient]
    exact hcycle
  have hx := (Submodule.Quotient.mk_eq_zero _).mp hz
  have hp := projection_path_relations g K hInv (2*(m+1)) _ hx
  have hm := K.d_mem (2*(m+1)) (liftPath_mem e g _)
  convert hp using 1
  apply Subtype.ext
  exact (K.projection_self _ hm).symm
end BassTrace.PathChains
end
end OAI
end

section
namespace OAI
noncomputable section
namespace BassTrace
open scoped Classical
namespace K0
open scoped Classical BigOperators
section
end
variable {G : Type*} [_root_.Group G]
def classTrace (a : MonoidAlgebra ℂ G) : ConjClasses G →₀ ℂ :=
  Finsupp.mapDomain ConjClasses.mk a.coeff
end K0
namespace RightProjective
open scoped Classical BigOperators
open MulOpposite
section
variable {R : Type*} [Ring R]
instance rightModuleIdentityRingHomInvPair :
    RingHomInvPair (RingHom.id Rᵐᵒᵖ) (RingHom.id Rᵐᵒᵖ) := RingHomInvPair.ids
end
open scoped Classical
universe u v
end RightProjective
end BassTrace
end
end OAI
end

section
open MeasureTheory Finsupp exteriorPower
open scoped Classical
abbrev _root_.OMAStop1 : Prop :=
  ∀ (D n : ℕ), 2 ≤ D → (4 * D ^ 3 + D + 3) ^ 2 ≤ n →
    ∀ (H Y X : Type) [Group H] [MulAction H Y] [Countable H] [Countable Y] [IsCancelSMul H Y]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X]
      [ContinuousConstSMul H X] [IsCancelSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), IsProbabilityMeasure μ → (∀ h : H, MeasurePreserving (h • · : X → X) μ μ) →
    ∀ Γ : SimpleGraph Y, Γ.Connected → (∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D) →
      (∀ (h : H) (u v : Y), Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v) →
    ∀ K : PreAbstractSimplicialComplex Y, (∀ (h : H), ∀ s ∈ K.faces, s.image (h • ·) ∈ K.faces) →
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧ (Γ.induce (σ : Set Y)).Connected) →
      (∃ F : Finset (Finset Y), ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, τ ∈ K.faces ∧ s = τ.image (h • ·)) →
    ∀ ψ : ⋀[ℂ]^(n + 1) (Y →₀ ℂ) →ₗ[ℂ] ℂ,
      (∀ (h : H) c, ψ (exteriorPower.map (n + 1) (Finsupp.lmapDomain ℂ ℂ (h • · : Y → Y)) c) = ψ c) →
      (∀ w : Fin (n + 2) → Y, ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        ψ (ιMulti ℂ (n + 1) fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0) →
    ∀ (c : (Fin (n + 1) → Y) →₀ ℂ) (r : H × (Fin n → Y) →₀ ℂ),
      (∀ v ∈ c.support, Finset.univ.image v ∈ K.faces) →
      (∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces) →
      (c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
        ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ)) =
      (r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
        ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ))) →
      ψ (c.sum fun v a => a • ιMulti ℂ (n + 1) fun j => single (v j) (1 : ℂ)) = 0
end

section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.Sparse.GraphGeometry
section
open Set Finset MeasureTheory
open scoped BassTrace.Sparse Classical ENNReal
open Oriented ChainHomotopy
variable {H Y X : Type} [Group H] [MulAction H Y] [LinearOrder Y]
  [LinearOrder (Y →₀ ℝ)] [Countable Y] [Countable H] [IsCancelSMul H Y]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [MulAction H X] [ContinuousConstSMul H X] [IsCancelSMul H X]
  [MeasurableSpace X] [BorelSpace X]
variable {K : PreAbstractSimplicialComplex Y} {n : ℕ}
variable [hact : Fact (∀ (h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces)]
local instance : MulAction H (SourceTop K n) := sourceTopAction K n hact.out
local instance : Countable (SourceTop K n) := inferInstanceAs (Countable {s : Finset Y // s∈K.faces ∧ s.card=n+1})
local instance (σ : SourceTop K n) : Finite (MulAction.stabilizer H σ) :=
  finite_sourceTop_stabilizer K n hact.out σ
variable [Finite (MulAction.orbitRel.Quotient H (SourceTop K n))]
variable (Γ : SimpleGraph Y) [Γ.LocallyFinite] (hΓ : Γ.Connected)
variable (hΓaut : ∀ (h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v)
variable (hi : ∀ h : H,@Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
  (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y))
variable (hn : 0<n)
variable (hK : ∀ s∈K.faces,∃ σ∈K.faces,s⊆σ ∧ σ.card=n+1 ∧
  (Γ.induce (σ : Set Y)).Connected)
omit [LinearOrder (Y →₀ ℝ)] [Countable Y] [Countable H] [IsCancelSMul H Y] in
lemma augmentedComplex_invariant : (augmentedComplex K).IsInvariant (H := H) := by
  intro h s hs
  rcases hs with rfl|hs
  · exact Set.mem_insert_iff.mpr (Or.inl (by simp))
  · apply Set.mem_insert_of_mem
    have hh := hact.out h s hs
    rw [Finset.map_eq_image] at hh
    exact hh
include hi hn hK hΓaut in
theorem sparse_vanishing (hOMAStop1 : _root_.OMAStop1) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ h : H,MeasurePreserving (fun x : X=>h•x) μ μ)
    (D : ℕ) (hD : 2≤D) (hdeg : ∀ v,Fintype.card (Γ.neighborSet v)≤D)
    (hlarge : volumeThreshold D≤n)
    (F : Finset (Finset Y)) (hF : ∀ s∈F,s∈K.faces)
    (hrep : ∀ s∈K.faces,∃ h : H,∃ τ∈F,s=τ.map (MulAction.toPerm h).toEmbedding)
    (y₀ : Y) (ψ : Degree Y (n+1) →ₗ[ℂ] ℂ)
    (hψ : ∀(h : H) c,ψ (relabel (n+1) (fun y=>h • y) c)=ψ c)
    (hψd : ∀c,ψ (d (n+1) c)=0)
    (c : (augmentedComplex K).chains (n+1))
    (hc : (⟨d n c,(augmentedComplex K).d_mem n c.property⟩ :
      (augmentedComplex K).chains n)∈(augmentedComplex K).relations (augmentedComplex_invariant (H := H)) n) :
    ψ c=0 := by
  have hSV := hOMAStop1
  obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp
    (show (c : Degree Y (n+1)) ∈ Submodule.span ℂ (wedge (n+1) '' {v : Fin (n+1) → Y |
      Finset.univ.image v ∈ (augmentedComplex K).faces}) from c.property)
  let S : Set (H × (Fin n → Y)) := {p | Finset.univ.image p.2 ∈ (augmentedComplex K).faces}
  let f : H × (Fin n → Y) → Degree Y n := fun p => wedge n (fun j => p.1 • p.2 j) - wedge n p.2
  have aux : ∀ h : H, ∀ x ∈ (augmentedComplex K).chains n,
      relabel n (fun y => h • y) x - x ∈ Submodule.span ℂ (f '' S) := by
    intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      rw [relabel_wedge]
      exact Submodule.subset_span ⟨(h, v), hv, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      simpa only [map_smul, smul_sub] using Submodule.smul_mem _ a hx
  have hrel : ∀ x ∈ (augmentedComplex K).relations (augmentedComplex_invariant (H := H)) n,
      (x : Degree Y n) ∈ Submodule.span ℂ (f '' S) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact aux p.1 p.2 p.2.property
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  obtain ⟨r, hr, hrd⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp (hrel _ hc)
  have hrd' : Finsupp.linearCombination ℂ f r = d n (c : Degree Y (n+1)) := hrd
  have hdeg' : ∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D := fun y =>
    ⟨Set.toFinite _, by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]; exact hdeg y⟩
  have hinv : ∀ (h : H), ∀ s ∈ K.faces, s.image (fun y => h • y) ∈ K.faces := by
    intro h s hs
    have hh := hact.out h s hs
    rw [Finset.map_eq_image] at hh
    exact hh
  have hlarge' : (4 * D ^ 3 + D + 3) ^ 2 ≤ n := hlarge
  have e1 : (d n (c : Degree Y (n+1)) : Degree Y n) = l.sum fun v a => a • ∑ i : Fin (n + 1),
      (-1 : ℂ) ^ (i : ℕ) • exteriorPower.ιMulti ℂ n fun j => Finsupp.single (v (i.succAbove j)) (1 : ℂ) := by
    rw [← hlc, Finsupp.linearCombination_apply, map_finsuppSum]
    simp only [map_smul, d_wedge]
    rfl
  have e2 : (d n (c : Degree Y (n+1)) : Degree Y n) = r.sum fun p a => a •
      (exteriorPower.ιMulti ℂ n (fun j => Finsupp.single (p.1 • p.2 j) (1 : ℂ)) -
        exteriorPower.ιMulti ℂ n fun j => Finsupp.single (p.2 j) (1 : ℂ)) := by
    rw [← hrd', Finsupp.linearCombination_apply]
    rfl
  have key := hSV D n hD hlarge' H Y X μ inferInstance hμ Γ hΓ hdeg' hΓaut K
    (fun h s hs => by convert hinv h s hs using 2) hK
    ⟨F, fun s hs => by
      obtain ⟨h, τ, hτ, hs'⟩ := hrep s hs
      refine ⟨h, τ, hτ, hF τ hτ, ?_⟩
      rw [hs']
      have e : Finset.map (MulAction.toPerm h).toEmbedding τ = Finset.image (fun y => h • y) τ := by
        rw [Finset.map_eq_image]
        rfl
      convert e using 2⟩
    ψ (fun h c => hψ h c)
    (fun w => by
      have h0 := hψd (wedge (n+2) w)
      rw [d_wedge, map_sum] at h0
      simpa only [map_smul, smul_eq_mul, wedge] using h0)
    l r
    (fun v hv => by
      have h1 : Finset.univ.image v ∈ insert ∅ K.faces := (Finsupp.mem_supported ℂ l).mp hl hv
      rcases h1 with h1 | h1
      · exact absurd h1 (Finset.univ_nonempty.image v).ne_empty
      · convert h1 using 2)
    (fun p hp => by
      have h1 : Finset.univ.image p.2 ∈ insert ∅ K.faces := (Finsupp.mem_supported ℂ r).mp hr hp
      convert h1 using 2)
    (e1.symm.trans e2)
  rw [← hlc, Finsupp.linearCombination_apply]
  exact key
end
open scoped Classical
lemma graphMetric_action_isometry {H Y : Type*} [Group H] [MulAction H Y]
    (Γ : SimpleGraph Y) (hΓ : Γ.Connected)
    (hAut : ∀(h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v) (h : H) :
    @Isometry Y Y (graphMetric Γ hΓ).toPseudoEMetricSpace
      (graphMetric Γ hΓ).toPseudoEMetricSpace (fun y=>h•y) := by
  let _ := graphMetric Γ hΓ
  have hle (h : H) (u v : Y) : Γ.dist (h•u) (h•v)≤Γ.dist u v := by
    let f : Γ →g Γ := ⟨fun y=>h•y,fun ha=>(hAut h _ _).mpr ha⟩
    obtain ⟨p,hp⟩ := hΓ.exists_walk_length_eq_dist u v
    calc _ ≤ (p.map f).length := SimpleGraph.dist_le _
         _ = _ := by rw [SimpleGraph.Walk.length_map,hp]
  apply Isometry.of_dist_eq
  intro u v
  change (Γ.dist (h•u) (h•v) : ℝ)=(Γ.dist u v : ℝ)
  congr 1
  apply le_antisymm (hle h u v)
  simpa only [inv_smul_smul] using hle h⁻¹ (h•u) (h•v)
end BassTrace.Sparse.GraphGeometry
end
end OAI
end

section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.PathChains
open Set Finset Oriented ChainHomotopy Paths Detector Sparse BarycentricChains Sparse.GraphGeometry
open scoped Classical Pointwise BassTrace.Detector
variable {G : Type} [Group G] [Countable G] {ι : Type} [Fintype ι]
lemma totalWeight_zero_of_finite_generators (hOMAStop1 : _root_.OMAStop1)
    (e : GroupMatrix (G := G) (ι := ι)) (he : e*e=e)
    (S : Finset G) (hS : ∀s∈S,s⁻¹∈S) (hgen : Subgroup.closure (S : Set G)=⊤)
    (heS : support e⊆S) (g : G) (hg : ¬IsOfFinOrder g) : totalWeight e g 0=0 := by
  let H := ActingGroup g
  let Y := Vertex g
  have : Countable Y := inferInstanceAs (Countable (Quotient (QuotientGroup.rightRel (Subgroup.zpowers g))))
  have : Countable H := inferInstanceAs (Countable (ActingGroup g))
  let _ : LinearOrder Y := linearOrderOfSTO WellOrderingRel
  let _ : LinearOrder (Y →₀ ℝ) := linearOrderOfSTO WellOrderingRel
  let D := max 2 S.card
  let M := volumeThreshold D
  let n := 2*(M+1)
  let K := pathSupport e g n
  let _ : Fact (∀(h : H) s,s∈K.faces → s.map (MulAction.toPerm h).toEmbedding∈K.faces) :=
    ⟨generatedComplex_invariant (topPaths e g n)⟩
  let act : MulAction H (SourceTop K n) := sourceTopAction K n (generatedComplex_invariant (topPaths e g n))
  let _ : Finite (MulAction.orbitRel.Quotient H (SourceTop K n)) :=
    by
      convert generatedTop_finite (H := H) (topPaths e g n) n (fun _ ht=>topPaths_card e g n ht) using 1
      congr 3
      dsimp only [act]
      congr 1
      exact Subsingleton.elim _ _
  let Γ := supportGraph g S hS
  have hΓ : Γ.Connected := supportGraph_connected g S hS hgen
  have hAut : ∀(h : H) u v,Γ.Adj (h•u) (h•v) ↔ Γ.Adj u v := supportGraph_smul g S hS
  have hK := pathSupport_pure e g S hS heS n
  obtain ⟨β,hβ,hβc,hβl⟩ := exists_complex_beta g hg
  let ψ := cosetCocycle g (M+1) β
  have hInv : (augmentedComplex K).IsInvariant (H := H) := augmentedComplex_invariant
  have hinv (h : H) (c : Degree Y (n+1)) : ψ (relabel (n+1) (fun y=>h•y) c)=ψ c := by
    induction h using Quotient.inductionOn with | _ h =>
      exact cosetCocycle_invariant g (M+1) β hβc hβl h c
  let c : (augmentedComplex K).chains (n+1) := ⟨liftPath e g n,liftPath_mem e g n⟩
  have hv : ψ c=0 := sparse_vanishing (hOMAStop1 := hOMAStop1) (H := H) (X := FreeParameter.Space H)
    Γ hΓ hAut (graphMetric_action_isometry Γ hΓ hAut)
    (by dsimp [n]; omega) hK (FreeParameter.probability H) (FreeParameter.probability_preserving H)
    D (le_max_left _ _) (fun v=>by simpa only [SimpleGraph.card_neighborSet_eq_degree] using
      (supportGraph_degree_le g S hS v).trans (le_max_right 2 _))
    (by dsimp [n,M]; omega)
    (generatedReps (topPaths e g n)) (fun _ hs=>generatedReps_mem _ hs)
    (fun _ hs=>generatedReps_complete _ hs) (project g 1) ψ hinv
    (cosetCocycle_closed g (M+1) β hβ) c (internal_path_cycle e he g M hInv)
  have hp : quotientCocycle g β hβc hβl (M+1) (pathChain e g (2*(M+1)))=0 := by
    rw [←liftPath_quotient]
    exact hv
  rw [quotientCocycle_pairing g β hβc hβl e he hβ (M+1)] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (inv_ne_zero (by norm_num)))
end BassTrace.PathChains
namespace BassTrace
open scoped Classical BigOperators
lemma classCoefficient_zero_finitely_generated (hOMAStop1 : _root_.OMAStop1) {G : Type} [Group G] [Countable G] [Group.FG G]
    {ι : Type} [Fintype ι] (e : Paths.GroupMatrix (G := G) (ι := ι))
    (he : e*e=e) (g : G) (hg : ¬IsOfFinOrder g) :
    classCoefficient g (Matrix.trace e)=0 := by
  obtain ⟨S,hS,hgen,heS⟩ := exists_symmetric_generators e
  rw [←totalWeight_eq_classCoefficient e he]
  exact PathChains.totalWeight_zero_of_finite_generators (hOMAStop1 := hOMAStop1) e he S hS hgen heS g hg
theorem bassTrace (hOMAStop1 : _root_.OMAStop1) {G : Type} [Group G] {q : ℕ}
    (e : Matrix (Fin q) (Fin q) (MonoidAlgebra ℂ G))
    (he : e*e=e) (g : G) (hg : ¬IsOfFinOrder g) :
    idempotentTraceCoefficient e g=0 := by
  let K := Subgroup.closure (Paths.support e : Set G)
  have hs : ∀s∈Paths.support e,s∈K := fun _ hs=>Subgroup.subset_closure hs
  let _ : Group.FG K := Group.closure_finset_fg (Paths.support e)
  let _ : Countable K := by
    dsimp [K]
    rw [FreeGroup.closure_eq_range]
    exact (MonoidHom.rangeRestrict_surjective _).countable
  let a := Matrix.trace (restrictMatrix K e)
  change classCoefficient g (Matrix.trace e)=0
  rw [←map_trace_restrict K e hs,classCoefficient_map_subgroup]
  apply sum_conjugacy_invariant_zero a (fun h=>IsConj (h : G) g)
  · intro h k hc
    have hc' := K.subtype.map_isConj hc
    exact ⟨fun hh=>hc'.symm.trans hh,fun hk=>hc'.trans hk⟩
  · intro h hh
    apply classCoefficient_zero_finitely_generated (hOMAStop1 := hOMAStop1) (restrictMatrix K e)
      (restrictMatrix_idempotent K e he hs) h
    intro ho
    exact hg (hh.isOfFinOrder (K.subtype.isOfFinOrder ho))
end BassTrace
end
end OAI
end

section
namespace OAI
open Set MeasureTheory
open Finset MeasureTheory intervalIntegral
noncomputable section
namespace BassTrace.K0
section
open scoped Classical BigOperators
end
section
open scoped Classical BigOperators
variable {G : Type*} [_root_.Group G]
lemma classTrace_apply (a : MonoidAlgebra ℂ G) (g : G) :
    classTrace a (ConjClasses.mk g)=classCoefficient g a := by
  unfold classTrace classCoefficient
  simp only [Finsupp.mapDomain,Finsupp.sum_apply,Finsupp.single_apply,
    ConjClasses.mk_eq_mk_iff_isConj]
end
open scoped Classical
end BassTrace.K0
end
end OAI
end

section
namespace OAI
open scoped Classical BigOperators
noncomputable section
namespace TorsionFreeBass
def TorsionFree (G : Type*) [Group G] : Prop := ∀ g : G, IsOfFinOrder g → g = 1
variable {G : Type} [Group G]
def augmentation : MonoidAlgebra ℂ G →+* ℂ :=
  (MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ)).toRingHom
lemma augmentation_apply (a : MonoidAlgebra ℂ G) :
    augmentation a = a.coeff.sum (fun _ z => z) := by
  simp [augmentation, MonoidAlgebra.lift_apply]
def canonicalTrace (a : MonoidAlgebra ℂ G) : ℂ := a.coeff 1
def matrixTrace {q : ℕ} (e : Matrix (Fin q) (Fin q) (MonoidAlgebra ℂ G)) : ℂ :=
  ∑ i, canonicalTrace (e i i)
lemma canonicalTrace_eq_classCoefficient (a : MonoidAlgebra ℂ G) :
    canonicalTrace a = BassTrace.classCoefficient 1 a := by
  simp [canonicalTrace, BassTrace.classCoefficient]
lemma matrixTrace_eq_classCoefficient {q : ℕ}
    (e : Matrix (Fin q) (Fin q) (MonoidAlgebra ℂ G)) :
    matrixTrace e = BassTrace.classCoefficient 1 (Matrix.trace e) := by
  simp [matrixTrace, Matrix.trace, Matrix.diag, canonicalTrace_eq_classCoefficient]
lemma classTrace_sum (a : MonoidAlgebra ℂ G) :
    (BassTrace.K0.classTrace a).sum (fun _ z => z) = augmentation a := by
  rw [augmentation_apply]
  simp [BassTrace.K0.classTrace, Finsupp.sum_mapDomain_index]
lemma matrix_trace_eq_augmentation (hOMAStop1 : _root_.OMAStop1) (hG : TorsionFree G) {q : ℕ}
    (e : Matrix (Fin q) (Fin q) (MonoidAlgebra ℂ G)) (he : e * e = e) :
    matrixTrace e = augmentation (Matrix.trace e) := by
  let tr := BassTrace.K0.classTrace (Matrix.trace e)
  have htr (c : ConjClasses G) (hc : c ≠ ConjClasses.mk 1) : tr c = 0 := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    rw [BassTrace.K0.classTrace_apply]
    apply BassTrace.bassTrace (hOMAStop1 := hOMAStop1) e he g
    intro hg
    exact hc (congrArg ConjClasses.mk (hG g hg))
  rw [matrixTrace_eq_classCoefficient, ← BassTrace.K0.classTrace_apply,
    ← classTrace_sum]
  symm
  apply Finsupp.sum_eq_single (ConjClasses.mk (1 : G))
  · intro c _ hc
    exact htr c hc
  · simp
end TorsionFreeBass
end
end OAI
end

section
namespace OAI
open scoped Classical BigOperators
noncomputable section
namespace TorsionFreeBass
variable {G : Type} [Group G]
lemma scalar_trace_eq_augmentation (hOMAStop1 : _root_.OMAStop1) (hG : TorsionFree G)
    (e : MonoidAlgebra ℂ G) (he : e * e = e) : canonicalTrace e = augmentation e := by
  let b : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℂ G) := fun _ _ => e
  have hb : b * b = b := by
    apply Matrix.ext
    intro i j
    change (∑ _ : Fin 1, e * e) = e
    simpa using he
  simpa [matrixTrace, Matrix.trace, Matrix.diag, b] using matrix_trace_eq_augmentation (hOMAStop1 := hOMAStop1) hG b hb
end TorsionFreeBass
end
end OAI
end

/-- Step H2 of reductions/Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.lean: sparse-chain
vanishing (taken as the hypothesis `hSV`) implies the scalar Bass trace identity for
torsion-free groups (OpenAI `OAI.TorsionFreeBass.scalar_trace_eq_augmentation`). -/
theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro hSV G _ hG e he
  have hT : OAI.TorsionFreeBass.TorsionFree G := by
    intro g hg
    by_contra h1
    first
    | exact hG g h1 hg
    | exact (isMulTorsionFree_iff_not_isOfFinOrder.mp hG) h1 hg
    | (haveI := hG; exact not_isOfFinOrder_of_isMulTorsionFree h1 hg)
  exact OAI.TorsionFreeBass.scalar_trace_eq_augmentation (hOMAStop1 := hSV) hT e he.eq
