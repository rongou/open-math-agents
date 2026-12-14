import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Continuous Cohomology of Profinite Groups and Tensor Products

Formalization of MathOverflow 46756:
For a profinite group `G`, a finite-rank free `ℤ_[p]`-module `A` with a continuous `G`-action,
and an arbitrary `ℤ_[p]`-module `B` (with trivial `G`-action), the natural isomorphism
`H^i_cont(G, A ⊗ B) ≃ H^i_cont(G, A) ⊗ B` fails in general, but holds whenever `B` is
a finite-rank free `ℤ_[p]`-module.
-/

namespace OMA.S_mo_46756

noncomputable section

instance instTensorTop (R A B : Type) [CommRing R] [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [AddCommGroup B] [Module R B] :
    TopologicalSpace (TensorProduct R A B) :=
  ⨅ (φ : B →ₗ[R] R), TopologicalSpace.induced
    (fun x => (TensorProduct.rid R A) (LinearMap.lTensor A φ x)) inferInstance

instance instIsTopologicalAddGroupTensorTop (R A B : Type) [CommRing R] [AddCommGroup A]
    [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A] [AddCommGroup B] [Module R B] :
    @IsTopologicalAddGroup (TensorProduct R A B) (instTensorTop R A B) _ := by
  let _ : TopologicalSpace (TensorProduct R A B) := instTensorTop R A B
  refine { continuous_add := ?_, continuous_neg := ?_ }
  · rw [continuous_iInf_rng]
    intro φ
    rw [continuous_induced_rng]
    change Continuous fun p : TensorProduct R A B × TensorProduct R A B =>
      (TensorProduct.rid R A) (LinearMap.lTensor A φ (p.1 + p.2))
    have hfn : (fun p : TensorProduct R A B × TensorProduct R A B =>
        (TensorProduct.rid R A) (LinearMap.lTensor A φ (p.1 + p.2))) =
        fun p => (TensorProduct.rid R A) (LinearMap.lTensor A φ p.1) +
          (TensorProduct.rid R A) (LinearMap.lTensor A φ p.2) := by
      ext ⟨x, y⟩; simp [map_add]
    rw [hfn]
    have h1 : Continuous (fun x : TensorProduct R A B =>
        (TensorProduct.rid R A) (LinearMap.lTensor A φ x)) :=
      continuous_iInf_dom (i := φ) continuous_induced_dom
    exact (h1.comp continuous_fst).add (h1.comp continuous_snd)
  · rw [continuous_iInf_rng]
    intro φ
    rw [continuous_induced_rng]
    change Continuous fun x : TensorProduct R A B =>
      (TensorProduct.rid R A) (LinearMap.lTensor A φ (-x))
    have hfn : (fun x : TensorProduct R A B =>
        (TensorProduct.rid R A) (LinearMap.lTensor A φ (-x))) =
        fun x => -((TensorProduct.rid R A) (LinearMap.lTensor A φ x)) := by
      ext x; simp [map_neg]
    rw [hfn]
    have h1 : Continuous (fun x : TensorProduct R A B =>
        (TensorProduct.rid R A) (LinearMap.lTensor A φ x)) :=
      continuous_iInf_dom (i := φ) continuous_induced_dom
    exact h1.neg

instance instContinuousConstSMulTensorTop (R A B : Type) [CommRing R] [AddCommGroup A]
    [Module R A] [TopologicalSpace A] [ContinuousConstSMul R A] [AddCommGroup B] [Module R B] :
    @ContinuousConstSMul R (TensorProduct R A B) (instTensorTop R A B) _ := by
  let _ : TopologicalSpace (TensorProduct R A B) := instTensorTop R A B
  refine ⟨fun r => ?_⟩
  rw [continuous_iInf_rng]
  intro φ
  rw [continuous_induced_rng]
  change Continuous fun x : TensorProduct R A B =>
    (TensorProduct.rid R A) (LinearMap.lTensor A φ (r • x))
  have hfn : (fun x : TensorProduct R A B =>
      (TensorProduct.rid R A) (LinearMap.lTensor A φ (r • x))) =
      fun x => r • (TensorProduct.rid R A) (LinearMap.lTensor A φ x) := by
    ext x; simp [map_smul]
  rw [hfn]
  have h1 : Continuous (fun x : TensorProduct R A B =>
      (TensorProduct.rid R A) (LinearMap.lTensor A φ x)) :=
    continuous_iInf_dom (i := φ) continuous_induced_dom
  exact h1.const_smul r

instance instTensorDistribMulAction (G R A B : Type) [CommRing R] [Group G]
    [AddCommGroup A] [Module R A] [DistribMulAction G A] [SMulCommClass G R A]
    [AddCommGroup B] [Module R B] :
    DistribMulAction G (TensorProduct R A B) where
  smul g x := LinearMap.rTensor B (DistribSMul.toLinearMap R A g) x
  one_smul x := by
    change LinearMap.rTensor B (DistribSMul.toLinearMap R A (1 : G)) x = x
    have h : DistribSMul.toLinearMap R A (1 : G) = LinearMap.id := by
      ext a
      exact one_smul G a
    rw [h, LinearMap.rTensor_id]
    rfl
  mul_smul g₁ g₂ x := by
    change LinearMap.rTensor B (DistribSMul.toLinearMap R A (g₁ * g₂)) x =
      LinearMap.rTensor B (DistribSMul.toLinearMap R A g₁)
        (LinearMap.rTensor B (DistribSMul.toLinearMap R A g₂) x)
    have h : DistribSMul.toLinearMap R A (g₁ * g₂) =
        (DistribSMul.toLinearMap R A g₁).comp (DistribSMul.toLinearMap R A g₂) := by
      ext a
      exact mul_smul g₁ g₂ a
    rw [h, LinearMap.rTensor_comp]
    rfl
  smul_zero g := map_zero _
  smul_add g x y := map_add _ x y

instance instTensorSMulCommClass (G R A B : Type) [CommRing R] [Group G]
    [AddCommGroup A] [Module R A] [DistribMulAction G A] [SMulCommClass G R A]
    [AddCommGroup B] [Module R B] :
    @SMulCommClass G R (TensorProduct R A B) (instTensorDistribMulAction G R A B).toSMul _ := by
  let _ := instTensorDistribMulAction G R A B
  refine ⟨fun g r x => ?_⟩
  change LinearMap.rTensor B (DistribSMul.toLinearMap R A g) (r • x) =
    r • LinearMap.rTensor B (DistribSMul.toLinearMap R A g) x
  exact map_smul _ r x

instance instContinuousSMulTensorTop (G R A B : Type) [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup A] [Module R A] [DistribMulAction G A] [SMulCommClass G R A]
    [TopologicalSpace A] [ContinuousSMul G A] [AddCommGroup B] [Module R B] :
    @ContinuousSMul G (TensorProduct R A B) (instTensorDistribMulAction G R A B).toSMul
      inferInstance (instTensorTop R A B) := by
  let _ := instTensorDistribMulAction G R A B
  let _ : TopologicalSpace (TensorProduct R A B) := instTensorTop R A B
  refine ⟨?_⟩
  rw [continuous_iInf_rng]
  intro φ
  rw [continuous_induced_rng]
  change Continuous fun p : G × TensorProduct R A B =>
    (TensorProduct.rid R A) (LinearMap.lTensor A φ (p.1 • p.2))
  have hfn : (fun p : G × TensorProduct R A B =>
      (TensorProduct.rid R A) (LinearMap.lTensor A φ (p.1 • p.2))) =
      fun p : G × TensorProduct R A B =>
        p.1 • (TensorProduct.rid R A) (LinearMap.lTensor A φ p.2) := by
    ext ⟨g, x⟩
    induction x using TensorProduct.induction_on with
    | zero => simp [smul_zero]
    | tmul a b =>
      change (TensorProduct.rid R A) (LinearMap.lTensor A φ ((g • a) ⊗ₜ[R] b)) =
        g • (TensorProduct.rid R A) (LinearMap.lTensor A φ (a ⊗ₜ[R] b))
      simp [smul_comm g (φ b) a]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hfn]
  have h1 : Continuous (fun x : TensorProduct R A B =>
      (TensorProduct.rid R A) (LinearMap.lTensor A φ x)) :=
    continuous_iInf_dom (i := φ) continuous_induced_dom
  exact continuous_fst.smul (h1.comp continuous_snd)

def contCochains (G R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (n : ℕ) : Submodule R ((Fin n → G) → M) where
  carrier := { f | Continuous f }
  add_mem' hf hg := hf.add hg
  zero_mem' := continuous_const
  smul_mem' r _ hf := hf.const_smul r

def faceMap {G : Type} [Mul G] {n : ℕ} (k : Fin n) (g : Fin (n + 1) → G) : Fin n → G :=
  fun j => if (j : ℕ) < k then g j.castSucc else if (j : ℕ) = k then g k.castSucc * g k.succ else g j.succ

def contCoboundary (G R M : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [ContinuousSMul G M]
    (n : ℕ) : contCochains G R M n →ₗ[R] contCochains G R M (n + 1) where
  toFun f :=
    ⟨fun g => g 0 • f.1 (fun j => g j.succ) +
        (∑ k : Fin n, ((-1 : ℤ) ^ ((k : ℕ) + 1)) • f.1 (faceMap k g)) +
        ((-1 : ℤ) ^ (n + 1)) • f.1 (fun j => g j.castSucc), by
      refine ((continuous_apply 0).smul
        (f.2.comp (continuous_pi fun j : Fin n =>
          (continuous_apply j.succ : Continuous fun g : Fin (n + 1) → G => g j.succ)))).add ?_ |>.add ?_
      · refine continuous_finsetSum Finset.univ fun k _ => ?_
        have hfm : Continuous (faceMap k : (Fin (n + 1) → G) → Fin n → G) := by
          refine continuous_pi fun j : Fin n => ?_
          by_cases h1 : (j : ℕ) < k
          · simp only [faceMap, h1, ↓reduceIte]
            exact (continuous_apply j.castSucc : Continuous fun g : Fin (n + 1) → G => g j.castSucc)
          · by_cases h2 : (j : ℕ) = k
            · have hj : j = k := Fin.ext h2
              subst hj
              simp only [faceMap, lt_irrefl, ↓reduceIte]
              exact (continuous_apply j.castSucc : Continuous fun g : Fin (n + 1) → G => g j.castSucc).mul
                (continuous_apply j.succ : Continuous fun g : Fin (n + 1) → G => g j.succ)
            · simp only [faceMap, h1, h2, ↓reduceIte]
              exact (continuous_apply j.succ : Continuous fun g : Fin (n + 1) → G => g j.succ)
        exact (f.2.comp hfm).const_smul ((-1 : ℤ) ^ ((k : ℕ) + 1))
      · exact (f.2.comp (continuous_pi fun j : Fin n =>
          (continuous_apply j.castSucc : Continuous fun g : Fin (n + 1) → G => g j.castSucc))).const_smul
            ((-1 : ℤ) ^ (n + 1))⟩
  map_add' f₁ f₂ := by
    ext g
    simp [smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    ext g
    simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply]
    rw [smul_add, smul_add, Finset.smul_sum]
    congr 1
    · congr 1
      · exact smul_comm (g 0) r _
      · refine Finset.sum_congr rfl fun k _ => ?_
        exact smul_comm ((-1 : ℤ) ^ ((k : ℕ) + 1)) r _
    · exact smul_comm ((-1 : ℤ) ^ (n + 1)) r _

abbrev cohomQuotient (G R M : Type) [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    [ContinuousSMul G M] (n : ℕ) : Type :=
  letI : AddCommGroup ↥(LinearMap.ker (contCoboundary G R M (n + 1))) :=
    Submodule.addCommGroup _
  letI : Module R ↥(LinearMap.ker (contCoboundary G R M (n + 1))) :=
    Submodule.module _
  @HasQuotient.Quotient
    (↥(LinearMap.ker (contCoboundary G R M (n + 1))))
    (Submodule R ↥(LinearMap.ker (contCoboundary G R M (n + 1))))
    (@Submodule.hasQuotient R _ CommRing.toRing _ _)
    ((LinearMap.range (contCoboundary G R M n)).comap
      (LinearMap.ker (contCoboundary G R M (n + 1))).subtype)

def contCohomology (G R M : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [ContinuousSMul G M] :
    ℕ → Type
  | 0 => ↥(LinearMap.ker (contCoboundary G R M 0))
  | n + 1 => cohomQuotient G R M n

instance instAddCommGroupContCohomology (G R M : Type) [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    [ContinuousSMul G M] : ∀ n : ℕ, AddCommGroup (contCohomology G R M n)
  | 0 => Submodule.addCommGroup _
  | n + 1 =>
      letI : AddCommGroup ↥(LinearMap.ker (contCoboundary G R M (n + 1))) :=
        Submodule.addCommGroup _
      letI : Module R ↥(LinearMap.ker (contCoboundary G R M (n + 1))) :=
        Submodule.module _
      inferInstanceAs (AddCommGroup (cohomQuotient G R M n))

instance instModuleContCohomology (G R M : Type) [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    [ContinuousSMul G M] : ∀ n : ℕ, Module R (contCohomology G R M n)
  | 0 => Submodule.module _
  | n + 1 =>
      letI : AddCommGroup ↥(LinearMap.ker (contCoboundary G R M (n + 1))) :=
        Submodule.addCommGroup _
      letI : Module R ↥(LinearMap.ker (contCoboundary G R M (n + 1))) :=
        Submodule.module _
      inferInstanceAs (Module R (cohomQuotient G R M n))

noncomputable def contCohomologyTensor (G : Type) (p : ℕ) [Fact (Nat.Prime p)]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (A : Type) [AddCommGroup A] [Module (PadicInt p) A]
    [DistribMulAction G A] [SMulCommClass G (PadicInt p) A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul (PadicInt p) A]
    [ContinuousSMul G A]
    (B : Type) [AddCommGroup B] [Module (PadicInt p) B] (i : ℕ) : Type :=
  @contCohomology G (PadicInt p) (TensorProduct (PadicInt p) A B) _ _ _ _ _ _
    (instTensorDistribMulAction G (PadicInt p) A B)
    (instTensorSMulCommClass G (PadicInt p) A B)
    (instTensorTop (PadicInt p) A B)
    (instIsTopologicalAddGroupTensorTop (PadicInt p) A B)
    (instContinuousConstSMulTensorTop (PadicInt p) A B)
    (instContinuousSMulTensorTop G (PadicInt p) A B) i

instance instAddCommGroupContCohomologyTensor (G : Type) (p : ℕ) [Fact (Nat.Prime p)]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (A : Type) [AddCommGroup A] [Module (PadicInt p) A]
    [DistribMulAction G A] [SMulCommClass G (PadicInt p) A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul (PadicInt p) A]
    [ContinuousSMul G A]
    (B : Type) [AddCommGroup B] [Module (PadicInt p) B] (i : ℕ) :
    AddCommGroup (contCohomologyTensor G p A B i) :=
  @instAddCommGroupContCohomology G (PadicInt p) (TensorProduct (PadicInt p) A B) _ _ _ _ _ _
    (instTensorDistribMulAction G (PadicInt p) A B)
    (instTensorSMulCommClass G (PadicInt p) A B)
    (instTensorTop (PadicInt p) A B)
    (instIsTopologicalAddGroupTensorTop (PadicInt p) A B)
    (instContinuousConstSMulTensorTop (PadicInt p) A B)
    (instContinuousSMulTensorTop G (PadicInt p) A B) i

instance instModuleContCohomologyTensor (G : Type) (p : ℕ) [Fact (Nat.Prime p)]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (A : Type) [AddCommGroup A] [Module (PadicInt p) A]
    [DistribMulAction G A] [SMulCommClass G (PadicInt p) A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul (PadicInt p) A]
    [ContinuousSMul G A]
    (B : Type) [AddCommGroup B] [Module (PadicInt p) B] (i : ℕ) :
    Module (PadicInt p) (contCohomologyTensor G p A B i) :=
  @instModuleContCohomology G (PadicInt p) (TensorProduct (PadicInt p) A B) _ _ _ _ _ _
    (instTensorDistribMulAction G (PadicInt p) A B)
    (instTensorSMulCommClass G (PadicInt p) A B)
    (instTensorTop (PadicInt p) A B)
    (instIsTopologicalAddGroupTensorTop (PadicInt p) A B)
    (instContinuousConstSMulTensorTop (PadicInt p) A B)
    (instContinuousSMulTensorTop G (PadicInt p) A B) i

/-- Main statement for MO 46756:
(1) In general, `H^i_cont(G, A ⊗ B)` is not isomorphic to `H^i_cont(G, A) ⊗ B` for an arbitrary
    `ℤ_[p]`-module `B`.
(2) If `B` is a finite-rank free `ℤ_[p]`-module, then `H^i_cont(G, A ⊗ B) ≃ H^i_cont(G, A) ⊗ B`
    for every profinite group `G`, every finite-rank free `ℤ_[p]`-module `A` with continuous
    `G`-action, and every `i : ℕ`. -/
theorem main :
    (∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (G : Type) (_ : TopologicalSpace G) (_ : CompactSpace G)
      (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Group G) (_ : IsTopologicalGroup G)
      (A : Type) (_ : AddCommGroup A) (_ : Module (PadicInt p) A) (_ : Module.Free (PadicInt p) A)
      (_ : Module.Finite (PadicInt p) A) (_ : DistribMulAction G A) (_ : SMulCommClass G (PadicInt p) A)
      (_ : TopologicalSpace A) (_ : IsTopologicalAddGroup A) (_ : ContinuousConstSMul (PadicInt p) A)
      (_ : ContinuousSMul G A) (B : Type) (_ : AddCommGroup B) (_ : Module (PadicInt p) B) (i : ℕ),
      IsEmpty (contCohomologyTensor G p A B i ≃ₗ[PadicInt p]
        TensorProduct (PadicInt p) (contCohomology G (PadicInt p) A i) B)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
      [TotallyDisconnectedSpace G] [Group G] [IsTopologicalGroup G]
      (A : Type) [AddCommGroup A] [Module (PadicInt p) A] [Module.Free (PadicInt p) A]
      [Module.Finite (PadicInt p) A] [DistribMulAction G A] [SMulCommClass G (PadicInt p) A]
      [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul (PadicInt p) A]
      [ContinuousSMul G A]
      (B : Type) [AddCommGroup B] [Module (PadicInt p) B] [Module.Free (PadicInt p) B]
      [Module.Finite (PadicInt p) B] (i : ℕ),
      Nonempty (contCohomologyTensor G p A B i ≃ₗ[PadicInt p]
        TensorProduct (PadicInt p) (contCohomology G (PadicInt p) A i) B)) := by
  sorry

end

end OMA.S_mo_46756
