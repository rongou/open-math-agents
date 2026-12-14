import OMAStatements.S_mo_421579
import Mathlib.GroupTheory.Transfer

/- Crux. For every F with Field, CharZero, ValuativeRel, TopologicalSpace and
IsNonarchimedeanLocalField instances, every Hausdorff topological group G,
every n : ℕ, every surjective covering homomorphism π : G →* SL2 F with
finite central kernel Z of cardinality n, every injective ε : Z →* ℂˣ,
every continuous homomorphism s : iwahori F →* G with π.comp s equal to
the subgroup inclusion, and every compact open subgroup K of G, put
C = compactInduction s hZ ε and Q = Coinvariants (C.ρ.comp K.subtype).
There exists a finite set S of vectors of Q such that the ℂ-linear span
of { T_K x | x ∈ S, T : Intertwiners C C } equals Q, where T_K is the
linear map of K-coinvariants induced by T. -/

namespace OMA
open OMA.S_mo_421579
open scoped ValuativeRel

universe u

section CentralCover

variable {G H : Type u} [Group G] [Group H]
variable (π : G →* H) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)

private theorem kernel_pow_card {z : G} (hz : z ∈ π.ker) :
    z ^ Nat.card π.ker = 1 := by
  have h : (⟨z, hz⟩ : π.ker) ^ Nat.card π.ker = 1 := pow_card_eq_one'
  exact congrArg Subtype.val h

include hZ in
private theorem central_difference {g h : G} (hgh : π g = π h) :
    g * h⁻¹ ∈ Subgroup.center G := by
  apply hZ
  simp [MonoidHom.mem_ker, hgh]

include hZ in
private theorem pow_kernel_card_eq {g h : G} (hgh : π g = π h) :
    g ^ Nat.card π.ker = h ^ Nat.card π.ker := by
  let z := g * h⁻¹
  have hz : z ∈ π.ker := by simp [z, MonoidHom.mem_ker, hgh]
  have hc : Commute z h := (Subgroup.mem_center_iff.mp (hZ hz) h).symm
  calc
    g ^ Nat.card π.ker = (z * h) ^ Nat.card π.ker := by simp [z, mul_assoc]
    _ = z ^ Nat.card π.ker * h ^ Nat.card π.ker := hc.mul_pow _
    _ = h ^ Nat.card π.ker := by rw [kernel_pow_card π hz, one_mul]

include hZ in
private theorem commute_of_lift_of_pow {g g₀ h : G}
    (hg : π g = π (g₀ ^ Nat.card π.ker)) (hc : Commute (π h) (π g₀)) :
    Commute g h := by
  have hconj : π (h * g₀ * h⁻¹) = π g₀ := by
    simp only [map_mul, map_inv]
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hpow := pow_kernel_card_eq π hZ hconj
  rw [conj_pow] at hpow
  have hcomm : h * g₀ ^ Nat.card π.ker = g₀ ^ Nat.card π.ker * h := by
    calc
      h * g₀ ^ Nat.card π.ker = (h * g₀ ^ Nat.card π.ker * h⁻¹) * h := by simp [mul_assoc]
      _ = _ := by rw [hpow]
  have hz := central_difference π hZ hg
  have h1 := Subgroup.mem_center_iff.mp hz h
  calc
    g * h = (g * (g₀ ^ Nat.card π.ker)⁻¹) * (g₀ ^ Nat.card π.ker * h) := by simp [mul_assoc]
    _ = ((g * (g₀ ^ Nat.card π.ker)⁻¹) * h) * g₀ ^ Nat.card π.ker := by
      simp only [mul_assoc, hcomm]
    _ = h * g := by rw [← h1]; simp [mul_assoc]

variable {F : Type u} [Field F] [CharZero F]
variable (hπsurj : Function.Surjective π)
variable (f : Multiplicative F →* H)

private theorem card_cast_ne_zero : (Nat.card π.ker : F) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := π.ker)).ne'

private noncomputable def rootChoice (x : F) : G :=
  (hπsurj (f (Multiplicative.ofAdd (x / (Nat.card π.ker : F))))).choose

private theorem rootChoice_map (x : F) :
    π (rootChoice π hπsurj f x) = f (Multiplicative.ofAdd (x / (Nat.card π.ker : F))) :=
  (hπsurj _).choose_spec

private theorem rootChoice_pow_map (x : F) :
    π (rootChoice π hπsurj f x ^ Nat.card π.ker) = f (Multiplicative.ofAdd x) := by
  rw [map_pow, rootChoice_map, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  congr 2
  exact mul_div_cancel₀ _ (card_cast_ne_zero π)

include hZ hπsurj in
private theorem lifts_of_root_commute (g h : G) (x y : F)
    (hg : π g = f (Multiplicative.ofAdd x))
    (hh : π h = f (Multiplicative.ofAdd y)) :
    Commute g h := by
  apply commute_of_lift_of_pow π hZ (hg.trans (rootChoice_pow_map π hπsurj f x).symm)
  rw [hh, rootChoice_map]
  exact (Commute.all _ _).map f

private noncomputable def rootLift : Multiplicative F →* G where
  toFun x := rootChoice π hπsurj f x.toAdd ^ Nat.card π.ker
  map_one' := by
    have he : π (rootChoice π hπsurj f (0 : F)) = π 1 := by simp [rootChoice_map]
    simpa using pow_kernel_card_eq π hZ he
  map_mul' x y := by
    change rootChoice π hπsurj f (x.toAdd + y.toAdd) ^ Nat.card π.ker =
      rootChoice π hπsurj f x.toAdd ^ Nat.card π.ker *
        rootChoice π hπsurj f y.toAdd ^ Nat.card π.ker
    rw [← (lifts_of_root_commute π hZ hπsurj f _ _ _ _
      (rootChoice_map π hπsurj f _) (rootChoice_map π hπsurj f _)).mul_pow]
    apply pow_kernel_card_eq π hZ
    rw [map_mul, rootChoice_map, rootChoice_map, rootChoice_map, add_div]
    exact f.map_mul _ _

private theorem rootLift_spec (x : Multiplicative F) :
    π (rootLift π hZ hπsurj f x) = f x :=
  rootChoice_pow_map π hπsurj f x.toAdd

private theorem rootLift_unique (f' : Multiplicative F →* G)
    (hf : π.comp f' = f) : f' = rootLift π hZ hπsurj f := by
  apply MonoidHom.ext
  intro x
  change f' x = rootChoice π hπsurj f x.toAdd ^ Nat.card π.ker
  have hh : (Multiplicative.ofAdd (x.toAdd / (Nat.card π.ker : F))) ^ Nat.card π.ker = x := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (card_cast_ne_zero (F := F) π)]
    rfl
  conv_lhs => rw [← hh, map_pow]
  apply pow_kernel_card_eq π hZ
  exact (DFunLike.congr_fun hf _).trans (rootChoice_map π hπsurj f _).symm

private theorem rootLift_conj (g : G) (f' : Multiplicative F →* H)
    (hf : ∀ x, π g * f x * (π g)⁻¹ = f' x) (x : Multiplicative F) :
    g * rootLift π hZ hπsurj f x * g⁻¹ = rootLift π hZ hπsurj f' x := by
  let lift := (MulAut.conj g).toMonoidHom.comp (rootLift π hZ hπsurj f)
  have hπlift : π.comp lift = f' := by
    apply MonoidHom.ext
    intro y
    change π (g * rootLift π hZ hπsurj f y * g⁻¹) = f' y
    simpa only [map_mul, map_inv, rootLift_spec] using hf y
  exact DFunLike.congr_fun (rootLift_unique π hZ hπsurj f' lift hπlift) x

include hZ in
private theorem lift_power_commute {g h : G} (hc : Commute (π h) (π g)) :
    Commute (g ^ Nat.card π.ker) h :=
  commute_of_lift_of_pow π hZ rfl hc

variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
variable [TopologicalSpace F] [IsTopologicalRing F]

private theorem rootLift_continuous (hπ : IsCoveringMap π)
    (hf : Continuous (fun x : F => f (Multiplicative.ofAdd x))) :
    Continuous (fun x : F => rootLift π hZ hπsurj f (Multiplicative.ofAdd x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let base (y : F) := f (Multiplicative.ofAdd (y / (Nat.card π.ker : F)))
  have hbase : Continuous base := hf.comp (continuous_id.div_const _)
  obtain ⟨g, hg⟩ := hπsurj (base x)
  obtain ⟨e, he, heq⟩ := hπ.isLocalHomeomorph g
  have ht : base x ∈ e.target := by
    rw [← hg]
    exact heq.symm ▸ e.map_source he
  have hc : ContinuousAt (fun y => e.symm (base y) ^ Nat.card π.ker) x :=
    (e.continuousAt_symm ht |>.comp hbase.continuousAt).pow _
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hbase.continuousAt.eventually_mem (e.open_target.mem_nhds ht)] with y hy
  apply pow_kernel_card_eq π hZ
  rw [rootChoice_map]
  change base y = π (e.symm (base y))
  exact (show π (e.symm (base y)) = base y by
    exact heq.symm ▸ e.right_inv hy).symm

end CentralCover

open Representation
open scoped TensorProduct MonoidAlgebra

section Smooth

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (V : Rep.{u} ℂ G)

private def vectorStabilizer (v : V) : Subgroup G where
  carrier := {g | V.ρ g v = v}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change V.ρ (a * b) v = v
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change V.ρ a⁻¹ v = v
    nth_rw 1 [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

private theorem smooth_of_open_fixed (v : V) (K : Subgroup G)
    (hK : IsOpen (K : Set G)) (hv : ∀ k ∈ K, V.ρ k v = v) :
    IsOpen {g : G | V.ρ g v = v} :=
  (vectorStabilizer V v).isOpen_of_openSubgroup (U := ⟨K, hK⟩) hv

private def smoothVectors : Submodule ℂ V where
  carrier := {v | IsOpen {g : G | V.ρ g v = v}}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    apply smooth_of_open_fixed V (v+w) (vectorStabilizer V v ⊓ vectorStabilizer V w) (hv.inter hw)
    intro g hg
    exact (map_add (V.ρ g) v w).trans (congrArg₂ (· + ·) hg.1 hg.2)
  smul_mem' a v hv := by
    apply smooth_of_open_fixed V (a • v) (vectorStabilizer V v) hv
    intro g hg
    exact (map_smul (V.ρ g) a v).trans (congrArg (a • ·) hg)

private theorem smul_mem_smoothVectors (g : G) {v : V} (hv : v ∈ smoothVectors V) :
    V.ρ g v ∈ smoothVectors V := by
  let K := (vectorStabilizer V v).comap (MulAut.conj g⁻¹).toMonoidHom
  have hK : IsOpen (K : Set G) := by
    change IsOpen ((fun k : G => g⁻¹ * k * g⁻¹⁻¹) ⁻¹' {k : G | V.ρ k v = v})
    exact (show IsOpen {k : G | V.ρ k v = v} from hv).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  apply smooth_of_open_fixed V _ K hK
  intro k hk
  change V.ρ (g⁻¹ * k * g⁻¹⁻¹) v = v at hk
  have heq := congrArg (V.ρ g) hk
  simpa only [inv_inv, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    using heq

end Smooth

section Cyclic

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G) (ε : Z →* ℂˣ)

private noncomputable abbrev inducingVector : compactInduction s hZ ε :=
  IndV.mk (liftedProduct s hZ) (scalarCharacter (B := B) ε) (1 : G) 1

set_option maxHeartbeats 700000 in
private theorem inducingVector_eigen (a : Z × B) :
    (compactInduction s hZ ε).ρ (liftedProduct s hZ a) (inducingVector s hZ ε) =
      (ε a.1 : ℂ) • inducingVector s hZ ε := by
  let φ := liftedProduct s hZ
  let τ := scalarCharacter (B := B) ε
  change ind φ τ (φ a) (IndV.mk φ τ 1 1) = _
  rw [ind_mk, one_mul]
  let σ : Representation ℂ (Z × B) (MonoidAlgebra ℂ G) := (leftRegular ℂ G).comp φ
  have he := Coinvariants.mk_inv_tmul σ τ
    (MonoidAlgebra.single (1 : G) (1 : ℂ)) (1 : ℂ) a
  have hσ : σ a⁻¹ (MonoidAlgebra.single (1 : G) (1 : ℂ)) =
      MonoidAlgebra.single (φ a⁻¹) (1 : ℂ) := by
    change leftRegular ℂ G (φ a⁻¹) (MonoidAlgebra.single 1 1) = _
    simp
  rw [hσ] at he
  change Coinvariants.mk (σ.tprod τ)
      (MonoidAlgebra.single (φ a⁻¹) (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
    Coinvariants.mk (σ.tprod τ)
      (MonoidAlgebra.single (1 : G) (1 : ℂ) ⊗ₜ[ℂ] (τ a 1)) at he
  have hscalar : τ a 1 = (ε a.1 : ℂ) := by
    change (ε a.1 : ℂ) * 1 = _
    exact mul_one _
  change Coinvariants.mk (σ.tprod τ) (MonoidAlgebra.single ((φ a)⁻¹) 1 ⊗ₜ[ℂ] 1) =
    (ε a.1 : ℂ) • Coinvariants.mk (σ.tprod τ) (MonoidAlgebra.single (1 : G) 1 ⊗ₜ[ℂ] 1)
  rw [← map_smul, ← TensorProduct.tmul_smul]
  simpa only [map_inv, hscalar, smul_eq_mul, mul_one] using he

private theorem inducingVector_orbit {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f g : compactInduction s hZ ε →ₗ[ℂ] W)
    (h : ∀ x, f ((compactInduction s hZ ε).ρ x (inducingVector s hZ ε)) =
      g ((compactInduction s hZ ε).ρ x (inducingVector s hZ ε))) : f = g := by
  apply IndV.hom_ext
  intro x
  apply LinearMap.ext_ring
  change f (IndV.mk _ _ x 1) = g (IndV.mk _ _ x 1)
  have he := h x⁻¹
  change f (ind _ _ x⁻¹ (IndV.mk _ _ 1 1)) = g (ind _ _ x⁻¹ (IndV.mk _ _ 1 1)) at he
  rwa [ind_mk, inv_inv, one_mul] at he

private theorem inducingVector_span :
    Submodule.span ℂ (Set.range fun g : G =>
      (compactInduction s hZ ε).ρ g (inducingVector s hZ ε)) = ⊤ := by
  let N := Submodule.span ℂ (Set.range fun g : G =>
    (compactInduction s hZ ε).ρ g (inducingVector s hZ ε))
  have heq : N.mkQ = 0 := by
    apply inducingVector_orbit s hZ ε
    intro g
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self g))
  exact top_unique fun v _ => (Submodule.Quotient.mk_eq_zero N).mp
    (congrArg (fun f => f v) heq)

variable [IsTopologicalGroup G]

private theorem compactInduction_smooth (hs : IsOpen (s.range : Set G)) :
    isSmooth (compactInduction s hZ ε) := by
  let C := compactInduction s hZ ε
  have hseed : inducingVector s hZ ε ∈ smoothVectors C := by
    apply smooth_of_open_fixed C _ s.range hs
    rintro k ⟨b, rfl⟩
    simpa [liftedProduct] using inducingVector_eigen s hZ ε ((1 : Z), b)
  have hle : ⊤ ≤ smoothVectors C := by
    rw [← inducingVector_span s hZ ε, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact smul_mem_smoothVectors C g hseed
  intro v
  exact hle (Submodule.mem_top (R := ℂ))

private theorem compactInduction_genuine : isGenuine ε (compactInduction s hZ ε) := by
  let C := compactInduction s hZ ε
  intro z
  have hc : ∀ (g : G), Commute z.val g :=
    fun g => (Subgroup.mem_center_iff.mp (hZ z.property) g).symm
  have he := inducingVector_eigen s hZ ε (z, (1 : B))
  have hz : C.ρ z.val (inducingVector s hZ ε) = (ε z : ℂ) • inducingVector s hZ ε := by
    simpa [liftedProduct] using he
  have H : C.ρ z.val = (ε z : ℂ) • LinearMap.id := by
    apply inducingVector_orbit s hZ ε
    intro g
    rw [← Module.End.mul_apply, ← map_mul, (hc g).eq, map_mul, Module.End.mul_apply,
      hz, map_smul]
    rfl
  exact fun v => congrArg (fun (f : Module.End ℂ C) => f v) H

end Cyclic

section Frobenius

open scoped MonoidAlgebra TensorProduct

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G) (ε : Z →* ℂˣ)
variable {V : Rep.{u} ℂ G}

private noncomputable def characterLinearMap (v : V) : ℂ[G] ⊗[ℂ] ℂ →ₗ[ℂ] V :=
  TensorProduct.lift ((Finsupp.lift (ℂ →ₗ[ℂ] V) ℂ G fun g =>
    LinearMap.toSpanSingleton ℂ V (V.ρ g⁻¹ v)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap)

private theorem characterLinearMap_tmul (v : V) (g : G) (c d : ℂ) :
    characterLinearMap v (MonoidAlgebra.single g c ⊗ₜ[ℂ] d) =
      (c * d) • V.ρ g⁻¹ v := by
  simp [characterLinearMap, smul_smul]

private theorem characterLinearMap_invariant (v : V)
    (hv : ∀ a : Z × B, V.ρ (liftedProduct s hZ a) v = (ε a.1 : ℂ) • v)
    (a : Z × B) :
    characterLinearMap v ∘ₗ
        (Representation.tprod ((leftRegular ℂ G).comp (liftedProduct s hZ)) (scalarCharacter ε)) a =
      characterLinearMap v := by
  ext g
  simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
  have hscalar : scalarCharacter (B := B) ε a 1 = (ε a.1 : ℂ) := mul_one _
  have hinv : ((ε a.1⁻¹ : ℂˣ) : ℂ) * (ε a.1 : ℂ) = 1 := by
    rw [map_inv]
    exact Units.inv_mul _
  have hinv' := (mul_comm _ _).trans hinv
  simp [characterLinearMap_tmul, hscalar, mul_inv_rev, ← map_inv, map_mul, hv, smul_smul,
    mul_left_comm, mul_comm, ← mul_assoc, hinv, hinv']

private noncomputable def characterInductionLift (v : V)
    (hv : ∀ a : Z × B, V.ρ (liftedProduct s hZ a) v = (ε a.1 : ℂ) • v) :
    Intertwiners (compactInduction s hZ ε) V where
  toLinearMap := Coinvariants.lift _ (characterLinearMap v) (characterLinearMap_invariant s hZ ε v hv)
  isIntertwining' := by
    intro g
    let φ := liftedProduct s hZ
    let τ := scalarCharacter (B := B) ε
    let θ := Representation.tprod ((leftRegular ℂ G).comp φ) τ
    let f := Coinvariants.lift θ (characterLinearMap v) (characterLinearMap_invariant s hZ ε v hv)
    change f ∘ₗ ind φ τ g = V.ρ g ∘ₗ f
    apply IndV.hom_ext
    intro x
    apply LinearMap.ext_ring
    change f (ind φ τ g (IndV.mk φ τ x 1)) = V.ρ g (f (IndV.mk φ τ x 1))
    rw [ind_mk]
    change f (Coinvariants.mk θ (MonoidAlgebra.single (x * g⁻¹) 1 ⊗ₜ[ℂ] 1)) =
      V.ρ g (f (Coinvariants.mk θ (MonoidAlgebra.single x 1 ⊗ₜ[ℂ] 1)))
    simp only [f, Coinvariants.lift_mk, characterLinearMap_tmul, mul_inv_rev, inv_inv,
      mul_one, one_smul, map_mul, Module.End.mul_apply]

private theorem characterInductionLift_seed (v : V)
    (hv : ∀ a : Z × B, V.ρ (liftedProduct s hZ a) v = (ε a.1 : ℂ) • v) :
    characterInductionLift s hZ ε v hv (inducingVector s hZ ε) = v := by
  change (Coinvariants.lift _ (characterLinearMap v) (characterLinearMap_invariant s hZ ε v hv))
    (Coinvariants.mk _ (MonoidAlgebra.single (1 : G) 1 ⊗ₜ[ℂ] 1)) = v
  simp only [Coinvariants.lift_mk, characterLinearMap_tmul, inv_one, map_one,
    mul_one, one_smul, Module.End.one_apply]

private theorem characterInductionLift_orbit (v : V)
    (hv : ∀ a : Z × B, V.ρ (liftedProduct s hZ a) v = (ε a.1 : ℂ) • v) (g : G) :
    characterInductionLift s hZ ε v hv ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε)) =
      V.ρ g v := by
  exact (IntertwiningMap.isIntertwining _ _ _ g _).trans
    (congrArg (V.ρ g) (characterInductionLift_seed s hZ ε v hv))

private theorem characterInduction_ext (f g : Intertwiners (compactInduction s hZ ε) V)
    (h : f (inducingVector s hZ ε) = g (inducingVector s hZ ε)) : f = g := by
  apply IntertwiningMap.toLinearMap_injective
  apply inducingVector_orbit s hZ ε
  intro x
  change f ((compactInduction s hZ ε).ρ x _) = g ((compactInduction s hZ ε).ρ x _)
  rw [IntertwiningMap.isIntertwining, IntertwiningMap.isIntertwining, h]

end Frobenius


open Set Filter

section Iwahori

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem iwahori_mem_iff (g : SL2 F) :
    g ∈ iwahori F ↔ (∀ i j, ValuativeRel.valuation F (g.val i j) ≤ 1) ∧
      ValuativeRel.valuation F (g.val 1 0) < 1 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i j => (a.val i j).property,
      (Valuation.mem_maximalIdeal_iff F (ValuativeRel.valuation F)).mp ha⟩
  · rintro ⟨hi, h₁₀⟩
    let a : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun i j => ⟨g.val i j, hi i j⟩
    have ha : a.det = 1 := by
      apply Subtype.val_injective
      change (𝒪[F]).subtype a.det = (𝒪[F]).subtype 1
      rw [RingHom.map_det, map_one]
      exact g.property
    exact ⟨⟨a, ha⟩, (Valuation.mem_maximalIdeal_iff F (ValuativeRel.valuation F)).mpr h₁₀,
      Subtype.ext rfl⟩

private theorem iwahori_isOpen : IsOpen (iwahori F : Set (SL2 F)) := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  have hle : IsOpen {x : F | ValuativeRel.valuation F x ≤ 1} := by
    simpa [IsValuativeTopology.v_eq_valuation] using
      (Valued.isOpen_closedBall F (r := 1) one_ne_zero)
  have hlt : IsOpen {x : F | ValuativeRel.valuation F x < 1} := by
    simpa [IsValuativeTopology.v_eq_valuation] using (Valued.isOpen_ball F 1)
  have hentry (i j : Fin 2) : Continuous (fun g : SL2 F => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  convert (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => hle.preimage (hentry i j)).inter (hlt.preimage (hentry 1 0)) using 1
  ext g
  simpa using iwahori_mem_iff g

private theorem iwahori_isCompact : IsCompact (iwahori F : Set (SL2 F)) := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  have hc : IsCompact (Set.univ.pi fun _ : Fin 2 =>
      Set.univ.pi fun _ : Fin 2 => {x : F | ValuativeRel.valuation F x ≤ 1}) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have hlt : IsClosed {x : F | ValuativeRel.valuation F x < 1} := by
    simpa [IsValuativeTopology.v_eq_valuation] using (Valued.isClosed_ball F 1)
  have hentry : Continuous (fun g : SL2 F => g.val 1 0) :=
    (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
  have hcp : IsCompact ((Subtype.val : SL2 F → Matrix (Fin 2) (Fin 2) F) ⁻¹'
      (Set.univ.pi fun _ : Fin 2 =>
        Set.univ.pi fun _ : Fin 2 => {x : F | ValuativeRel.valuation F x ≤ 1})) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hc
  have heq : (iwahori F : Set (SL2 F)) =
      ((Subtype.val : SL2 F → Matrix (Fin 2) (Fin 2) F) ⁻¹'
        (Set.univ.pi fun _ : Fin 2 =>
          Set.univ.pi fun _ : Fin 2 => {x : F | ValuativeRel.valuation F x ≤ 1})) ∩
      (fun g : SL2 F => g.val 1 0) ⁻¹' {x | ValuativeRel.valuation F x < 1} := by
    ext g
    refine (iwahori_mem_iff g).trans ?_
    change _ ↔ (g.val ∈ Set.univ.pi (fun _ : Fin 2 =>
      Set.univ.pi fun _ : Fin 2 => {x : F | ValuativeRel.valuation F x ≤ 1})) ∧
        ValuativeRel.valuation F (g.val 1 0) < 1
    constructor
    · intro h
      exact ⟨Set.mem_univ_pi.mpr (fun i => Set.mem_univ_pi.mpr (fun j => h.1 i j)), h.2⟩
    · intro h
      exact ⟨fun i j => Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h.1 i) j, h.2⟩

  rw [heq]
  exact hcp.inter_right (hlt.preimage hentry)

end Iwahori

section Split

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] (π : G →* H) (B : Subgroup H)
  (s : B →* G) (hs : Continuous s) (hsπ : π.comp s = B.subtype)

include hs hsπ in
private theorem splitting_range_isOpen (hπ : IsCoveringMap π) (hB : IsOpen (B : Set H)) :
    IsOpen (s.range : Set G) := by
  obtain ⟨U, hU, h1, hinj⟩ := hπ.isLocalHomeomorph.isLocallyInjective (1 : G)
  have hV : IsOpen (Subtype.val '' (s ⁻¹' U) : Set H) :=
    hB.isOpenMap_subtype_val _ (hU.preimage hs)
  have hV1 : π 1 ∈ (Subtype.val '' (s ⁻¹' U) : Set H) := by
    refine ⟨1, ?_, by simp⟩
    simpa using h1
  apply s.range.isOpen_of_mem_nhds (g := (1 : G))
  apply mem_of_superset ((hV.preimage hπ.continuous).inter hU |>.mem_nhds ⟨hV1, h1⟩)
  intro x hx
  obtain ⟨b, hb, hbx⟩ := hx.1
  refine ⟨b, hinj hb hx.2 ?_⟩
  exact (DFunLike.congr_fun hsπ b).trans hbx

include hs in
private theorem splitting_range_isCompact (hB : IsCompact (B : Set H)) :
    IsCompact (s.range : Set G) := by
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  simpa only [MonoidHom.coe_range] using isCompact_range hs

end Split

section Bruhat

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private def upperRoot (x : F) : SL2 F := transvection zero_ne_one x
private def lowerRoot (x : F) : SL2 F := transvection one_ne_zero x

private theorem upperRoot_val (x : F) : (upperRoot x).val = !![1, x; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRoot, transvection_coe, Matrix.single]

private theorem lowerRoot_val (x : F) : (lowerRoot x).val = !![1, 0; x, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerRoot, transvection_coe, Matrix.single]

private theorem upperRoot_mem (x : F) (hx : ValuativeRel.valuation F x ≤ 1) :
    upperRoot x ∈ iwahori F := by
  simpa [iwahori_mem_iff, upperRoot_val, Fin.forall_fin_two]

private theorem lowerRoot_mem (x : F) (hx : ValuativeRel.valuation F x < 1) :
    lowerRoot x ∈ iwahori F := by
  simpa [iwahori_mem_iff, lowerRoot_val, Fin.forall_fin_two, hx.le, hx]

private theorem diagonal_mem (x : F) (hx : x ≠ 0) (hv : ValuativeRel.valuation F x = 1) :
    diag2 x hx ∈ iwahori F := by
  simp [iwahori_mem_iff, diag2_coe', Fin.forall_fin_two, hv]

private def antiDiagonal (x : F) (hx : x ≠ 0) : SL2 F :=
  ⟨!![0, x; -x⁻¹, 0], by simp [det_fin_two_of, mul_inv_cancel₀ hx]⟩

private theorem valuation_div_le {x y : F} (hy : y ≠ 0)
    (h : ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y) :
    ValuativeRel.valuation F (x / y) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (Valuation.pos_iff _ |>.mpr hy)]
  exact h

private theorem valuation_div_lt {x y : F} (hy : y ≠ 0)
    (h : ValuativeRel.valuation F x < ValuativeRel.valuation F y) :
    ValuativeRel.valuation F (x / y) < 1 := by
  rw [map_div₀, div_lt_one₀ (Valuation.pos_iff _ |>.mpr hy)]
  exact h

set_option maxHeartbeats 800000 in
private theorem iwahori_monomial_decomposition (g : SL2 F) :
    ∃ (k k' : iwahori F) (x : F) (hx : x ≠ 0),
      g = k.val * diag2 x hx * k'.val ∨ g = k.val * antiDiagonal x hx * k'.val := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  let v := ValuativeRel.valuation F
  have hdet : a * d - b * c = 1 := by
    simpa only [a, b, c, d, ← Matrix.det_fin_two] using g.property
  by_cases hc : v a ≤ v c ∧ v d ≤ v c
  · have hc0 : c ≠ 0 := by
      intro hz
      have ha0 : a = 0 := v.zero_iff.mp (le_antisymm (by simpa [hz] using hc.1) zero_le)
      simp [ha0, hz] at hdet
    refine ⟨⟨_, upperRoot_mem _ (valuation_div_le hc0 hc.1)⟩,
      ⟨_, upperRoot_mem _ (valuation_div_le hc0 hc.2)⟩, -c⁻¹, by simp [hc0], Or.inr ?_⟩
    apply Subtype.ext
    change g.val = (upperRoot (a / c)).val * (antiDiagonal _ _).val * (upperRoot (d / c)).val
    rw [upperRoot_val, upperRoot_val]
    change g.val = !![1, a / c; 0, 1] * !![0, -c⁻¹; -(-c⁻¹)⁻¹, 0] * !![1, d / c; 0, 1]
    rw [mul_fin_two, mul_fin_two]
    simp only [inv_neg, inv_inv, neg_neg, one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero]
    have he : b = a * (d / c) + -c⁻¹ := by
      field_simp [hc0]
      linear_combination -hdet
    rw [div_mul_cancel₀ a hc0, mul_div_cancel₀ d hc0, ← he]
    exact Matrix.eta_fin_two _
  · by_cases hb : v a < v b ∧ v d < v b
    · have hb0 : b ≠ 0 := fun hz => by simpa [hz] using hb.1
      refine ⟨⟨_, lowerRoot_mem _ (valuation_div_lt hb0 hb.2)⟩,
        ⟨_, lowerRoot_mem _ (valuation_div_lt hb0 hb.1)⟩, b, hb0, Or.inr ?_⟩
      apply Subtype.ext
      change g.val = (lowerRoot (d / b)).val * (antiDiagonal b hb0).val * (lowerRoot (a / b)).val
      rw [lowerRoot_val, lowerRoot_val]
      change g.val = !![1, 0; d / b, 1] * !![0, b; -b⁻¹, 0] * !![1, 0; a / b, 1]
      rw [mul_fin_two, mul_fin_two]
      simp only [one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero]
      have he : c = -b⁻¹ + d * (a / b) := by
        field_simp [hb0]
        linear_combination -hdet
      rw [mul_div_cancel₀ a hb0, div_mul_cancel₀ d hb0, ← he]
      exact Matrix.eta_fin_two _
    · by_cases had : v d ≤ v a
      · have hca : v c < v a := lt_of_not_ge (fun he => hc ⟨he,had.trans he⟩)
        have hba : v b ≤ v a := le_of_not_gt (fun he => hb ⟨he,had.trans_lt he⟩)
        have ha0 : a ≠ 0 := fun hz => by simpa [hz] using hca
        refine ⟨⟨_, lowerRoot_mem _ (valuation_div_lt ha0 hca)⟩,
          ⟨_, upperRoot_mem _ (valuation_div_le ha0 hba)⟩, a, ha0, Or.inl ?_⟩
        apply Subtype.ext
        change g.val = (lowerRoot (c / a)).val * (diag2 a ha0).val * (upperRoot (b / a)).val
        rw [lowerRoot_val, diag2_coe', upperRoot_val]
        rw [mul_fin_two, mul_fin_two]
        simp only [one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero]
        have he : d = c * (b / a) + a⁻¹ := by
          field_simp [ha0]
          linear_combination hdet
        rw [div_mul_cancel₀ c ha0, mul_div_cancel₀ b ha0, ← he]
        exact Matrix.eta_fin_two _
      · have had' := le_of_not_ge had
        have hcd : v c < v d := lt_of_not_ge (fun he => hc ⟨had'.trans he,he⟩)
        have hbd : v b ≤ v d := le_of_not_gt (fun he => hb ⟨had'.trans_lt he,he⟩)
        have hd0 : d ≠ 0 := fun hz => by simpa [hz] using hcd
        refine ⟨⟨_, upperRoot_mem _ (valuation_div_le hd0 hbd)⟩,
          ⟨_, lowerRoot_mem _ (valuation_div_lt hd0 hcd)⟩, d⁻¹, by simp [hd0], Or.inl ?_⟩
        apply Subtype.ext
        change g.val = (upperRoot (b / d)).val * (diag2 _ _).val * (lowerRoot (c / d)).val
        rw [upperRoot_val, diag2_coe', lowerRoot_val, inv_inv]
        rw [mul_fin_two, mul_fin_two]
        simp only [one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero]
        have he : a = d⁻¹ + b * (c / d) := by
          field_simp [hd0]
          linear_combination hdet
        rw [div_mul_cancel₀ b hd0, mul_div_cancel₀ c hd0, ← he]
        exact Matrix.eta_fin_two _

end Bruhat


section WeylPhase

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private def upperHom : Multiplicative F →* SL2 F where
  toFun x := upperRoot x.toAdd
  map_one' := by
    apply Subtype.ext
    rw [upperRoot_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Subtype.ext
    change (upperRoot (x.toAdd + y.toAdd)).val = (upperRoot x.toAdd).val * (upperRoot y.toAdd).val
    rw [upperRoot_val, upperRoot_val, upperRoot_val, mul_fin_two]
    simp [add_comm]

private def lowerHom : Multiplicative F →* SL2 F where
  toFun x := lowerRoot x.toAdd
  map_one' := by
    apply Subtype.ext
    rw [lowerRoot_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Subtype.ext
    change (lowerRoot (x.toAdd + y.toAdd)).val = (lowerRoot x.toAdd).val * (lowerRoot y.toAdd).val
    rw [lowerRoot_val, lowerRoot_val, lowerRoot_val, mul_fin_two]
    simp [add_comm]

variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)

private noncomputable abbrev upperLift (x : F) : G :=
  rootLift π hZ hπsurj upperHom (Multiplicative.ofAdd x)

private noncomputable abbrev lowerLift (x : F) : G :=
  rootLift π hZ hπsurj lowerHom (Multiplicative.ofAdd x)

private theorem upperLift_add (x y : F) :
    upperLift π hZ hπsurj (x + y) = upperLift π hZ hπsurj x * upperLift π hZ hπsurj y :=
  map_mul (rootLift π hZ hπsurj upperHom) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

private theorem lowerLift_add (x y : F) :
    lowerLift π hZ hπsurj (x + y) = lowerLift π hZ hπsurj x * lowerLift π hZ hπsurj y :=
  map_mul (rootLift π hZ hπsurj lowerHom) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

private theorem upperLift_neg (x : F) :
    upperLift π hZ hπsurj (-x) = (upperLift π hZ hπsurj x)⁻¹ :=
  map_inv (rootLift π hZ hπsurj upperHom) (Multiplicative.ofAdd x)

private theorem lowerLift_neg (x : F) :
    lowerLift π hZ hπsurj (-x) = (lowerLift π hZ hπsurj x)⁻¹ :=
  map_inv (rootLift π hZ hπsurj lowerHom) (Multiplicative.ofAdd x)

private noncomputable def weylLift (b : F) : G :=
  upperLift π hZ hπsurj b * lowerLift π hZ hπsurj (-b⁻¹) * upperLift π hZ hπsurj b

private theorem weylLift_map (b : F) (hb : b ≠ 0) :
    π (weylLift π hZ hπsurj b) = antiDiagonal b hb := by
  simp only [weylLift, map_mul, rootLift_spec]
  apply Subtype.ext
  change (upperRoot b).val * (lowerRoot (-b⁻¹)).val * (upperRoot b).val = !![0, b; -b⁻¹, 0]
  rw [upperRoot_val, lowerRoot_val, mul_fin_two, mul_fin_two]
  simp [hb]

private def rootScale (c : F) : Multiplicative F →* Multiplicative F where
  toFun x := Multiplicative.ofAdd (c * x.toAdd)
  map_one' := by change Multiplicative.ofAdd (c * 0) = Multiplicative.ofAdd 0; rw [mul_zero]
  map_mul' x y := by
    change Multiplicative.ofAdd (c * (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd (c * x.toAdd + c * y.toAdd)
    rw [mul_add]

private theorem weylLift_upper_conj (b : F) (hb : b ≠ 0) (x : F) :
    weylLift π hZ hπsurj b * upperLift π hZ hπsurj x * (weylLift π hZ hπsurj b)⁻¹ =
      lowerLift π hZ hπsurj ((-b⁻¹ * b⁻¹) * x) := by
  let φ := rootScale (-b⁻¹ * b⁻¹)
  have h := rootLift_conj π hZ hπsurj upperHom (weylLift π hZ hπsurj b)
    (lowerHom.comp φ) (by
      intro y
      rw [weylLift_map π hZ hπsurj b hb]
      apply Subtype.ext
      change !![0, b; -b⁻¹, 0] * (upperRoot y.toAdd).val * ((antiDiagonal b hb)⁻¹).val =
        (lowerRoot ((-b⁻¹ * b⁻¹) * y.toAdd)).val
      rw [upperRoot_val, lowerRoot_val, SL2_inv_expl]
      change !![0, b; -b⁻¹, 0] * !![1, y.toAdd; 0, 1] * !![0, -b; -(-b⁻¹), 0] = _
      rw [mul_fin_two, mul_fin_two]
      simp [hb]
      ring_nf) (Multiplicative.ofAdd x)
  have he : (rootLift π hZ hπsurj lowerHom).comp φ =
      rootLift π hZ hπsurj (lowerHom.comp φ) := by
    apply rootLift_unique π hZ hπsurj
    apply MonoidHom.ext
    intro y
    exact rootLift_spec π hZ hπsurj lowerHom (φ y)
  rw [← he] at h
  exact h

private theorem weylLift_ratio (b u₀ : F) (hb : b ≠ 0) (hu : u₀ ≠ 0) :
    weylLift π hZ hπsurj (u₀ * b) * (weylLift π hZ hπsurj b)⁻¹ =
      upperLift π hZ hπsurj (u₀ * b) *
        lowerLift π hZ hπsurj ((1 - u₀⁻¹) * b⁻¹) *
        upperLift π hZ hπsurj (-b) *
        lowerLift π hZ hπsurj (-(u₀ - 1) * b⁻¹) := by
  let W := weylLift π hZ hπsurj b
  let U := upperLift π hZ hπsurj
  let L := lowerLift π hZ hπsurj
  let a := (u₀ - 1) * b
  let c := (1 - u₀⁻¹) * b⁻¹
  have haa : b + a = u₀ * b := by dsimp [a]; ring
  have hcc : c + -b⁻¹ = -(u₀ * b)⁻¹ := by simp only [_root_.mul_inv_rev]; dsimp [c]; ring
  have hroot : (-b⁻¹ * b⁻¹) * a = -(u₀ - 1) * b⁻¹ := by
    dsimp [a]
    field_simp
    <;> ring
  have hconj : W * U a * W⁻¹ = L (-(u₀ - 1) * b⁻¹) := by
    rw [← hroot]
    exact weylLift_upper_conj π hZ hπsurj b hb a
  change weylLift π hZ hπsurj (u₀ * b) * W⁻¹ =
    U (u₀ * b) * L c * U (-b) * L (-(u₀ - 1) * b⁻¹)
  calc
    _ = U (u₀ * b) * (L c * L (-b⁻¹)) * (U b * U a) * W⁻¹ := by
      rw [← lowerLift_add, ← upperLift_add, hcc, haa, weylLift]
    _ = U (u₀ * b) * L c * (U b)⁻¹ * (W * U a * W⁻¹) := by
      dsimp [W, U, L, weylLift]
      group
    _ = _ := by
      rw [hconj]
      have hneg : U (-b) = (U b)⁻¹ := upperLift_neg π hZ hπsurj b
      rw [hneg]

end WeylPhase

section PhaseCancel

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem antiDiagonal_ratio (b u₀ : F) (hb : b ≠ 0) (hu : u₀ ≠ 0) :
    antiDiagonal (u₀ * b) (mul_ne_zero hu hb) * (antiDiagonal b hb)⁻¹ = diag2 u₀ hu := by
  apply Subtype.ext
  change !![0, u₀ * b; -(u₀ * b)⁻¹, 0] * ((antiDiagonal b hb)⁻¹).val = _
  rw [SL2_inv_expl, diag2_coe']
  change !![0, u₀ * b; -(u₀ * b)⁻¹, 0] * !![0, -b; -(-b⁻¹), 0] = _
  rw [mul_fin_two]
  simp [_root_.mul_inv_rev, hb]
  field_simp

variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

private noncomputable abbrev splitUpper (x : F) (hx : ValuativeRel.valuation F x ≤ 1) : G :=
  s ⟨upperRoot x, upperRoot_mem _ hx⟩

private noncomputable abbrev splitLower (x : F) (hx : ValuativeRel.valuation F x < 1) : G :=
  s ⟨lowerRoot x, lowerRoot_mem _ hx⟩

private noncomputable abbrev splitDiagonal (x : F) (hx : x ≠ 0)
    (hv : ValuativeRel.valuation F x = 1) : G :=
  s ⟨diag2 x hx, diagonal_mem x hx hv⟩

private noncomputable def upperDefect (x : F) (hx : ValuativeRel.valuation F x ≤ 1) : G :=
  splitUpper s x hx * (upperLift π hZ hπsurj x)⁻¹

include hsπ in
private theorem upperDefect_central (x : F) (hx : ValuativeRel.valuation F x ≤ 1) :
    upperDefect π hZ hπsurj s x hx ∈ Subgroup.center G := by
  apply central_difference π hZ
  exact (DFunLike.congr_fun hsπ ⟨upperRoot x, upperRoot_mem _ hx⟩).trans
    (rootLift_spec π hZ hπsurj upperHom (Multiplicative.ofAdd x)).symm

include hsπ in
private theorem weylLift_principal_unit_phase
    (b u₀ : F) (hb : b ≠ 0) (hu : u₀ ≠ 0) (hvu : ValuativeRel.valuation F u₀ = 1)
    (hvb : ValuativeRel.valuation F b ≤ 1)
    (hvub : ValuativeRel.valuation F (u₀ * b) ≤ 1)
    (hc : ValuativeRel.valuation F ((1 - u₀⁻¹) * b⁻¹) < 1)
    (hd : ValuativeRel.valuation F (-(u₀ - 1) * b⁻¹) < 1)
    (hL : ∀ (x : F) (hx : ValuativeRel.valuation F x < 1),
      splitLower s x hx = lowerLift π hZ hπsurj x) :
    upperDefect π hZ hπsurj s (u₀ * b) hvub *
        (weylLift π hZ hπsurj (u₀ * b) * (weylLift π hZ hπsurj b)⁻¹) =
      upperDefect π hZ hπsurj s b hvb * splitDiagonal s u₀ hu hvu := by
  let a : iwahori F := ⟨upperRoot (u₀ * b), upperRoot_mem _ hvub⟩
  let b' : iwahori F := ⟨upperRoot b, upperRoot_mem _ hvb⟩
  let c : iwahori F := ⟨lowerRoot ((1 - u₀⁻¹) * b⁻¹), lowerRoot_mem _ hc⟩
  let d : iwahori F := ⟨lowerRoot (-(u₀ - 1) * b⁻¹), lowerRoot_mem _ hd⟩
  let t : iwahori F := ⟨diag2 u₀ hu, diagonal_mem _ hu hvu⟩
  have hbase : a * c * b'⁻¹ * d = t := by
    apply Subtype.ext
    change upperRoot (u₀ * b) * lowerRoot ((1 - u₀⁻¹) * b⁻¹) *
        (upperRoot b)⁻¹ * lowerRoot (-(u₀ - 1) * b⁻¹) = diag2 u₀ hu
    have hmap := congrArg π (weylLift_ratio π hZ hπsurj b u₀ hb hu)
    simp only [map_mul, map_inv, weylLift_map π hZ hπsurj _ hb,
      weylLift_map π hZ hπsurj _ (mul_ne_zero hu hb), rootLift_spec] at hmap
    change antiDiagonal (u₀ * b) (mul_ne_zero hu hb) * (antiDiagonal b hb)⁻¹ =
      upperRoot (u₀ * b) * lowerRoot ((1 - u₀⁻¹) * b⁻¹) *
        upperRoot (-b) * lowerRoot (-(u₀ - 1) * b⁻¹) at hmap
    have hneg : upperRoot (-b) = (upperRoot b)⁻¹ :=
      map_inv (upperHom (F := F)) (Multiplicative.ofAdd b)
    rw [hneg, antiDiagonal_ratio b u₀ hb hu] at hmap
    exact hmap.symm
  rw [weylLift_ratio π hZ hπsurj b u₀ hb hu, upperLift_neg, ← hL _ hc, ← hL _ hd]
  let z := upperDefect π hZ hπsurj s b hvb
  have hz' : Commute z (s a * s c * (s b')⁻¹) := (Subgroup.mem_center_iff.mp
    (upperDefect_central π hZ hπsurj s hsπ b hvb) _).symm
  change (s a * (upperLift π hZ hπsurj (u₀ * b))⁻¹) *
      (upperLift π hZ hπsurj (u₀ * b) * s c *
        (upperLift π hZ hπsurj b)⁻¹ * s d) = z * s t
  have hbrel : (upperLift π hZ hπsurj b)⁻¹ = (s b')⁻¹ * z := by
    dsimp [z, upperDefect, b']
    group
  rw [hbrel, ← hbase, map_mul, map_mul, map_mul, map_inv]
  calc
    _ = (s a * s c * (s b')⁻¹) * (z * s d) := by group
    _ = _ := by rw [← mul_assoc, ← hz'.eq, mul_assoc]

end PhaseCancel

section RankOne

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem diag2_mul_eq (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    diag2 x hx * diag2 y hy = diag2 (x * y) (mul_ne_zero hx hy) := by
  apply Subtype.ext
  change (diag2 x hx).val * (diag2 y hy).val = (diag2 (x * y) _).val
  rw [diag2_coe', diag2_coe', diag2_coe', mul_fin_two]
  simp [_root_.mul_inv_rev, mul_comm]

private noncomputable def diagonalHom : Fˣ →* SL2 F where
  toFun x := diag2 x.val x.ne_zero
  map_one' := by
    apply Subtype.ext
    rw [diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := (diag2_mul_eq _ _ x.ne_zero y.ne_zero).symm

private theorem diag2_upper_conj (t x : F) (ht : t ≠ 0) :
    diag2 t ht * upperRoot x * (diag2 t ht)⁻¹ = upperRoot (t ^ 2 * x) := by
  apply Subtype.ext
  change (diag2 t ht).val * (upperRoot x).val * ((diag2 t ht)⁻¹).val = _
  rw [diag2_inv, diag2_coe', diag2_coe', upperRoot_val, upperRoot_val, mul_fin_two, mul_fin_two]
  simp [ht, pow_two, mul_assoc, mul_left_comm, mul_comm]

private theorem diag2_lower_conj (t x : F) (ht : t ≠ 0) :
    diag2 t ht * lowerRoot x * (diag2 t ht)⁻¹ = lowerRoot (t⁻¹ ^ 2 * x) := by
  apply Subtype.ext
  change (diag2 t ht).val * (lowerRoot x).val * ((diag2 t ht)⁻¹).val = _
  rw [diag2_inv, diag2_coe', diag2_coe', lowerRoot_val, lowerRoot_val, mul_fin_two, mul_fin_two]
  simp [ht, pow_two, mul_assoc, mul_left_comm, mul_comm]

private theorem iwahori_ULT (g : iwahori F) :
    ∃ (x t y : F) (hx : ValuativeRel.valuation F x ≤ 1) (ht : t ≠ 0)
      (hvt : ValuativeRel.valuation F t = 1) (hy : ValuativeRel.valuation F y < 1),
      g = (⟨upperRoot x, upperRoot_mem x hx⟩ : iwahori F) *
        ⟨diag2 t ht, diagonal_mem t ht hvt⟩ * ⟨lowerRoot y, lowerRoot_mem y hy⟩ := by
  let M := g.val.val
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  let v := ValuativeRel.valuation F
  have hg := (iwahori_mem_iff g.val).mp g.property
  have hdet : a * d - b * c = 1 := by
    simpa only [a, b, c, d, M, ← Matrix.det_fin_two] using g.val.property
  have hbc : v (b * c) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (hg.1 0 1) zero_le).trans_lt (by simpa using hg.2)
  have had : v (a * d) = 1 := by
    rw [show a * d = 1 + b * c by linear_combination hdet]
    exact (v.map_add_eq_of_lt_left (show v (b * c) < v 1 by simpa using hbc)).trans (map_one v)
  have hd : v d = 1 := by
    apply le_antisymm (hg.1 1 1)
    calc
      1 = v a * v d := by rw [← map_mul, had]
      _ ≤ 1 * v d := mul_le_mul_of_nonneg_right (hg.1 0 0) zero_le
      _ = v d := one_mul _
  have hd₀ : d ≠ 0 := fun h => by simp [h, v] at hd
  have hx : v (b / d) ≤ 1 := valuation_div_le hd₀ (hd.symm ▸ hg.1 0 1)
  have hy : v (c / d) < 1 := valuation_div_lt hd₀ (hd.symm ▸ hg.2)
  have hvt : v d⁻¹ = 1 := by rw [map_inv₀, hd, inv_one]
  refine ⟨b / d, d⁻¹, c / d, hx, inv_ne_zero hd₀, hvt, hy, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change M = (upperRoot (b / d)).val * (diag2 d⁻¹ (inv_ne_zero hd₀)).val *
      (lowerRoot (c / d)).val
  rw [upperRoot_val, diag2_coe', lowerRoot_val, mul_fin_two, mul_fin_two]
  simp only [inv_inv, one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero]
  have he : a = d⁻¹ + b * (c / d) := by
    field_simp [hd₀]
    linear_combination hdet
  rw [div_mul_cancel₀ b hd₀, mul_div_cancel₀ c hd₀, ← he]
  exact Matrix.eta_fin_two _

variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)

private theorem rootLift_scale_conj (f f' : Multiplicative F →* SL2 F) (g : G) (c : F)
    (hg : ∀ x, π g * f x * (π g)⁻¹ = f' (rootScale c x)) (x : F) :
    g * rootLift π hZ hπsurj f (Multiplicative.ofAdd x) * g⁻¹ =
      rootLift π hZ hπsurj f' (Multiplicative.ofAdd (c * x)) := by
  have h := rootLift_conj π hZ hπsurj f g (f'.comp (rootScale c)) hg (Multiplicative.ofAdd x)
  have he : (rootLift π hZ hπsurj f').comp (rootScale c) =
      rootLift π hZ hπsurj (f'.comp (rootScale c)) := by
    apply rootLift_unique π hZ hπsurj
    apply MonoidHom.ext
    intro y
    exact rootLift_spec π hZ hπsurj f' _
  rw [← he] at h
  exact h

private theorem lift_diagonal_upper (g : G) (t : F) (ht : t ≠ 0)
    (hg : π g = diag2 t ht) (x : F) :
    g * upperLift π hZ hπsurj x * g⁻¹ = upperLift π hZ hπsurj (t ^ 2 * x) := by
  apply rootLift_scale_conj π hZ hπsurj upperHom upperHom g (t ^ 2) _ x
  intro y
  rw [hg]
  exact diag2_upper_conj t y.toAdd ht

private theorem lift_diagonal_lower (g : G) (t : F) (ht : t ≠ 0)
    (hg : π g = diag2 t ht) (x : F) :
    g * lowerLift π hZ hπsurj x * g⁻¹ = lowerLift π hZ hπsurj (t⁻¹ ^ 2 * x) := by
  apply rootLift_scale_conj π hZ hπsurj lowerHom lowerHom g (t⁻¹ ^ 2) _ x
  intro y
  rw [hg]
  exact diag2_lower_conj t y.toAdd ht

private theorem weylLift_diagonal_conj (g : G) (t : F) (ht : t ≠ 0)
    (hg : π g = diag2 t ht) (b : F) :
    g * weylLift π hZ hπsurj b * g⁻¹ = weylLift π hZ hπsurj (t ^ 2 * b) := by
  have he : t⁻¹ ^ 2 * -b⁻¹ = -(t ^ 2 * b)⁻¹ := by
    simp [_root_.mul_inv_rev, inv_pow, mul_comm]
  simp only [weylLift]
  calc
    _ = (g * upperLift π hZ hπsurj b * g⁻¹) *
        (g * lowerLift π hZ hπsurj (-b⁻¹) * g⁻¹) *
        (g * upperLift π hZ hπsurj b * g⁻¹) := by group
    _ = _ := by rw [lift_diagonal_upper π hZ hπsurj g t ht hg,
        lift_diagonal_lower π hZ hπsurj g t ht hg, he]

end RankOne


section MoreRankOne

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)

private theorem weylLift_neg (b : F) :
    weylLift π hZ hπsurj (-b) = (weylLift π hZ hπsurj b)⁻¹ := by
  simp only [weylLift, inv_neg, neg_neg, upperLift_neg,
    show lowerLift π hZ hπsurj b⁻¹ = (lowerLift π hZ hπsurj (-b⁻¹))⁻¹ by
      rw [lowerLift_neg, inv_inv], _root_.mul_inv_rev, mul_assoc]

private theorem upperLift_weyl_lower (b : F) (hb : b ≠ 0) :
    lowerLift π hZ hπsurj b⁻¹ * weylLift π hZ hπsurj b * lowerLift π hZ hπsurj b⁻¹ =
      upperLift π hZ hπsurj b := by
  let W := weylLift π hZ hπsurj b
  let U := upperLift π hZ hπsurj b
  let L := lowerLift π hZ hπsurj b⁻¹
  have h : W * U * W⁻¹ = L⁻¹ := by
    have he := weylLift_upper_conj π hZ hπsurj b hb b
    rw [show -b⁻¹ * b⁻¹ * b = -b⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one],
      lowerLift_neg] at he
    exact he
  have hdef : W = U * L⁻¹ * U := by
    change U * lowerLift π hZ hπsurj (-b⁻¹) * U = _
    rw [lowerLift_neg]
  change L * W * L = U
  calc
    _ = (W * U * W⁻¹)⁻¹ * W * L := by rw [h, inv_inv]
    _ = W * U⁻¹ * L := by group
    _ = _ := by rw [hdef]; group

private theorem weylLift_lower_conj_inv (b : F) (hb : b ≠ 0) (x : F) :
    (weylLift π hZ hπsurj b)⁻¹ * lowerLift π hZ hπsurj x *
        weylLift π hZ hπsurj b = upperLift π hZ hπsurj (-(b ^ 2) * x) := by
  have he := weylLift_upper_conj π hZ hπsurj b hb (-(b ^ 2) * x)
  have hfield : -b⁻¹ * b⁻¹ * (-(b ^ 2) * x) = x := by field_simp
  rw [hfield] at he
  rw [← he]
  group

variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

private theorem splitUpper_diagonal_conj (t : F) (ht : t ≠ 0)
    (hvt : ValuativeRel.valuation F t = 1) (x : F) (hx : ValuativeRel.valuation F x ≤ 1)
    (hx' : ValuativeRel.valuation F (t ^ 2 * x) ≤ 1) :
    splitDiagonal s t ht hvt * splitUpper s x hx * (splitDiagonal s t ht hvt)⁻¹ =
      splitUpper s (t ^ 2 * x) hx' := by
  simp only [splitDiagonal, splitUpper, ← map_inv, ← map_mul]
  congr 1
  apply Subtype.ext
  exact diag2_upper_conj t x ht

include hsπ in
private theorem upperDefect_diagonal (t : F) (ht : t ≠ 0)
    (hvt : ValuativeRel.valuation F t = 1) (x : F) (hx : ValuativeRel.valuation F x ≤ 1)
    (hx' : ValuativeRel.valuation F (t ^ 2 * x) ≤ 1) :
    upperDefect π hZ hπsurj s (t ^ 2 * x) hx' = upperDefect π hZ hπsurj s x hx := by
  let a := splitDiagonal s t ht hvt
  have ha : π a = diag2 t ht := DFunLike.congr_fun hsπ _
  have hSplit := splitUpper_diagonal_conj s t ht hvt x hx hx'
  have hCanonical := lift_diagonal_upper π hZ hπsurj a t ht ha x
  change splitUpper s _ hx' * (upperLift π hZ hπsurj _)⁻¹ = _
  rw [← hSplit, ← hCanonical]
  change (a * splitUpper s x hx * a⁻¹) * (a * upperLift π hZ hπsurj x * a⁻¹)⁻¹ = _
  calc
    _ = a * upperDefect π hZ hπsurj s x hx * a⁻¹ := by unfold upperDefect; group
    _ = _ := by
      rw [Subgroup.mem_center_iff.mp (upperDefect_central π hZ hπsurj s hsπ x hx) a]
      group

end MoreRankOne


section Average

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (V : Rep.{u} ℂ G) (hV : isSmooth V)

include hV in
private theorem finiteIndex_invariants (S : Finset V) :
    ∃ N : Subgroup G, ∃ _ : N.Normal, N.FiniteIndex ∧
      ∀ v ∈ S, v ∈ Representation.invariants (V.ρ.comp N.subtype) := by
  classical
  let H := ⨅ v : S, vectorStabilizer V v.val
  have hH : IsOpen (H : Set G) := by
    change IsOpen ((↑(⨅ v : S, vectorStabilizer V v.val) : Set G))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun v => hV v.val
  letI := QuotientGroup.discreteTopology hH
  letI : Finite (G ⧸ H) := finite_of_compact_of_discrete
  letI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H.normalCore, inferInstance, inferInstance, ?_⟩
  intro v hv g
  exact (iInf_le (fun w : S => vectorStabilizer V w.val) ⟨v,hv⟩)
    (H.normalCore_le g.property)

private theorem mk_average_quotient (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [Fintype (G ⧸ N)] (v : Representation.invariants (V.ρ.comp N.subtype)) :
    Coinvariants.mk V.ρ ((Representation.averageMap (V.ρ.quotientToInvariants N) v).val) =
      Coinvariants.mk V.ρ v.val := by
  classical
  let ρ := V.ρ.quotientToInvariants N
  letI : Invertible (Fintype.card (G ⧸ N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let f := (Coinvariants.mk V.ρ).comp (Representation.invariants (V.ρ.comp N.subtype)).subtype
  have h (q : G ⧸ N) : f (ρ q v) = f v := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Coinvariants.mk_self_apply V.ρ g v.val
  change f (Representation.averageMap ρ v) = f v
  simp [GroupAlgebra.average, map_sum, h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

include hV in
private theorem invariants_to_coinvariants_surjective :
    Function.Surjective ((Coinvariants.mk V.ρ).comp V.ρ.invariants.subtype) := by
  classical
  intro v
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective V.ρ v
  obtain ⟨N, hN, hNfin, hx⟩ := finiteIndex_invariants V hV {x}
  letI := hN
  letI := hNfin
  letI := Fintype.ofFinite (G ⧸ N)
  letI : Invertible (Fintype.card (G ⧸ N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let y : Representation.invariants (V.ρ.comp N.subtype) := ⟨x,hx x (Finset.mem_singleton_self x)⟩
  let a := Representation.averageMap (V.ρ.quotientToInvariants N) y
  have ha : a.val ∈ V.ρ.invariants := by
    intro g
    exact congrArg Subtype.val
      (Representation.averageMap_invariant (V.ρ.quotientToInvariants N) y (QuotientGroup.mk g))
  exact ⟨⟨a.val, ha⟩, mk_average_quotient V N y⟩

include hV in
private theorem invariants_to_coinvariants_injective :
    Function.Injective ((Coinvariants.mk V.ρ).comp V.ρ.invariants.subtype) := by
  classical
  apply (LinearMap.ker_eq_bot.mp _)
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : x.val ∈ Coinvariants.ker V.ρ :=
    (Coinvariants.mk_eq_zero V.ρ).mp hx
  rw [Coinvariants.ker] at hx0
  obtain ⟨D, hD, hspan⟩ := Submodule.mem_span_finite_of_mem_span hx0
  choose m hm using fun d : D => hD d.property
  obtain ⟨N, hN, hNfin, hall⟩ := finiteIndex_invariants V hV
    (insert x.val (Finset.univ.image fun d : D => (m d).2))
  letI := hN
  letI := hNfin
  letI := Fintype.ofFinite (G ⧸ N)
  letI : Invertible (Fintype.card (G ⧸ N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let ρ := V.ρ.quotientToInvariants N
  let W := Representation.invariants (V.ρ.comp N.subtype)
  let a := Representation.averageMap ρ
  have hxx : x.val ∈ W := hall x.val (Finset.mem_insert_self _ _)
  have hxavg : a ⟨x.val, hxx⟩ = ⟨x.val, hxx⟩ := by
    apply Representation.averageMap_id
    intro g
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
    exact Subtype.ext (x.property g)
  let U := (LinearMap.ker a).map W.subtype
  have hle : Submodule.span ℂ (D : Set V) ≤ U := by
    apply Submodule.span_le.mpr
    intro d hd
    let b : G × V := m ⟨d, hd⟩
    have hb : b.2 ∈ W := by
      apply hall
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨d, hd⟩ : D)))
    let v : W := ⟨b.2, hb⟩
    let q : G ⧸ N := QuotientGroup.mk b.1
    have he : a (ρ q v) = a v := by
      change ρ.asAlgebraHom (GroupAlgebra.average ℂ (G ⧸ N)) (ρ q v) = _
      rw [← Module.End.mul_apply, ← Representation.asAlgebraHom_single_one, ← map_mul,
        GroupAlgebra.mul_average_right]
      rfl
    refine ⟨ρ q v - v, ?_, ?_⟩
    · exact LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
    · exact hm ⟨d, hd⟩
  obtain ⟨y, hy, he⟩ := hle hspan
  have hey : y = ⟨x.val,hxx⟩ := Subtype.ext he
  apply Subtype.ext
  have hy0 := LinearMap.mem_ker.mp hy
  rw [hey, hxavg] at hy0
  exact congrArg (fun v : W => v.val) hy0

end Average


section AveragingProjection

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (J : Subgroup G) [CompactSpace J]
variable (V : Rep.{u} ℂ G) (hV : isSmooth V)

private noncomputable def invariantCoinvariantEquiv :
    (Representation.invariants (V.ρ.comp J.subtype)) ≃ₗ[ℂ] Coinvariants (V.ρ.comp J.subtype) :=
  LinearEquiv.ofBijective ((Coinvariants.mk _).comp (Representation.invariants (V.ρ.comp J.subtype)).subtype) <| by
    let R : Rep.{u} ℂ J := Rep.of (V.ρ.comp J.subtype)
    have hR : isSmooth R := fun v => (hV v).preimage continuous_subtype_val
    exact ⟨invariants_to_coinvariants_injective R hR, invariants_to_coinvariants_surjective R hR⟩

private noncomputable def averagingProjection : V →ₗ[ℂ] V :=
  (Representation.invariants (V.ρ.comp J.subtype)).subtype ∘ₗ
    (invariantCoinvariantEquiv J V hV).symm.toLinearMap ∘ₗ Coinvariants.mk _

private theorem averagingProjection_mem (v : V) :
    averagingProjection J V hV v ∈ (Representation.invariants (V.ρ.comp J.subtype)) :=
  ((invariantCoinvariantEquiv J V hV).symm (Coinvariants.mk _ v)).property

private theorem averagingProjection_mk (v : V) :
    Coinvariants.mk (V.ρ.comp J.subtype) (averagingProjection J V hV v) =
      Coinvariants.mk (V.ρ.comp J.subtype) v :=
  (invariantCoinvariantEquiv J V hV).apply_symm_apply _

private theorem averagingProjection_of_mem {v : V} (hv : v ∈ (Representation.invariants (V.ρ.comp J.subtype))) :
    averagingProjection J V hV v = v :=
  congrArg Subtype.val ((invariantCoinvariantEquiv J V hV).symm_apply_apply ⟨v, hv⟩)

private theorem averagingProjection_translate (j : J) (v : V) :
    averagingProjection J V hV (V.ρ j.val v) = averagingProjection J V hV v := by
  change ((invariantCoinvariantEquiv J V hV).symm (Coinvariants.mk _ (V.ρ j.val v))).val =
    ((invariantCoinvariantEquiv J V hV).symm (Coinvariants.mk _ v)).val
  rw [show Coinvariants.mk (V.ρ.comp J.subtype) (V.ρ j.val v) = _ from
    Coinvariants.mk_self_apply (V.ρ.comp J.subtype) j v]

private theorem averagingProjection_comp {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (hf : ∀ j : J, f ∘ₗ V.ρ j.val = f) (v : V) :
    f (averagingProjection J V hV v) = f v := by
  have he := congrArg (Coinvariants.lift (V.ρ.comp J.subtype) f hf)
    (averagingProjection_mk J V hV v)
  exact he

private theorem averagingProjection_natural {W : Rep.{u} ℂ G} (hW : isSmooth W)
    (f : Intertwiners V W) (v : V) :
    averagingProjection J W hW (f v) = f (averagingProjection J V hV v) := by
  have hfix : f (averagingProjection J V hV v) ∈ (Representation.invariants (W.ρ.comp J.subtype)) := by
    intro j
    change W.ρ j.val (f _) = f _
    rw [← f.isIntertwining]
    exact congrArg f (averagingProjection_mem J V hV v j)
  rw [← averagingProjection_of_mem J W hW hfix]
  exact averagingProjection_comp J V hV
    ((averagingProjection J W hW).comp f.toLinearMap)
    (fun j => LinearMap.ext fun w => by
      change averagingProjection J W hW (f (V.ρ j.val w)) = averagingProjection J W hW (f w)
      rw [f.isIntertwining, averagingProjection_translate J W hW j]) v |>.symm

end AveragingProjection


section FiniteOrbitAverage

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (J : Subgroup G) [CompactSpace J]
variable (V : Rep.{u} ℂ G) (hV : isSmooth V)

private theorem averagingProjection_eq_sum {A : Type*} [Fintype A] [Nonempty A]
    (f : A → J) (v : V)
    (hperm : ∀ j : J, ∃ e : A ≃ A, ∀ i : A,
      V.ρ j.val (V.ρ (f i).val v) = V.ρ (f (e i)).val v) :
    averagingProjection J V hV v =
      ((Fintype.card A : ℂ)⁻¹) • ∑ i, V.ρ (f i).val v := by
  classical
  let w : V := ((Fintype.card A : ℂ)⁻¹) • ∑ i, V.ρ (f i).val v
  have hw : w ∈ Representation.invariants (V.ρ.comp J.subtype) := by
    intro j
    obtain ⟨e, he⟩ := hperm j
    change V.ρ j.val (((Fintype.card A : ℂ)⁻¹) • ∑ i, V.ρ (f i).val v) = _
    rw [map_smul, map_sum]
    simp_rw [he]
    exact congrArg (((Fintype.card A : ℂ)⁻¹) • ·) (e.sum_comp (fun i => V.ρ (f i).val v))
  let M := Coinvariants.mk (V.ρ.comp J.subtype)
  have hM : M w = M v := by
    change M (((Fintype.card A : ℂ)⁻¹) • ∑ i, V.ρ (f i).val v) = _
    rw [map_smul, map_sum]
    have hl (i : A) : M (V.ρ (f i).val v) = M v := Coinvariants.mk_self_apply _ (f i) v
    simp_rw [hl]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have h := congrArg Subtype.val ((invariantCoinvariantEquiv J V hV).injective
    ((averagingProjection_mk J V hV v).trans hM.symm :
      invariantCoinvariantEquiv J V hV ⟨averagingProjection J V hV v, averagingProjection_mem J V hV v⟩ =
        invariantCoinvariantEquiv J V hV ⟨w, hw⟩))
  exact h

end FiniteOrbitAverage


section CoPair

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G)
variable (ε η : Z →* ℂˣ)
variable [CompactSpace s.range]

private def inverseCharacter (ε : Z →* ℂˣ) : Z →* ℂˣ where
  toFun z := ε z⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

private def precompositionRep (V : Rep.{u} ℂ G) (W : Type u) [AddCommGroup W] [Module ℂ W] :
    Representation ℂ G (V →ₗ[ℂ] W) where
  toFun g := LinearMap.lcomp ℂ W (V.ρ g⁻¹)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    change f (V.ρ (1 : G)⁻¹ v) = f v
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    change f (V.ρ (g * h)⁻¹ v) = f (V.ρ h⁻¹ (V.ρ g⁻¹ v))
    simp [mul_inv_rev, map_mul, Module.End.mul_apply]

private theorem precompositionRep_apply (V : Rep.{u} ℂ G)
    {W : Type u} [AddCommGroup W] [Module ℂ W] (g : G) (f : V →ₗ[ℂ] W) (v : V) :
    precompositionRep V W g f v = f (V.ρ g⁻¹ v) := rfl

private theorem typeEigen_of_fixed {V : Rep.{u} ℂ G} (hV : isGenuine ε V)
    (v : V) (hv : v ∈ Representation.invariants (V.ρ.comp s.range.subtype)) :
    ∀ a : Z × B, V.ρ (liftedProduct s hZ a) v = (ε a.1 : ℂ) • v := by
  intro a
  change V.ρ (a.1.val * s a.2) v = _
  rw [map_mul, Module.End.mul_apply]
  change V.ρ a.1.val (V.ρ (⟨s a.2, ⟨a.2, rfl⟩⟩ : s.range).val v) = _
  rw [show V.ρ (⟨s a.2, ⟨a.2, rfl⟩⟩ : s.range).val v = v from hv ⟨s a.2, ⟨a.2, rfl⟩⟩]
  exact hV a.1 v

private theorem evalSeed_fixed {V : Rep.{u} ℂ G}
    (f : Intertwiners (compactInduction s hZ ε) V) :
    f (inducingVector s hZ ε) ∈ Representation.invariants (V.ρ.comp s.range.subtype) := by
  rintro ⟨g, ⟨b, rfl⟩⟩
  change V.ρ (s b) (f (inducingVector s hZ ε)) = _
  rw [← IntertwiningMap.isIntertwining]
  have h := inducingVector_eigen s hZ ε ((1 : Z), b)
  simpa [liftedProduct] using congrArg f h

private noncomputable def fixedEvalEquiv {V : Rep.{u} ℂ G} (hV : isGenuine ε V) :
    Intertwiners (compactInduction s hZ ε) V ≃ₗ[ℂ]
      Representation.invariants (V.ρ.comp s.range.subtype) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (LinearMap.applyₗ' ℂ (inducingVector s hZ ε) ∘ₗ
      IntertwiningMap.toLinearMapl _ _) (evalSeed_fixed s hZ ε)) <| by
    constructor
    · intro f g h
      exact characterInduction_ext s hZ ε f g (congrArg Subtype.val h)
    · intro v
      refine ⟨characterInductionLift s hZ ε v.val (typeEigen_of_fixed s hZ ε hV v.val v.property), ?_⟩
      exact Subtype.ext (characterInductionLift_seed s hZ ε v.val
        (typeEigen_of_fixed s hZ ε hV v.val v.property))

private theorem fixedEvalEquiv_apply {V : Rep.{u} ℂ G} (hV : isGenuine ε V)
    (f : Intertwiners (compactInduction s hZ ε) V) :
    (fixedEvalEquiv s hZ ε hV f).val = f (inducingVector s hZ ε) := rfl

private theorem fixedEvalEquiv_symm_apply {V : Rep.{u} ℂ G} (hV : isGenuine ε V)
    (v : Representation.invariants (V.ρ.comp s.range.subtype)) (g : G) :
    (fixedEvalEquiv s hZ ε hV).symm v ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε)) =
      V.ρ g v.val := by
  rw [IntertwiningMap.isIntertwining]
  exact congrArg (V.ρ g) (congrArg Subtype.val ((fixedEvalEquiv s hZ ε hV).apply_symm_apply v))

variable {V : Rep.{u} ℂ G} (hV : isSmooth V) (hVε : isGenuine ε V)
  (hη : ∀ z : Z, η z = ε z⁻¹)

private noncomputable def typeAverage :
    V →ₗ[ℂ] Representation.invariants (V.ρ.comp s.range.subtype) :=
  (averagingProjection s.range V hV).codRestrict (Representation.invariants (V.ρ.comp s.range.subtype))
    (averagingProjection_mem s.range V hV)

include hVε hη in
private theorem typeAverage_eigen (a : Z × B) :
    precompositionRep V (Representation.invariants (V.ρ.comp s.range.subtype))
      (liftedProduct s hZ a) (typeAverage s hV) = (η a.1 : ℂ) • typeAverage s hV := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change averagingProjection s.range V hV (V.ρ (a.1.val * s a.2)⁻¹ v) =
    (η a.1 : ℂ) • averagingProjection s.range V hV v
  rw [mul_inv_rev, map_mul, Module.End.mul_apply,
    ← map_inv s, averagingProjection_translate s.range V hV (⟨s a.2⁻¹, ⟨a.2⁻¹, rfl⟩⟩ : s.range)]
  change averagingProjection s.range V hV (V.ρ (a.1⁻¹ : Z).val v) = _
  rw [hVε, map_smul, hη]

private noncomputable def coPair :
    compactInduction s hZ η →ₗ[ℂ] V →ₗ[ℂ]
      Representation.invariants (V.ρ.comp s.range.subtype) :=
  (characterInductionLift s hZ η
    (V := Rep.of (precompositionRep V (Representation.invariants (V.ρ.comp s.range.subtype))))
    (typeAverage s hV) (typeAverage_eigen s hZ ε η hV hVε hη)).toLinearMap

private theorem coPair_seed (v : V) :
    coPair s hZ ε η hV hVε hη (inducingVector s hZ η) v = typeAverage s hV v :=
  congrArg (fun (f : V →ₗ[ℂ] Representation.invariants (V.ρ.comp s.range.subtype)) => f v)
    (characterInductionLift_seed s hZ η _ _)

private theorem coPair_translate (g : G) (d : compactInduction s hZ η) (v : V) :
    coPair s hZ ε η hV hVε hη ((compactInduction s hZ η).ρ g d) v =
      coPair s hZ ε η hV hVε hη d (V.ρ g⁻¹ v) := by
  exact congrArg (fun (f : V →ₗ[ℂ] Representation.invariants (V.ρ.comp s.range.subtype)) => f v)
    (IntertwiningMap.isIntertwining _ _ _ g d)

private theorem coPair_average {hs : isSmooth (compactInduction s hZ η)}
    (d : compactInduction s hZ η) (v : V) :
    coPair s hZ ε η hV hVε hη (averagingProjection s.range (compactInduction s hZ η) hs d) v =
      coPair s hZ ε η hV hVε hη d (averagingProjection s.range V hV v) := by
  let D := compactInduction s hZ η
  let P := coPair s hZ ε η hV hVε hη
  let avD := averagingProjection s.range D hs
  let avV := averagingProjection s.range V hV
  have h₁ : ∀ j : s.range, P (avD d) ∘ₗ V.ρ j.val = P (avD d) := by
    intro j
    apply LinearMap.ext
    intro w
    change P (avD d) (V.ρ j.val w) = _
    have he := coPair_translate s hZ ε η hV hVε hη j.val⁻¹ (avD d) w
    change P (D.ρ j.val⁻¹ (avD d)) w = P (avD d) (V.ρ j.val⁻¹⁻¹ w) at he
    rw [inv_inv, show D.ρ j.val⁻¹ (avD d) = avD d from
      averagingProjection_mem s.range D hs d j⁻¹] at he
    exact he.symm
  have h₂ : ∀ j : s.range,
      ((LinearMap.applyₗ' ℂ (avV v)).comp P) ∘ₗ D.ρ j.val =
        (LinearMap.applyₗ' ℂ (avV v)).comp P := by
    intro j
    apply LinearMap.ext
    intro e
    change P (D.ρ j.val e) (avV v) = P e (avV v)
    rw [coPair_translate]
    rw [show V.ρ j.val⁻¹ (avV v) = avV v from averagingProjection_mem s.range V hV v j⁻¹]
  change P (avD d) v = P d (avV v)
  calc
    _ = P (avD d) (avV v) := (averagingProjection_comp s.range V hV _ h₁ v).symm
    _ = _ := averagingProjection_comp s.range D hs _ h₂ d

end CoPair

section HeckeTranspose

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G)
variable (ε η : Z →* ℂˣ) [CompactSpace s.range]
variable (hη : ∀ z : Z, η z = ε z⁻¹)
variable (hsε : isSmooth (compactInduction s hZ ε))
variable (hsη : isSmooth (compactInduction s hZ η))

include hη in
private theorem inverseCharacter_symm (z : Z) : ε z = η z⁻¹ := by rw [hη, inv_inv]

private theorem inducingVector_fixed :
    inducingVector s hZ ε ∈
      Representation.invariants ((compactInduction s hZ ε).ρ.comp s.range.subtype) := by
  rintro ⟨g, ⟨b, rfl⟩⟩
  change (compactInduction s hZ ε).ρ (s b) (inducingVector s hZ ε) = _
  simpa [liftedProduct] using inducingVector_eigen s hZ ε ((1 : Z), b)

private noncomputable def transposeSeed :
    compactInduction s hZ ε →ₗ[ℂ]
      Representation.invariants ((compactInduction s hZ η).ρ.comp s.range.subtype) :=
  (LinearMap.applyₗ' ℂ (inducingVector s hZ η)).comp
    (coPair s hZ η ε hsη (compactInduction_genuine s hZ η)
      (inverseCharacter_symm ε η hη))

private noncomputable def heckeTranspose
    (T : Intertwiners (compactInduction s hZ ε) (compactInduction s hZ ε)) :
    Intertwiners (compactInduction s hZ η) (compactInduction s hZ η) :=
  (fixedEvalEquiv s hZ η (compactInduction_genuine s hZ η)).symm
    (transposeSeed s hZ ε η hη hsη (T (inducingVector s hZ ε)))

private theorem heckeTranspose_seed
    (T : Intertwiners (compactInduction s hZ ε) (compactInduction s hZ ε)) :
    heckeTranspose s hZ ε η hη hsη T (inducingVector s hZ η) =
      (transposeSeed s hZ ε η hη hsη (T (inducingVector s hZ ε))).val :=
  congrArg Subtype.val ((fixedEvalEquiv s hZ η (compactInduction_genuine s hZ η)).apply_symm_apply _)

private theorem transposeSeed_orbit (g : G) :
    (transposeSeed s hZ ε η hη hsη ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε))).val =
      averagingProjection s.range (compactInduction s hZ η) hsη
        ((compactInduction s hZ η).ρ g⁻¹ (inducingVector s hZ η)) := by
  change (coPair s hZ η ε hsη (compactInduction_genuine s hZ η)
    (inverseCharacter_symm ε η hη) ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε))
    (inducingVector s hZ η)).val = _
  rw [coPair_translate, coPair_seed]
  rfl

variable {V : Rep.{u} ℂ G} (hV : isSmooth V) (hVε : isGenuine ε V)

private theorem coPair_transposeSeed (x : compactInduction s hZ ε) (v : V) :
    (coPair s hZ ε η hV hVε hη (transposeSeed s hZ ε η hη hsη x).val v).val =
      averagingProjection s.range V hV
        ((fixedEvalEquiv s hZ ε hVε).symm (typeAverage s hV v) x) := by
  let L := ((Representation.invariants (V.ρ.comp s.range.subtype)).subtype).comp
    ((LinearMap.applyₗ' ℂ v).comp
      ((coPair s hZ ε η hV hVε hη).comp
        ((Representation.invariants ((compactInduction s hZ η).ρ.comp s.range.subtype)).subtype.comp
          (transposeSeed s hZ ε η hη hsη))))
  let R := (averagingProjection s.range V hV).comp
    ((fixedEvalEquiv s hZ ε hVε).symm (typeAverage s hV v)).toLinearMap
  change L x = R x
  refine congrArg (fun f : compactInduction s hZ ε →ₗ[ℂ] V => f x) ?_
  apply inducingVector_orbit s hZ ε
  intro g
  change (coPair s hZ ε η hV hVε hη
      (transposeSeed s hZ ε η hη hsη
        ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε))).val v).val = _
  rw [transposeSeed_orbit, coPair_average, coPair_translate, coPair_seed, inv_inv]
  unfold R
  rw [LinearMap.comp_apply]
  change _ = averagingProjection s.range V hV
    ((fixedEvalEquiv s hZ ε hVε).symm (typeAverage s hV v)
      ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε)))
  rw [fixedEvalEquiv_symm_apply]
  rfl

private theorem heckeTranspose_compatibility
    (T : Intertwiners (compactInduction s hZ ε) (compactInduction s hZ ε))
    (d : compactInduction s hZ η) (v : V) :
    (fixedEvalEquiv s hZ ε hVε).symm
      (coPair s hZ ε η hV hVε hη (heckeTranspose s hZ ε η hη hsη T d) v) =
    ((fixedEvalEquiv s hZ ε hVε).symm
      (coPair s hZ ε η hV hVε hη d v)).comp T := by
  let F := fixedEvalEquiv s hZ ε hVε
  let L := (LinearMap.applyₗ' ℂ v).comp
    ((coPair s hZ ε η hV hVε hη).comp (heckeTranspose s hZ ε η hη hsη T).toLinearMap)
  let R := F.toLinearMap.comp ((show Intertwiners (compactInduction s hZ ε) V →ₗ[ℂ] Intertwiners (compactInduction s hZ ε) V from
    { toFun := fun f => f.comp T
      map_add' := fun f h => by ext x; rfl
      map_smul' := fun a f => by ext x; rfl }).comp
    (F.symm.toLinearMap.comp ((LinearMap.applyₗ' ℂ v).comp (coPair s hZ ε η hV hVε hη))))
  apply F.injective
  rw [show F = fixedEvalEquiv s hZ ε hVε from rfl, LinearEquiv.apply_symm_apply]
  change L d = R d
  refine congrArg (fun f : compactInduction s hZ η →ₗ[ℂ] _ => f d) ?_
  apply inducingVector_orbit s hZ η
  intro g
  apply Subtype.ext
  change (coPair s hZ ε η hV hVε hη
    (heckeTranspose s hZ ε η hη hsη T ((compactInduction s hZ η).ρ g (inducingVector s hZ η))) v).val =
      ((F.symm (coPair s hZ ε η hV hVε hη ((compactInduction s hZ η).ρ g
        (inducingVector s hZ η)) v)).comp T) (inducingVector s hZ ε)
  rw [IntertwiningMap.isIntertwining, coPair_translate, coPair_translate,
    heckeTranspose_seed, coPair_seed, coPair_transposeSeed]
  change averagingProjection s.range V hV
    (F.symm (typeAverage s hV (V.ρ g⁻¹ v)) (T (inducingVector s hZ ε))) = _
  exact averagingProjection_of_mem s.range V hV (evalSeed_fixed s hZ ε ((F.symm (typeAverage s hV (V.ρ g⁻¹ v))).comp T))

include hsε in
private theorem heckeTranspose_involutive
    (T : Intertwiners (compactInduction s hZ ε) (compactInduction s hZ ε)) :
    heckeTranspose s hZ η ε (inverseCharacter_symm ε η hη) hsε
      (heckeTranspose s hZ ε η hη hsη T) = T := by
  let C := compactInduction s hZ ε
  let c := inducingVector s hZ ε
  let L := ((Representation.invariants (C.ρ.comp s.range.subtype)).subtype).comp
    ((transposeSeed s hZ η ε (inverseCharacter_symm ε η hη) hsε).comp
      ((Representation.invariants ((compactInduction s hZ η).ρ.comp s.range.subtype)).subtype.comp
        (transposeSeed s hZ ε η hη hsη)))
  have hLR : L = averagingProjection s.range C hsε := by
    apply inducingVector_orbit s hZ ε
    intro g
    change (transposeSeed s hZ η ε (inverseCharacter_symm ε η hη) hsε
      (transposeSeed s hZ ε η hη hsη (C.ρ g c)).val).val = _
    rw [transposeSeed_orbit]
    change (coPair s hZ ε η hsε (compactInduction_genuine s hZ ε) hη
      (averagingProjection s.range (compactInduction s hZ η) hsη
        ((compactInduction s hZ η).ρ g⁻¹ (inducingVector s hZ η))) c).val = _
    rw [coPair_average, coPair_translate, coPair_seed, inv_inv,
      averagingProjection_of_mem s.range C hsε (inducingVector_fixed s hZ ε)]
    rfl
  apply characterInduction_ext s hZ ε
  rw [heckeTranspose_seed, heckeTranspose_seed]
  change L (T c) = T c
  rw [hLR]
  exact averagingProjection_of_mem s.range C hsε (evalSeed_fixed s hZ ε T)

end HeckeTranspose

section Coinduced

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G)
variable (ε η : Z →* ℂˣ) [CompactSpace s.range]
variable (hη : ∀ z : Z, η z = ε z⁻¹)
variable (hsη : isSmooth (compactInduction s hZ η))
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
variable (r : HeckeAlgebra (compactInduction s hZ ε) →ₐ[ℂ] Module.End ℂ E)

private noncomputable abbrev ambientCoinduction (E : Type u) [AddCommGroup E] [Module ℂ E] :=
  Rep.of (precompositionRep (compactInduction s hZ η) E)

private noncomputable def coinducedBalance :
    Submodule ℂ ((compactInduction s hZ η) →ₗ[ℂ] E) where
  carrier := {f | ∀ T d, f (heckeTranspose s hZ ε η hη hsη T d) = r (MulOpposite.op T) (f d)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    intro T d
    change f (_ : compactInduction s hZ η) + g (_ : compactInduction s hZ η) =
      r (MulOpposite.op T) (f d + g d)
    rw [map_add, hf, hg]
  smul_mem' a f hf := by
    intro T d
    change a • f (_ : compactInduction s hZ η) = r (MulOpposite.op T) (a • f d)
    rw [map_smul, hf]

private noncomputable def coinducedSpace :=
  coinducedBalance s hZ ε η hη hsη r ⊓ smoothVectors (ambientCoinduction s hZ η E)

private theorem translate_mem_coinducedSpace (g : G)
    {f : (compactInduction s hZ η) →ₗ[ℂ] E}
    (hf : f ∈ coinducedSpace s hZ ε η hη hsη r) :
    precompositionRep (compactInduction s hZ η) E g f ∈ coinducedSpace s hZ ε η hη hsη r := by
  refine ⟨?_, smul_mem_smoothVectors _ g hf.2⟩
  intro T d
  change f ((compactInduction s hZ η).ρ g⁻¹ (heckeTranspose s hZ ε η hη hsη T d)) =
    r (MulOpposite.op T) (f ((compactInduction s hZ η).ρ g⁻¹ d))
  rw [← IntertwiningMap.isIntertwining]
  exact hf.1 T _

private noncomputable def smoothCoinducedRep : Rep.{u} ℂ G :=
  Rep.of
    { toFun := fun g =>
        LinearMap.codRestrict _ ((precompositionRep (compactInduction s hZ η) E g).comp
          (coinducedSpace s hZ ε η hη hsη r).subtype)
          (fun f => translate_mem_coinducedSpace s hZ ε η hη hsη r g f.property)
      map_one' := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        change precompositionRep (compactInduction s hZ η) E 1 f.val = f.val
        rw [map_one, Module.End.one_apply]
      map_mul' g h := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        change precompositionRep (compactInduction s hZ η) E (g*h) f.val =
          precompositionRep (compactInduction s hZ η) E g
            (precompositionRep (compactInduction s hZ η) E h f.val)
        rw [map_mul, Module.End.mul_apply] }


private theorem smoothCoinducedRep_apply (g : G) (f : smoothCoinducedRep s hZ ε η hη hsη r)
    (d : compactInduction s hZ η) :
    ((smoothCoinducedRep s hZ ε η hη hsη r).ρ g f).val d = f.val ((compactInduction s hZ η).ρ g⁻¹ d) := rfl

private theorem smoothCoinducedRep_smooth : isSmooth (smoothCoinducedRep s hZ ε η hη hsη r) := by
  intro f
  have hf : IsOpen {g : G | precompositionRep (compactInduction s hZ η) E g f.val = f.val} := f.property.2
  convert hf using 1
  exact Set.ext fun g => Subtype.ext_iff

private theorem smoothCoinducedRep_genuine : isGenuine ε (smoothCoinducedRep s hZ ε η hη hsη r) := by
  intro z f
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  rw [smoothCoinducedRep_apply]
  change f.val ((compactInduction s hZ η).ρ (z⁻¹ : Z).val d) = (ε z : ℂ) • f.val d
  rw [compactInduction_genuine s hZ η, hη, inv_inv, map_smul]

private noncomputable def coinducedCounit :
    Intertwiners (compactInduction s hZ ε) (smoothCoinducedRep s hZ ε η hη hsη r) →ₗ[ℂ] E where
  toFun x := (x (inducingVector s hZ ε)).val (inducingVector s hZ η)
  map_add' x y := rfl
  map_smul' a x := rfl

private theorem coinducedCounit_apply
    (x : Intertwiners (compactInduction s hZ ε) (smoothCoinducedRep s hZ ε η hη hsη r)) :
    coinducedCounit s hZ ε η hη hsη r x =
      (x (inducingVector s hZ ε)).val (inducingVector s hZ η) := rfl

private theorem coinducedCounit_balance (a : HeckeAlgebra (compactInduction s hZ ε))
    (x : Intertwiners (compactInduction s hZ ε) (smoothCoinducedRep s hZ ε η hη hsη r)) :
    coinducedCounit s hZ ε η hη hsη r (x.comp (MulOpposite.unop a)) =
      r a (coinducedCounit s hZ ε η hη hsη r x) := by
  let T := MulOpposite.unop a
  let y := x (inducingVector s hZ ε)
  let L := (LinearMap.applyₗ' ℂ (inducingVector s hZ η)).comp
    ((coinducedSpace s hZ ε η hη hsη r).subtype.comp x.toLinearMap)
  let R := y.val.comp
    ((Representation.invariants ((compactInduction s hZ η).ρ.comp s.range.subtype)).subtype.comp
      (transposeSeed s hZ ε η hη hsη))
  have hLR : L = R := by
    apply inducingVector_orbit s hZ ε
    intro g
    change (x ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε))).val
      (inducingVector s hZ η) =
      y.val (transposeSeed s hZ ε η hη hsη ((compactInduction s hZ ε).ρ g
        (inducingVector s hZ ε))).val
    rw [IntertwiningMap.isIntertwining, smoothCoinducedRep_apply, transposeSeed_orbit]
    exact (averagingProjection_comp s.range (compactInduction s hZ η) hsη y.val
      (fun j => LinearMap.ext fun d => by
        change y.val ((compactInduction s hZ η).ρ j.val d) = y.val d
        have hj := evalSeed_fixed s hZ ε x j⁻¹
        change (smoothCoinducedRep s hZ ε η hη hsη r).ρ j.val⁻¹ y = y at hj
        have he := congrArg (fun w : smoothCoinducedRep s hZ ε η hη hsη r => w.val d) hj
        rwa [smoothCoinducedRep_apply, inv_inv] at he) _).symm
  calc
    _ = L (T (inducingVector s hZ ε)) := rfl
    _ = R (T (inducingVector s hZ ε)) := by rw [hLR]
    _ = y.val (heckeTranspose s hZ ε η hη hsη T (inducingVector s hZ η)) := by
      rw [heckeTranspose_seed]
      rfl
    _ = _ := y.property.1 T _

variable {V : Rep.{u} ℂ G} (hV : isSmooth V) (hVε : isGenuine ε V)
variable (f : Intertwiners (compactInduction s hZ ε) V →ₗ[ℂ] E)
variable (hf : ∀ a x, f (x.comp (MulOpposite.unop a)) = r a (f x))

private noncomputable def coinducedLiftLinear :
    V →ₗ[ℂ] (compactInduction s hZ η) →ₗ[ℂ] E :=
  ((LinearMap.llcomp ℂ V
      (Representation.invariants (V.ρ.comp s.range.subtype)) E
      (f.comp (fixedEvalEquiv s hZ ε hVε).symm.toLinearMap)).comp
    (coPair s hZ ε η hV hVε hη)).flip

private theorem coinducedLiftLinear_apply (v : V) (d : compactInduction s hZ η) :
    coinducedLiftLinear s hZ ε η hη hV hVε f v d =
      f ((fixedEvalEquiv s hZ ε hVε).symm (coPair s hZ ε η hV hVε hη d v)) := rfl

private theorem coinducedLiftLinear_translate (g : G) (v : V) (d : compactInduction s hZ η) :
    coinducedLiftLinear s hZ ε η hη hV hVε f (V.ρ g v) d =
      coinducedLiftLinear s hZ ε η hη hV hVε f v ((compactInduction s hZ η).ρ g⁻¹ d) := by
  rw [coinducedLiftLinear_apply, coinducedLiftLinear_apply, coPair_translate, inv_inv]

include hf in
private theorem coinducedLiftLinear_mem (v : V) :
    coinducedLiftLinear s hZ ε η hη hV hVε f v ∈ coinducedSpace s hZ ε η hη hsη r := by
  constructor
  · intro T d
    rw [coinducedLiftLinear_apply, coinducedLiftLinear_apply, heckeTranspose_compatibility]
    exact hf (MulOpposite.op T) _
  · apply smooth_of_open_fixed (ambientCoinduction s hZ η E) _ (vectorStabilizer V v) (hV v)
    intro g hg
    apply LinearMap.ext
    intro d
    change coinducedLiftLinear s hZ ε η hη hV hVε f v ((compactInduction s hZ η).ρ g⁻¹ d) = _
    rw [← coinducedLiftLinear_translate, show V.ρ g v = v from hg]

private noncomputable def coinducedLift : Intertwiners V (smoothCoinducedRep s hZ ε η hη hsη r) where
  toLinearMap := (coinducedLiftLinear s hZ ε η hη hV hVε f).codRestrict _
    (coinducedLiftLinear_mem s hZ ε η hη hsη r hV hVε f hf)
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    apply LinearMap.ext
    intro d
    exact coinducedLiftLinear_translate s hZ ε η hη hV hVε f g v d

include hf in
private theorem coinducedLift_counit (x : Intertwiners (compactInduction s hZ ε) V) :
    coinducedCounit s hZ ε η hη hsη r
      ((coinducedLift s hZ ε η hη hsη r hV hVε f hf).comp x) = f x := by
  rw [coinducedCounit_apply]
  change coinducedLiftLinear s hZ ε η hη hV hVε f (x (inducingVector s hZ ε))
    (inducingVector s hZ η) = f x
  rw [coinducedLiftLinear_apply, coPair_seed]
  congr 1
  apply (fixedEvalEquiv s hZ ε hVε).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact averagingProjection_of_mem s.range V hV (evalSeed_fixed s hZ ε x)

include hV hVε in
private theorem coinducedLift_unique (h k : Intertwiners V (smoothCoinducedRep s hZ ε η hη hsη r))
    (hh : ∀ x, coinducedCounit s hZ ε η hη hsη r (h.comp x) = f x)
    (hk : ∀ x, coinducedCounit s hZ ε η hη hsη r (k.comp x) = f x) :
    h = k := by
  let d₀ := inducingVector s hZ η
  have compare (l : Intertwiners V (smoothCoinducedRep s hZ ε η hη hsη r))
      (hl : ∀ x, coinducedCounit s hZ ε η hη hsη r (l.comp x) = f x) (v : V) :
      (l v).val d₀ = f ((fixedEvalEquiv s hZ ε hVε).symm (typeAverage s hV v)) := by
    let L : V →ₗ[ℂ] E :=
      (LinearMap.applyₗ' ℂ d₀).comp ((coinducedSpace s hZ ε η hη hsη r).subtype.comp l.toLinearMap)
    have hi (j : s.range) : L ∘ₗ V.ρ j.val = L := by
      apply LinearMap.ext
      intro w
      change (l (V.ρ j.val w)).val d₀ = (l w).val d₀
      rw [IntertwiningMap.isIntertwining, smoothCoinducedRep_apply]
      rw [show (compactInduction s hZ η).ρ j.val⁻¹ d₀ = d₀ from inducingVector_fixed s hZ η j⁻¹]
    let x := (fixedEvalEquiv s hZ ε hVε).symm (typeAverage s hV v)
    have hav : x (inducingVector s hZ ε) = averagingProjection s.range V hV v :=
      congrArg Subtype.val ((fixedEvalEquiv s hZ ε hVε).apply_symm_apply (typeAverage s hV v))
    calc
      _ = L (averagingProjection s.range V hV v) := (averagingProjection_comp s.range V hV L hi v).symm
      _ = L (x (inducingVector s hZ ε)) := by rw [hav]
      _ = f x := hl x
  apply IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply inducingVector_orbit s hZ η
  intro g
  have orbit (l : Intertwiners V (smoothCoinducedRep s hZ ε η hη hsη r)) :
      (l v).val ((compactInduction s hZ η).ρ g d₀) = (l (V.ρ g⁻¹ v)).val d₀ := by
    rw [IntertwiningMap.isIntertwining, smoothCoinducedRep_apply, inv_inv]
  change (h v).val ((compactInduction s hZ η).ρ g d₀) = (k v).val ((compactInduction s hZ η).ρ g d₀)
  rw [orbit h, orbit k, compare h hh, compare k hk]

private theorem smoothCoinducedRep_coinduced : isCoinduced r ε (smoothCoinducedRep s hZ ε η hη hsη r) := by
  refine ⟨coinducedCounit s hZ ε η hη hsη r, coinducedCounit_balance s hZ ε η hη hsη r, ?_⟩
  intro V hV hVε f hf
  refine ⟨coinducedLift s hZ ε η hη hsη r hV hVε f hf, coinducedLift_counit s hZ ε η hη hsη r hV hVε f hf, ?_⟩
  intro h hh
  exact coinducedLift_unique s hZ ε η hη hsη r hV hVε f h _ hh
    (coinducedLift_counit s hZ ε η hη hsη r hV hVε f hf)

end Coinduced

section Balanced

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {C : Rep.{u} ℂ G} {E : Type u} [AddCommGroup E] [Module ℂ E]
variable (r : HeckeAlgebra C →ₐ[ℂ] Module.End ℂ E)

private noncomputable def balancedTensorRep : Representation ℂ G (C ⊗[ℂ] E) :=
  C.ρ.tprod (Representation.trivial ℂ G E)

private theorem balancedTensorRep_apply (g : G) (c : C) (e : E) :
    balancedTensorRep (C := C) g (c ⊗ₜ[ℂ] e) = C.ρ g c ⊗ₜ[ℂ] e := by
  simp [balancedTensorRep, Representation.tprod_apply]

private noncomputable def balanceRel (a : HeckeAlgebra C) (c : C) (e : E) :
    C ⊗[ℂ] E := MulOpposite.unop a c ⊗ₜ[ℂ] e - c ⊗ₜ[ℂ] r a e

private noncomputable def balanceSubmodule : Submodule ℂ (C ⊗[ℂ] E) :=
  Submodule.span ℂ (Set.range fun p : HeckeAlgebra C × C × E => balanceRel r p.1 p.2.1 p.2.2)

private theorem balanceSubmodule_stable (g : G) :
    balanceSubmodule r ≤ (balanceSubmodule r).comap (balancedTensorRep (C := C) g) := by
  rw [balanceSubmodule, Submodule.span_le]
  rintro _ ⟨⟨a, c, e⟩, rfl⟩
  change balancedTensorRep (C := C) g (balanceRel r a c e) ∈ balanceSubmodule r
  have he := (MulOpposite.unop a).isIntertwining' g
  have hc : C.ρ g (MulOpposite.unop a c) = MulOpposite.unop a (C.ρ g c) :=
    (LinearMap.congr_fun he c).symm
  simp only [balanceRel, map_sub, balancedTensorRep_apply, hc]
  exact Submodule.subset_span (Set.mem_range_self (a, C.ρ g c, e))

private noncomputable def balancedRep : Rep.{u} ℂ G :=
  Rep.of ((balancedTensorRep (C := C)).quotient (balanceSubmodule r)
    (balanceSubmodule_stable r))

private noncomputable abbrev balanceMk : C ⊗[ℂ] E →ₗ[ℂ] balancedRep r :=
  (balanceSubmodule r).mkQ

private theorem balancedRep_apply_mk (g : G) (t : C ⊗[ℂ] E) :
    (balancedRep r).ρ g (balanceMk r t) =
      balanceMk r (balancedTensorRep (C := C) g t) := rfl

private theorem balanceMk_tmul (a : HeckeAlgebra C) (c : C) (e : E) :
    balanceMk r (c ⊗ₜ[ℂ] r a e) =
      balanceMk r (MulOpposite.unop a c ⊗ₜ[ℂ] e) := by
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Set.mem_range_self (a, c, e)))

private noncomputable def balanceUnit : E →ₗ[ℂ] Intertwiners C (balancedRep r) where
  toFun e :=
    { toLinearMap := (balanceMk r).comp ((TensorProduct.mk ℂ C E).flip e)
      isIntertwining' := by
        intro g
        ext c
        exact (balancedRep_apply_mk r g (c ⊗ₜ[ℂ] e)).trans
          (congrArg (balanceMk r) (balancedTensorRep_apply g c e)) |>.symm }
  map_add' e f := by
    ext c
    change balanceMk r (c ⊗ₜ[ℂ] (e + f)) = balanceMk r (c ⊗ₜ[ℂ] e) + balanceMk r (c ⊗ₜ[ℂ] f)
    rw [TensorProduct.tmul_add, map_add]
  map_smul' a e := by
    ext c
    change balanceMk r (c ⊗ₜ[ℂ] (a • e)) = a • balanceMk r (c ⊗ₜ[ℂ] e)
    rw [TensorProduct.tmul_smul, map_smul]

private theorem balanceUnit_lin (a : HeckeAlgebra C) (e : E) :
    balanceUnit r (r a e) = (balanceUnit r e).comp (MulOpposite.unop a) := by
  ext c
  exact balanceMk_tmul r a c e

variable {V : Rep.{u} ℂ G} (f : E →ₗ[ℂ] Intertwiners C V)

private noncomputable def balanceLiftTensor : C ⊗[ℂ] E →ₗ[ℂ] V :=
  TensorProduct.lift (((IntertwiningMap.toLinearMapl C.ρ V.ρ).comp f).flip)

private theorem balanceLiftTensor_tmul (c : C) (e : E) :
    balanceLiftTensor f (c ⊗ₜ[ℂ] e) = f e c := rfl

private theorem balanceSubmodule_le_ker
    (hf : ∀ a e, f (r a e) = (f e).comp (MulOpposite.unop a)) :
    balanceSubmodule r ≤ LinearMap.ker (balanceLiftTensor f) := by
  rw [balanceSubmodule, Submodule.span_le]
  rintro _ ⟨⟨a, c, e⟩, rfl⟩
  change balanceLiftTensor f (balanceRel r a c e) = 0
  rw [balanceRel, map_sub, balanceLiftTensor_tmul, balanceLiftTensor_tmul, hf]
  exact sub_self _

private noncomputable def balanceLift
    (hf : ∀ a e, f (r a e) = (f e).comp (MulOpposite.unop a)) :
    Intertwiners (balancedRep r) V where
  toLinearMap := (balanceSubmodule r).liftQ (balanceLiftTensor f)
    (balanceSubmodule_le_ker r f hf)
  isIntertwining' := by
    intro g
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro c e
    change balanceLiftTensor f (balancedTensorRep (C := C) g (c ⊗ₜ[ℂ] e)) =
      V.ρ g (balanceLiftTensor f (c ⊗ₜ[ℂ] e))
    rw [balancedTensorRep_apply, balanceLiftTensor_tmul, balanceLiftTensor_tmul]
    exact LinearMap.congr_fun ((f e).isIntertwining' g) c

private theorem balancedRep_induced {Z : Subgroup G} (ε : Z →* ℂˣ) :
    isInduced r ε (balancedRep r) := by
  refine ⟨balanceUnit r, balanceUnit_lin r, ?_⟩
  intro V _ _ f hf
  refine ⟨balanceLift r f hf, fun e => ?_, ?_⟩
  · ext c
    rfl
  · intro h hh
    ext v
    obtain ⟨t, rfl⟩ := (balanceSubmodule r).mkQ_surjective v
    have heq : h.toLinearMap.comp (balanceMk r) =
        (balanceLift r f hf).toLinearMap.comp (balanceMk r) := by
      apply TensorProduct.ext'
      intro c e
      exact congrArg (fun k : Intertwiners C V => k c) (hh e)
    exact LinearMap.congr_fun heq t

private theorem balancedRep_genuine {Z : Subgroup G} (ε : Z →* ℂˣ)
    (hC : isGenuine ε C) : isGenuine ε (balancedRep r) := by
  intro z v
  obtain ⟨t, rfl⟩ := (balanceSubmodule r).mkQ_surjective v
  change (balancedRep r).ρ z.val (balanceMk r t) = (ε z : ℂ) • balanceMk r t
  rw [balancedRep_apply_mk, ← map_smul]
  congr 1
  have h : balancedTensorRep (C := C) z.val =
      (ε z : ℂ) • (LinearMap.id : C ⊗[ℂ] E →ₗ[ℂ] C ⊗[ℂ] E) := by
    apply TensorProduct.ext'
    intro c e
    rw [balancedTensorRep_apply, hC z c]
    exact (TensorProduct.smul_tmul' (ε z : ℂ) c e).symm
  exact LinearMap.congr_fun h t

end Balanced

section BalancedFinite

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {C : Rep.{u} ℂ G} {E : Type u} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
variable (r : HeckeAlgebra C →ₐ[ℂ] Module.End ℂ E) (K : Subgroup G)

private def restrictIntertwiner {V W : Rep.{u} ℂ G} (T : Intertwiners V W) :
    IntertwiningMap (V.ρ.comp K.subtype) (W.ρ.comp K.subtype) :=
  ⟨T.toLinearMap, fun k => T.isIntertwining' k.val⟩

private noncomputable abbrev coinvariantEnd (T : Intertwiners C C) :
    Coinvariants (C.ρ.comp K.subtype) →ₗ[ℂ] Coinvariants (C.ρ.comp K.subtype) :=
  Coinvariants.map _ _ (restrictIntertwiner K T)

variable (C) in
private def coinvariantSpanning : Prop :=
  ∃ S : Finset (Coinvariants (C.ρ.comp K.subtype)),
    Submodule.span ℂ
      {y | ∃ x ∈ S, ∃ T : Intertwiners C C, coinvariantEnd K T x = y} = ⊤

private noncomputable def balancedCoinvariantPair :
    Coinvariants (C.ρ.comp K.subtype) →ₗ[ℂ]
      E →ₗ[ℂ] Coinvariants ((balancedRep r).ρ.comp K.subtype) :=
  Coinvariants.lift _ ((LinearMap.llcomp ℂ E (balancedRep r)
    (Coinvariants ((balancedRep r).ρ.comp K.subtype)) (Coinvariants.mk _)).comp
      (((IntertwiningMap.toLinearMapl C.ρ (balancedRep r).ρ).comp (balanceUnit r)).flip))
    (by
      intro k
      apply LinearMap.ext
      intro c
      apply LinearMap.ext
      intro e
      change Coinvariants.mk ((balancedRep r).ρ.comp K.subtype)
        (balanceUnit r e (C.ρ k.val c)) =
          Coinvariants.mk ((balancedRep r).ρ.comp K.subtype) (balanceUnit r e c)
      rw [IntertwiningMap.isIntertwining C.ρ (balancedRep r).ρ]
      exact Coinvariants.mk_self_apply ((balancedRep r).ρ.comp K.subtype) k (balanceUnit r e c))

private theorem balancedCoinvariantPair_apply (c : C) (e : E) :
    balancedCoinvariantPair r K (Coinvariants.mk _ c) e =
      Coinvariants.mk _ (balanceMk r (c ⊗ₜ[ℂ] e)) := rfl

private theorem balancedCoinvariantPair_balance (a : HeckeAlgebra C)
    (v : Coinvariants (C.ρ.comp K.subtype)) (e : E) :
    balancedCoinvariantPair r K (coinvariantEnd K (MulOpposite.unop a) v) e =
      balancedCoinvariantPair r K v (r a e) := by
  obtain ⟨c, rfl⟩ := Coinvariants.mk_surjective _ v
  exact congrArg (Coinvariants.mk ((balancedRep r).ρ.comp K.subtype)) (balanceMk_tmul r a c e).symm

private theorem balancedRep_coinvariant_finite (hC : coinvariantSpanning C K) :
    Module.Finite ℂ (Coinvariants ((balancedRep r).ρ.comp K.subtype)) := by
  classical
  obtain ⟨S, hS⟩ := hC
  let D : Submodule ℂ (Coinvariants ((balancedRep r).ρ.comp K.subtype)) :=
    ⨆ x : S, LinearMap.range (balancedCoinvariantPair r K x.val)
  have hD : D = ⊤ := by
    apply top_unique
    intro v hv
    clear hv
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ v
    obtain ⟨t, rfl⟩ := (balanceSubmodule r).mkQ_surjective v
    change Coinvariants.mk ((balancedRep r).ρ.comp K.subtype) (balanceMk r t) ∈ D
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ht₁ ht₂ => simpa only [map_add] using D.add_mem ht₁ ht₂
    | tmul c e =>
      rw [← balancedCoinvariantPair_apply r K]
      let J : Submodule ℂ (Coinvariants (C.ρ.comp K.subtype)) :=
        ⨅ e : E, D.comap (LinearMap.applyₗ' ℂ e ∘ₗ balancedCoinvariantPair r K)
      have hJ : J = ⊤ := by
        apply top_unique
        rw [← hS, Submodule.span_le]
        rintro _ ⟨x, hx, T, rfl⟩
        apply (Submodule.mem_iInf _).mpr
        intro e
        change balancedCoinvariantPair r K (coinvariantEnd K T x) e ∈ D
        rw [show T = MulOpposite.unop (MulOpposite.op T) from rfl,
          balancedCoinvariantPair_balance]
        exact (le_iSup (fun x : S => LinearMap.range (balancedCoinvariantPair r K x.val)) ⟨x,hx⟩)
          ⟨r (MulOpposite.op T) e, rfl⟩
      have hc : Coinvariants.mk (C.ρ.comp K.subtype) c ∈ J := by simp [hJ]
      exact (Submodule.mem_iInf _).mp hc e
  apply Module.Finite.of_fg_top
  rw [← hD]
  exact Submodule.fg_iSup (fun x : S => LinearMap.range (balancedCoinvariantPair r K x.val))
    (fun x => Submodule.fg_range (balancedCoinvariantPair r K x.val))

end BalancedFinite


section BalancedAdmissible

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {C : Rep.{u} ℂ G} {E : Type u} [AddCommGroup E] [Module ℂ E]
variable (r : HeckeAlgebra C →ₐ[ℂ] Module.End ℂ E)

private theorem balancedRep_smooth (hC : isSmooth C) : isSmooth (balancedRep r) := by
  intro v
  obtain ⟨t, rfl⟩ := (balanceSubmodule r).mkQ_surjective v
  change balanceMk r t ∈ smoothVectors (balancedRep r)
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact (smoothVectors (balancedRep r)).zero_mem
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add]
    exact (smoothVectors (balancedRep r)).add_mem h₁ h₂
  | tmul c e =>
    apply smooth_of_open_fixed _ _ (vectorStabilizer C c) (hC c)
    intro g hg
    rw [balancedRep_apply_mk, balancedTensorRep_apply]
    exact congrArg (fun c' : C => balanceMk r (c' ⊗ₜ[ℂ] e)) hg

variable [Module.Finite ℂ E]

private theorem balancedRep_admissible (hC : isSmooth C)
    (hfg : ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
      coinvariantSpanning C K) : isAdmissible (balancedRep r) := by
  have hsm := balancedRep_smooth r hC
  refine ⟨hsm, ?_⟩
  intro K hKcompact hKopen
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let R : Rep.{u} ℂ K := Rep.of ((balancedRep r).ρ.comp K.subtype)
  have hR : isSmooth R := fun v => (hsm v).preimage continuous_subtype_val
  letI := balancedRep_coinvariant_finite r K (hfg K hKcompact hKopen)
  exact Module.Finite.of_injective _ (invariants_to_coinvariants_injective R hR)

end BalancedAdmissible

section CoinducedFinite

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G)
variable (ε η : Z →* ℂˣ) [CompactSpace s.range]
variable (hη : ∀ z : Z, η z = ε z⁻¹)
variable (hsε : isSmooth (compactInduction s hZ ε))
variable (hsη : isSmooth (compactInduction s hZ η))
variable {E : Type u} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
variable (r : HeckeAlgebra (compactInduction s hZ ε) →ₐ[ℂ] Module.End ℂ E)

include hsε in
private theorem smoothCoinducedRep_admissible
    (hfg : ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
      coinvariantSpanning (compactInduction s hZ η) K) :
    isAdmissible (smoothCoinducedRep s hZ ε η hη hsη r) := by
  classical
  refine ⟨smoothCoinducedRep_smooth s hZ ε η hη hsη r, ?_⟩
  intro K hKcompact hKopen
  obtain ⟨S, hS⟩ := hfg K hKcompact hKopen
  let D := compactInduction s hZ η
  let P := smoothCoinducedRep s hZ ε η hη hsη r
  let Q := Representation.invariants (P.ρ.comp K.subtype)
  let rep : S → D := fun x => (Coinvariants.mk_surjective (D.ρ.comp K.subtype) x.val).choose
  have hrep (x : S) : Coinvariants.mk (D.ρ.comp K.subtype) (rep x) = x.val :=
    (Coinvariants.mk_surjective (D.ρ.comp K.subtype) x.val).choose_spec
  let L : Q →ₗ[ℂ] S → E := LinearMap.pi fun x =>
    (LinearMap.applyₗ' ℂ (rep x)).comp
      ((coinducedSpace s hZ ε η hη hsη r).subtype.comp Q.subtype)
  apply Module.Finite.of_injective L
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro f hf
  change L f = 0 at hf
  let F : Coinvariants (D.ρ.comp K.subtype) →ₗ[ℂ] E := Coinvariants.lift _ f.val.val (by
    intro k
    apply LinearMap.ext
    intro d
    change f.val.val (D.ρ k.val d) = f.val.val d
    have he : P.ρ k.val⁻¹ f.val = f.val := f.property k⁻¹
    have he' := congrArg (fun w : P => w.val d) he
    rwa [smoothCoinducedRep_apply, inv_inv] at he')
  have hF : F = 0 := by
    have hker : LinearMap.ker F = ⊤ := by
      apply top_unique
      rw [← hS, Submodule.span_le]
      rintro _ ⟨x, hx, T, rfl⟩
      let T' := heckeTranspose s hZ η ε (inverseCharacter_symm ε η hη) hsε T
      have hT' : heckeTranspose s hZ ε η hη hsη T' = T :=
        heckeTranspose_involutive s hZ η ε (inverseCharacter_symm ε η hη) hsη hsε T
      let xS : S := ⟨x, hx⟩
      have hx0 : f.val.val (rep xS) = 0 := congrFun hf xS
      rw [← show Coinvariants.mk (D.ρ.comp K.subtype) (rep xS) = x from hrep xS]
      change f.val.val (T (rep xS)) = 0
      rw [← hT']
      exact (f.val.property.1 T' (rep xS)).trans (by rw [hx0, map_zero])
    apply LinearMap.ext
    intro x
    exact (LinearMap.mem_ker.mp (show x ∈ LinearMap.ker F by rw [hker]; trivial))
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  exact congrArg (fun l : Coinvariants (D.ρ.comp K.subtype) →ₗ[ℂ] E =>
    l (Coinvariants.mk (D.ρ.comp K.subtype) d)) hF

end CoinducedFinite

section OrbitCoinvariants

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G) (ε : Z →* ℂˣ)
variable (K : Subgroup G)

private noncomputable def orbitCoinvariant (g : G) :
    Coinvariants ((compactInduction s hZ ε).ρ.comp K.subtype) :=
  Coinvariants.mk _ ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε))

private theorem orbitCoinvariant_mul_left (k : K) (g : G) :
    orbitCoinvariant s hZ ε K (k.val * g) = orbitCoinvariant s hZ ε K g := by
  unfold orbitCoinvariant
  rw [map_mul, Module.End.mul_apply]
  exact Coinvariants.mk_self_apply _ k _

private theorem orbitCoinvariant_mul_right (a : Z × B) (g : G) :
    orbitCoinvariant s hZ ε K (g * liftedProduct s hZ a) =
      (ε a.1 : ℂ) • orbitCoinvariant s hZ ε K g := by
  unfold orbitCoinvariant
  rw [map_mul, Module.End.mul_apply, inducingVector_eigen, map_smul, map_smul]

private theorem orbitCoinvariant_eq_zero_of_conflict
    (hε : Function.Injective ε) (k : K) (g : G) (a : Z × B)
    (ha : a.1 ≠ 1) (he : k.val * g = g * liftedProduct s hZ a) :
    orbitCoinvariant s hZ ε K g = 0 := by
  have h := congrArg (orbitCoinvariant s hZ ε K) he
  rw [orbitCoinvariant_mul_left, orbitCoinvariant_mul_right] at h
  have hu : (ε a.1 : ℂ) ≠ 1 := by
    intro hu
    apply ha
    apply hε
    apply Units.ext
    simpa using hu
  have hz : ((ε a.1 : ℂ) - 1) • orbitCoinvariant s hZ ε K g = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu)

private theorem orbitCoinvariant_span :
    Submodule.span ℂ (Set.range (orbitCoinvariant s hZ ε K)) = ⊤ := by
  let N := Submodule.span ℂ (Set.range (orbitCoinvariant s hZ ε K))
  let Q := Coinvariants ((compactInduction s hZ ε).ρ.comp K.subtype)
  let M : compactInduction s hZ ε →ₗ[ℂ] Q := Coinvariants.mk _
  have h : N.mkQ.comp M = 0 := by
    apply inducingVector_orbit s hZ ε
    intro g
    change N.mkQ (orbitCoinvariant s hZ ε K g) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Set.mem_range_self g))
  apply top_unique
  intro x _
  obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective ((compactInduction s hZ ε).ρ.comp K.subtype) x
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg (fun l => l w) h)

private noncomputable def averagedHecke (hs : isSmooth (compactInduction s hZ ε))
    [CompactSpace s.range] (g : G) :
    Intertwiners (compactInduction s hZ ε) (compactInduction s hZ ε) :=
  (fixedEvalEquiv s hZ ε (compactInduction_genuine s hZ ε)).symm
    (typeAverage s hs ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε)))

private theorem averagedHecke_orbit (hs : isSmooth (compactInduction s hZ ε))
    [CompactSpace s.range] (g t : G) :
    coinvariantEnd K (averagedHecke s hZ ε hs g) (orbitCoinvariant s hZ ε K t) =
      Coinvariants.mk _ ((compactInduction s hZ ε).ρ t
        (averagingProjection s.range (compactInduction s hZ ε) hs
          ((compactInduction s hZ ε).ρ g (inducingVector s hZ ε)))) := by
  change Coinvariants.mk _ (averagedHecke s hZ ε hs g
    ((compactInduction s hZ ε).ρ t (inducingVector s hZ ε))) = _
  rw [averagedHecke, fixedEvalEquiv_symm_apply]
  rfl

end OrbitCoinvariants


section RankContinuity

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)

private theorem upperRoot_continuous : Continuous (upperRoot (F := F)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : F => (upperRoot x).val i j)
  fin_cases i <;> fin_cases j <;>
    simp only [upperRoot_val, cons_val_zero, cons_val_one, head_cons, tail_cons] <;>
      (first | exact continuous_id | exact continuous_const)

private theorem lowerRoot_continuous : Continuous (lowerRoot (F := F)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : F => (lowerRoot x).val i j)
  fin_cases i <;> fin_cases j <;>
    simp only [lowerRoot_val, cons_val_zero, cons_val_one, head_cons, tail_cons] <;>
      (first | exact continuous_id | exact continuous_const)

private theorem upperLift_continuous (hπ : IsCoveringMap π) :
    Continuous (upperLift π hZ hπsurj) :=
  rootLift_continuous π hZ hπsurj upperHom hπ upperRoot_continuous

private theorem lowerLift_continuous (hπ : IsCoveringMap π) :
    Continuous (lowerLift π hZ hπsurj) :=
  rootLift_continuous π hZ hπsurj lowerHom hπ lowerRoot_continuous

variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

include hsπ in
private theorem lift_of_iwahori_factors (g t : G) (a b : iwahori F)
    (h : π g = a.val * π t * b.val) :
    ∃ z : π.ker, g = z.val * s a * t * s b := by
  let p := s a * t * s b
  have hp : π g = π p := by
    have ha : π (s a) = a.val := DFunLike.congr_fun hsπ a
    have hb : π (s b) = b.val := DFunLike.congr_fun hsπ b
    simpa only [p, map_mul, ha, hb] using h
  have hz : g * p⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, hp, map_inv, mul_inv_cancel]
  refine ⟨⟨g * p⁻¹, hz⟩, ?_⟩
  dsimp [p]
  group

end RankContinuity

section TorusInvert

open Matrix.SpecialLinearGroup
variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

include hsπ in
private theorem splitTorus_weylLift_inv (t : F) (ht : t ≠ 0)
    (hvt : ValuativeRel.valuation F t = 1)
    (hc : ValuativeRel.valuation F (1 - (t ^ 2)⁻¹) < 1)
    (hd : ValuativeRel.valuation F (t ^ 2 - 1) < 1)
    (hL : ∀ (x : F) (hx : ValuativeRel.valuation F x < 1),
      splitLower s x hx = lowerLift π hZ hπsurj x) :
    weylLift π hZ hπsurj 1 * splitDiagonal s t ht hvt *
        (weylLift π hZ hπsurj 1)⁻¹ = (splitDiagonal s t ht hvt)⁻¹ := by
  let a := splitDiagonal s t ht hvt
  let w := weylLift π hZ hπsurj (1 : F)
  have ha : π a = diag2 t ht := DFunLike.congr_fun hsπ _
  have hv₁ : ValuativeRel.valuation F (1 : F) ≤ 1 := by simp
  have hvt₂ : ValuativeRel.valuation F (t ^ 2) = 1 := by simp [hvt]
  have hv₃ : ValuativeRel.valuation F (t ^ 2 * (1 : F)) ≤ 1 := by simp [hvt]
  have hphase := weylLift_principal_unit_phase π hZ hπsurj s hsπ 1 (t ^ 2)
    one_ne_zero (pow_ne_zero 2 ht) hvt₂ hv₁ hv₃ (by simpa using hc) (by rw [inv_one, mul_one, Valuation.map_neg]; exact hd) hL
  rw [upperDefect_diagonal π hZ hπsurj s hsπ t ht hvt 1 hv₁ hv₃, mul_left_cancel_iff] at hphase
  rw [← weylLift_diagonal_conj π hZ hπsurj a t ht ha 1] at hphase
  have hsq : splitDiagonal s (t ^ 2) (pow_ne_zero 2 ht) hvt₂ = a ^ 2 := by
    dsimp [a]
    rw [show (splitDiagonal s t ht hvt : G) ^ 2 = _ from pow_two _, ← map_mul]
    change s ⟨diag2 (t ^ 2) _, _⟩ = s _
    apply congrArg s
    apply Subtype.ext
    change diag2 (t ^ 2) (pow_ne_zero 2 ht) = diag2 t ht * diag2 t ht
    simpa only [pow_two] using (diag2_mul_eq t t ht ht).symm
  change (a * w * a⁻¹) * w⁻¹ = _ at hphase
  rw [hsq] at hphase
  have he := congrArg (fun x : G => a⁻¹ * x) hphase
  calc
    w * a * w⁻¹ = (a⁻¹ * ((a * w * a⁻¹) * w⁻¹))⁻¹ := by group
    _ = (a⁻¹ * a ^ 2)⁻¹ := by rw [he]
    _ = a⁻¹ := by group

end TorusInvert

section OrbitQuotients

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type u} [Group B] {Z : Subgroup G}
variable (s : B →* G) (hZ : Z ≤ Subgroup.center G) (ε : Z →* ℂˣ)
variable (K : Subgroup G)

private theorem orbitCoinvariant_mul_split (b : B) (g : G) :
    orbitCoinvariant s hZ ε K (g * s b) = orbitCoinvariant s hZ ε K g := by
  simpa [liftedProduct] using orbitCoinvariant_mul_right s hZ ε K (1, b) g

private theorem orbitCoinvariant_mul_kernel (z : Z) (g : G) :
    orbitCoinvariant s hZ ε K (z.val * g) =
      (ε z : ℂ) • orbitCoinvariant s hZ ε K g := by
  rw [← Subgroup.mem_center_iff.mp (hZ z.property) g]
  simpa [liftedProduct] using orbitCoinvariant_mul_right s hZ ε K (z, 1) g

private theorem averagedHecke_quotient
    (hs : isSmooth (compactInduction s hZ ε)) [CompactSpace s.range]
    (g t : G) (D : Subgroup B) [Fintype (B ⧸ D)]
    (f : B ⧸ D → B) (hf : ∀ i, QuotientGroup.mk (f i) = i)
    (hD : ∀ a ∈ D, ∃ b : B, s a * g = g * s b) :
    coinvariantEnd K (averagedHecke s hZ ε hs g) (orbitCoinvariant s hZ ε K t) =
      ((Fintype.card (B ⧸ D) : ℂ)⁻¹) •
        ∑ i, orbitCoinvariant s hZ ε K (t * s (f i) * g) := by
  let C := compactInduction s hZ ε
  let v := inducingVector s hZ ε
  let j : B → s.range := fun b => ⟨s b, ⟨b, rfl⟩⟩
  have hfix (b : B) : C.ρ (s b) v = v := by
    simpa [liftedProduct, C, v] using inducingVector_eigen s hZ ε (1, b)
  have hsum : averagingProjection s.range C hs (C.ρ g v) =
      ((Fintype.card (B ⧸ D) : ℂ)⁻¹) • ∑ i, C.ρ (s (f i)) (C.ρ g v) := by
    apply averagingProjection_eq_sum s.range C hs (j ∘ f)
    rintro ⟨_, a, rfl⟩
    refine ⟨MulAction.toPerm a, ?_⟩
    intro i
    let i' := a • i
    have he : (QuotientGroup.mk (f i') : B ⧸ D) = QuotientGroup.mk (a * f i) := by
      rw [hf, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hf]
    let d := (f i')⁻¹ * (a * f i)
    obtain ⟨b, hb⟩ := hD d (QuotientGroup.eq.mp he)
    have had : a * f i = f i' * d := by simp [d, i']
    change C.ρ (s a) (C.ρ (s (f i)) (C.ρ g v)) =
      C.ρ (s (f i')) (C.ρ g v)
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, had, map_mul, map_mul,
      Module.End.mul_apply]
    have hd : C.ρ (s d) (C.ρ g v) = C.ρ g v := by
      rw [← Module.End.mul_apply, ← map_mul, hb, map_mul, Module.End.mul_apply, hfix]
    rw [hd]
  rw [averagedHecke_orbit, hsum, map_smul, map_sum, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold orbitCoinvariant
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]

end OrbitQuotients

section IwahoriQuotients

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private abbrev vF := ValuativeRel.valuation F

private abbrev iUpper (x : F) (hx : vF x ≤ 1) : iwahori F :=
  ⟨upperRoot x, upperRoot_mem x hx⟩

private abbrev iLower (x : F) (hx : vF x < 1) : iwahori F :=
  ⟨lowerRoot x, lowerRoot_mem x hx⟩

private noncomputable abbrev iDiagonal (x : F) (hx : x ≠ 0) (hv : vF x = 1) : iwahori F :=
  ⟨diag2 x hx, diagonal_mem x hx hv⟩

private theorem upperRoot_mem_iff (x : F) :
    upperRoot x ∈ iwahori F ↔ vF x ≤ 1 := by
  simp [iwahori_mem_iff, upperRoot_val, Fin.forall_fin_two]

private theorem lowerRoot_mem_iff (x : F) :
    lowerRoot x ∈ iwahori F ↔ vF x < 1 := by
  constructor
  · intro h
    simpa [lowerRoot_val] using (iwahori_mem_iff _).mp h |>.2
  · exact lowerRoot_mem x

private theorem iwahori_LTU (g : iwahori F) :
    ∃ (x t y : F) (hx : vF x ≤ 1) (ht : t ≠ 0)
      (hvt : vF t = 1) (hy : vF y < 1),
      g = iLower y hy * iDiagonal t ht hvt * iUpper x hx := by
  obtain ⟨x, t, y, hx, ht, hvt, hy, he⟩ := iwahori_ULT g⁻¹
  have hx' : vF (-x) ≤ 1 := by rw [Valuation.map_neg]; exact hx
  have hy' : vF (-y) < 1 := by rw [Valuation.map_neg]; exact hy
  have ht' : vF t⁻¹ = 1 := by simp [hvt]
  refine ⟨-x, t⁻¹, -y, hx', inv_ne_zero ht, ht', hy', ?_⟩
  have hu : (iUpper x hx)⁻¹ = iUpper (-x) hx' := by
    apply Subtype.ext
    exact (map_inv (upperHom (F := F)) (Multiplicative.ofAdd x)).symm
  have hl : (iLower y hy)⁻¹ = iLower (-y) hy' := by
    apply Subtype.ext
    exact (map_inv (lowerHom (F := F)) (Multiplicative.ofAdd y)).symm
  have hd : (iDiagonal t ht hvt)⁻¹ = iDiagonal t⁻¹ (inv_ne_zero ht) ht' := by
    apply Subtype.ext
    exact diag2_inv t ht
  simpa only [inv_inv, _root_.mul_inv_rev, hu, hl, hd, mul_assoc] using
    congrArg Inv.inv he

private noncomputable def iwahoriConjDomain (q : SL2 F) : Subgroup (iwahori F) :=
  (iwahori F).comap (((MulAut.conj q).symm.toMonoidHom).comp (iwahori F).subtype)

private theorem iwahoriConjDomain_mem (q : SL2 F) (k : iwahori F) :
    k ∈ iwahoriConjDomain q ↔ q⁻¹ * k.val * q ∈ iwahori F := Iff.rfl

private theorem iwahoriConjDomain_finite (q : SL2 F) :
    Finite (iwahori F ⧸ iwahoriConjDomain q) := by
  letI : CompactSpace (iwahori F) := isCompact_iff_compactSpace.mp iwahori_isCompact
  have ho : IsOpen (iwahoriConjDomain q : Set (iwahori F)) :=
    iwahori_isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  letI := QuotientGroup.discreteTopology ho
  exact finite_of_compact_of_discrete

private theorem iwahori_upperCoset (D : Subgroup (iwahori F))
    (ht : ∀ t ht hvt, iDiagonal t ht hvt ∈ D)
    (hl : ∀ y hy, iLower y hy ∈ D) (a : iwahori F ⧸ D) :
    ∃ x : {x : F // vF x ≤ 1}, QuotientGroup.mk (iUpper x.val x.property) = a := by
  obtain ⟨x, t, y, hx, h₀, hvt, hy, he⟩ := iwahori_ULT a.out
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [← QuotientGroup.out_eq' a, he, mul_assoc,
    QuotientGroup.mk_mul_of_mem _ (D.mul_mem (ht t h₀ hvt) (hl y hy))]

private theorem iwahori_lowerCoset (D : Subgroup (iwahori F))
    (ht : ∀ t ht hvt, iDiagonal t ht hvt ∈ D)
    (hu : ∀ x hx, iUpper x hx ∈ D) (a : iwahori F ⧸ D) :
    ∃ y : {y : F // vF y < 1}, QuotientGroup.mk (iLower y.val y.property) = a := by
  obtain ⟨x, t, y, hx, h₀, hvt, hy, he⟩ := iwahori_LTU a.out
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [← QuotientGroup.out_eq' a, he, mul_assoc,
    QuotientGroup.mk_mul_of_mem _ (D.mul_mem (ht t h₀ hvt) (hu x hx))]

private theorem valuation_sub_le_one {x y : F} (hx : vF x ≤ 1) (hy : vF y ≤ 1) :
    vF (x - y) ≤ 1 := by
  rw [sub_eq_add_neg]
  have hny : vF (-y) ≤ 1 := by rwa [Valuation.map_neg]
  exact (Valuation.map_add_le_max' _ _ _).trans (max_le hx hny)

private theorem upperCoset_eq_iff (D : Subgroup (iwahori F)) (x y : F)
    (hx : vF x ≤ 1) (hy : vF y ≤ 1) :
    (QuotientGroup.mk (iUpper x hx) : iwahori F ⧸ D) = QuotientGroup.mk (iUpper y hy) ↔
      iUpper (y - x) (valuation_sub_le_one hy hx) ∈ D := by
  have he : (iUpper x hx)⁻¹ * iUpper y hy = iUpper (y - x) (valuation_sub_le_one hy hx) := by
    apply Subtype.ext
    change (upperRoot x)⁻¹ * upperRoot y = upperRoot (y - x)
    have h := map_mul (upperHom (F := F)) (Multiplicative.ofAdd x)⁻¹ (Multiplicative.ofAdd y)
    rw [map_inv] at h
    change (upperRoot (-x + y)) = (upperRoot x)⁻¹ * upperRoot y at h
    simpa only [sub_eq_add_neg, add_comm] using h.symm
  rw [QuotientGroup.eq, he]

end IwahoriQuotients

section RankConjugation

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private noncomputable abbrev wF : SL2 F := antiDiagonal 1 one_ne_zero

private theorem wF_inv_val : ((wF : SL2 F)⁻¹).val = !![0, -1; 1, 0] := by
  change ((wF : SL2 F)⁻¹ : SL2 F).val = _
  have hw : (wF : SL2 F)⁻¹ = antiDiagonal (-(1 : F)) (neg_ne_zero.mpr one_ne_zero) := by
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    change !![0, -(1 : F); -(-(1 : F))⁻¹, 0] * !![0, (1 : F); -(1 : F)⁻¹, 0] = 1
    rw [mul_fin_two]
    simp [Matrix.one_fin_two]
  rw [hw]
  change !![0, -(1 : F); -(-(1 : F))⁻¹, 0] = _
  simp

private theorem wF_upper (x : F) :
    (wF : SL2 F)⁻¹ * upperRoot x * wF = lowerRoot (-x) := by
  apply Subtype.ext
  change ((wF : SL2 F)⁻¹).val * (upperRoot x).val * (wF : SL2 F).val = _
  rw [wF_inv_val, upperRoot_val, lowerRoot_val]
  change !![0, -(1 : F); 1, 0] * !![1, x; 0, 1] * !![0, 1; -(1 : F)⁻¹, 0] = _
  rw [mul_fin_two, mul_fin_two]
  simp

private theorem wF_lower (x : F) :
    (wF : SL2 F)⁻¹ * lowerRoot x * wF = upperRoot (-x) := by
  apply Subtype.ext
  change ((wF : SL2 F)⁻¹).val * (lowerRoot x).val * (wF : SL2 F).val = _
  rw [wF_inv_val, upperRoot_val, lowerRoot_val]
  change !![0, -(1 : F); 1, 0] * !![1, 0; x, 1] * !![0, 1; -(1 : F)⁻¹, 0] = _
  rw [mul_fin_two, mul_fin_two]
  simp

private theorem wF_diagonal (t : F) (ht : t ≠ 0) :
    (wF : SL2 F)⁻¹ * diag2 t ht * wF = diag2 t⁻¹ (inv_ne_zero ht) := by
  apply Subtype.ext
  change ((wF : SL2 F)⁻¹).val * (diag2 t ht).val * (wF : SL2 F).val = _
  rw [wF_inv_val, diag2_coe', diag2_coe']
  change !![0, -(1 : F); 1, 0] * !![t, 0; 0, t⁻¹] * !![0, 1; -(1 : F)⁻¹, 0] = _
  rw [mul_fin_two, mul_fin_two]
  simp

private theorem conjugate_mul_inv (a b x : SL2 F) :
    (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b := by group

private theorem diag2_inv_upper (t x : F) (ht : t ≠ 0) :
    (diag2 t ht)⁻¹ * upperRoot x * diag2 t ht = upperRoot (t⁻¹ ^ 2 * x) := by
  have h := diag2_upper_conj t⁻¹ x (inv_ne_zero ht)
  rwa [← diag2_inv t ht, inv_inv] at h

private theorem diag2_inv_lower (t x : F) (ht : t ≠ 0) :
    (diag2 t ht)⁻¹ * lowerRoot x * diag2 t ht = lowerRoot (t ^ 2 * x) := by
  have h := diag2_lower_conj t⁻¹ x (inv_ne_zero ht)
  rwa [inv_inv, ← diag2_inv t ht, inv_inv] at h

private theorem diag2_inv_diagonal (t x : F) (ht : t ≠ 0) (hx : x ≠ 0) :
    (diag2 t ht)⁻¹ * diag2 x hx * diag2 t ht = diag2 x hx := by
  have hc : Commute (diag2 x hx) (diag2 t ht) := by
    rw [Commute, SemiconjBy, diag2_mul_eq, diag2_mul_eq]
    simp [mul_comm]
  rw [mul_assoc, hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem reflect_upper (t x : F) (ht : t ≠ 0) :
    (diag2 t ht * wF)⁻¹ * upperRoot x * (diag2 t ht * wF) =
      lowerRoot (-(t⁻¹ ^ 2 * x)) := by
  rw [conjugate_mul_inv, diag2_inv_upper, wF_upper]

private theorem reflect_lower (t x : F) (ht : t ≠ 0) :
    (diag2 t ht * wF)⁻¹ * lowerRoot x * (diag2 t ht * wF) =
      upperRoot (-(t ^ 2 * x)) := by
  rw [conjugate_mul_inv, diag2_inv_lower, wF_lower]

private theorem reflect_diagonal (t x : F) (ht : t ≠ 0) (hx : x ≠ 0) :
    (diag2 t ht * wF)⁻¹ * diag2 x hx * (diag2 t ht * wF) =
      diag2 x⁻¹ (inv_ne_zero hx) := by
  rw [conjugate_mul_inv, diag2_inv_diagonal, wF_diagonal]

private theorem reflectedDomain_upper (t x : F) (ht : t ≠ 0) (hx : vF x ≤ 1) :
    iUpper x hx ∈ iwahoriConjDomain (diag2 t ht * wF) ↔ vF x < vF t ^ 2 := by
  rw [iwahoriConjDomain_mem]
  change (diag2 t ht * wF)⁻¹ * upperRoot x * (diag2 t ht * wF) ∈ _ ↔ _
  rw [reflect_upper, lowerRoot_mem_iff, Valuation.map_neg, map_mul, map_pow, map_inv₀,
    inv_pow, inv_mul_eq_div, div_lt_one₀ (pow_pos ((Valuation.pos_iff _).mpr ht) _)]

private theorem reflectedDomain_lower (t x : F) (ht : t ≠ 0)
    (hvt : vF t ≤ 1) (hx : vF x < 1) :
    iLower x hx ∈ iwahoriConjDomain (diag2 t ht * wF) := by
  rw [iwahoriConjDomain_mem]
  change (diag2 t ht * wF)⁻¹ * lowerRoot x * (diag2 t ht * wF) ∈ _
  rw [reflect_lower, upperRoot_mem_iff, Valuation.map_neg, map_mul, map_pow]
  exact mul_le_one₀ (pow_le_one₀ zero_le hvt) zero_le hx.le

private theorem reflectedDomain_diagonal (t x : F) (ht : t ≠ 0)
    (hx : x ≠ 0) (hv : vF x = 1) :
    iDiagonal x hx hv ∈ iwahoriConjDomain (diag2 t ht * wF) := by
  rw [iwahoriConjDomain_mem]
  change (diag2 t ht * wF)⁻¹ * diag2 x hx * (diag2 t ht * wF) ∈ _
  rw [reflect_diagonal]
  exact diagonal_mem _ _ (by simp [hv])

private theorem diagonalDomain_upper (t x : F) (ht : t ≠ 0) (hx : vF x ≤ 1) :
    iUpper x hx ∈ iwahoriConjDomain (diag2 t ht) ↔ vF x ≤ vF t ^ 2 := by
  rw [iwahoriConjDomain_mem]
  change (diag2 t ht)⁻¹ * upperRoot x * diag2 t ht ∈ _ ↔ _
  rw [diag2_inv_upper, upperRoot_mem_iff, map_mul, map_pow, map_inv₀,
    inv_pow, inv_mul_eq_div, div_le_one₀ (pow_pos ((Valuation.pos_iff _).mpr ht) _)]

private theorem diagonalDomain_lower (t x : F) (ht : t ≠ 0) (hx : vF x < 1) :
    iLower x hx ∈ iwahoriConjDomain (diag2 t ht) ↔ vF t ^ 2 * vF x < 1 := by
  rw [iwahoriConjDomain_mem]
  change (diag2 t ht)⁻¹ * lowerRoot x * diag2 t ht ∈ _ ↔ _
  rw [diag2_inv_lower, lowerRoot_mem_iff, map_mul, map_pow]

private theorem diagonalDomain_diagonal (t x : F) (ht : t ≠ 0)
    (hx : x ≠ 0) (hv : vF x = 1) :
    iDiagonal x hx hv ∈ iwahoriConjDomain (diag2 t ht) := by
  rw [iwahoriConjDomain_mem]
  change (diag2 t ht)⁻¹ * diag2 x hx * diag2 t ht ∈ _
  rw [diag2_inv_diagonal]
  exact diagonal_mem _ _ hv

end RankConjugation

section IntertwineGeometry

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G)

private theorem split_conj_mul (q : G) (a b : iwahori F)
    (ha : ∃ a' : iwahori F, s a * q = q * s a')
    (hb : ∃ b' : iwahori F, s b * q = q * s b') :
    ∃ c : iwahori F, s (a * b) * q = q * s c := by
  obtain ⟨a', ha⟩ := ha
  obtain ⟨b', hb⟩ := hb
  exact ⟨a' * b', by
    rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]⟩

private theorem iwahori_intertwines_of_ULT (q : G) (D : Subgroup (iwahori F))
    (hu : ∀ x hx, iUpper x hx ∈ D → ∃ b : iwahori F, s (iUpper x hx) * q = q * s b)
    (ht : ∀ t ht hv, iDiagonal t ht hv ∈ D ∧
      ∃ b : iwahori F, s (iDiagonal t ht hv) * q = q * s b)
    (hl : ∀ y hy, iLower y hy ∈ D ∧ ∃ b : iwahori F, s (iLower y hy) * q = q * s b)
    (a : iwahori F) (ha : a ∈ D) :
    ∃ b : iwahori F, s a * q = q * s b := by
  obtain ⟨x, t, y, hx, ht₀, hv, hy, he⟩ := iwahori_ULT a
  obtain ⟨hdt, hst⟩ := ht t ht₀ hv
  obtain ⟨hdl, hsl⟩ := hl y hy
  have hdu : iUpper x hx ∈ D := by
    rw [he] at ha
    exact (D.mul_mem_cancel_right hdl).mp ha |> (D.mul_mem_cancel_right hdt).mp
  rw [he]
  exact split_conj_mul s q _ _ (split_conj_mul s q _ _ (hu x hx hdu) hst) hsl

private theorem iwahori_intertwines_of_LTU (q : G) (D : Subgroup (iwahori F))
    (hl : ∀ y hy, iLower y hy ∈ D → ∃ b : iwahori F, s (iLower y hy) * q = q * s b)
    (ht : ∀ t ht hv, iDiagonal t ht hv ∈ D ∧
      ∃ b : iwahori F, s (iDiagonal t ht hv) * q = q * s b)
    (hu : ∀ x hx, iUpper x hx ∈ D ∧ ∃ b : iwahori F, s (iUpper x hx) * q = q * s b)
    (a : iwahori F) (ha : a ∈ D) :
    ∃ b : iwahori F, s a * q = q * s b := by
  obtain ⟨x, t, y, hx, ht₀, hv, hy, he⟩ := iwahori_LTU a
  obtain ⟨hdt, hst⟩ := ht t ht₀ hv
  obtain ⟨hdu, hsu⟩ := hu x hx
  have hdl : iLower y hy ∈ D := by
    rw [he] at ha
    exact (D.mul_mem_cancel_right hdu).mp ha |> (D.mul_mem_cancel_right hdt).mp
  rw [he]
  exact split_conj_mul s q _ _ (split_conj_mul s q _ _ (hl y hy hdl) hst) hsu

private theorem split_move_of_conj {q x y : G} (h : q⁻¹ * x * q = y) : x * q = q * y := by
  rw [← h]
  group

private theorem lift_inv_diagonal_upper (g : G) (t : F) (ht : t ≠ 0)
    (hg : π g = diag2 t ht) (x : F) :
    g⁻¹ * upperLift π hZ hπsurj x * g = upperLift π hZ hπsurj (t⁻¹ ^ 2 * x) := by
  simpa only [inv_inv] using lift_diagonal_upper π hZ hπsurj g⁻¹ t⁻¹ (inv_ne_zero ht)
    (by rw [map_inv, hg, diag2_inv]) x

private theorem lift_inv_diagonal_lower (g : G) (t : F) (ht : t ≠ 0)
    (hg : π g = diag2 t ht) (x : F) :
    g⁻¹ * lowerLift π hZ hπsurj x * g = lowerLift π hZ hπsurj (t ^ 2 * x) := by
  simpa only [inv_inv] using lift_diagonal_lower π hZ hπsurj g⁻¹ t⁻¹ (inv_ne_zero ht)
    (by rw [map_inv, hg, diag2_inv]) x

private theorem diagonalHecke_intertwines (q : G) (t : F) (ht : t ≠ 0)
    (hq : π q = diag2 t ht)
    (hT : ∀ (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1), Commute (splitDiagonal s u₀ hu hv) q)
    (hU : ∀ (x : F) (hx : vF x ≤ 1), splitUpper s x hx = upperLift π hZ hπsurj x)
    (hL : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (a : iwahori F) (ha : a ∈ iwahoriConjDomain (diag2 t ht)) :
    ∃ b : iwahori F, s a * q = q * s b := by
  let D := iwahoriConjDomain (diag2 t ht)
  have ht' (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1) :
      iDiagonal u₀ hu hv ∈ D ∧
      ∃ b : iwahori F, s (iDiagonal u₀ hu hv) * q = q * s b :=
    ⟨diagonalDomain_diagonal t u₀ ht hu hv, ⟨_, (hT u₀ hu hv).eq⟩⟩
  have hu' (x : F) (hx : vF x ≤ 1) (hd : iUpper x hx ∈ D) :
      ∃ b : iwahori F, s (iUpper x hx) * q = q * s b := by
    have hs : vF (t⁻¹ ^ 2 * x) ≤ 1 := by
      have h := (diagonalDomain_upper t x ht hx).mp hd
      rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_eq_div,
        div_le_one₀ (pow_pos ((Valuation.pos_iff _).mpr ht) _)]
      exact h
    refine ⟨iUpper _ hs, split_move_of_conj ?_⟩
    change q⁻¹ * splitUpper s x hx * q = splitUpper s _ hs
    rw [hU, hU, lift_inv_diagonal_upper π hZ hπsurj q t ht hq]
  have hl' (x : F) (hx : vF x < 1) (hd : iLower x hx ∈ D) :
      ∃ b : iwahori F, s (iLower x hx) * q = q * s b := by
    have hs : vF (t ^ 2 * x) < 1 := by
      rw [map_mul, map_pow]
      exact (diagonalDomain_lower t x ht hx).mp hd
    refine ⟨iLower _ hs, split_move_of_conj ?_⟩
    change q⁻¹ * splitLower s x hx * q = splitLower s _ hs
    rw [hL, hL, lift_inv_diagonal_lower π hZ hπsurj q t ht hq]
  by_cases hv : vF t ≤ 1
  · apply iwahori_intertwines_of_ULT s q D hu' ht' _ a ha
    intro y hy
    have h := (diagonalDomain_lower t y ht hy).mpr
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hv) zero_le).trans_lt
        (by simpa using hy))
    exact ⟨h, hl' y hy h⟩
  · apply iwahori_intertwines_of_LTU s q D hl' ht' _ a ha
    intro x hx
    have h := (diagonalDomain_upper t x ht hx).mpr
      (hx.trans (one_le_pow₀ (le_of_not_ge hv)))
    exact ⟨h, hu' x hx h⟩

private theorem weylLift_upper_conj_inv_one (x : F) :
    (weylLift π hZ hπsurj (1 : F))⁻¹ * upperLift π hZ hπsurj x *
      weylLift π hZ hπsurj (1 : F) = lowerLift π hZ hπsurj (-x) := by
  simpa [weylLift_neg] using weylLift_upper_conj π hZ hπsurj (-(1 : F)) (by simp) x

private theorem reflectedHecke_intertwines (q : G) (t : F) (ht : t ≠ 0)
    (hq : π q = diag2 t ht) (hvt : vF t ≤ 1)
    (M : ValuativeRel.ValueGroupWithZero F) (hM : vF t ^ 2 ≤ M)
    (hT : ∀ (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1), Commute (splitDiagonal s u₀ hu hv) q)
    (hW : ∀ (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1),
      (weylLift π hZ hπsurj (1 : F))⁻¹ * splitDiagonal s u₀ hu hv *
        weylLift π hZ hπsurj (1 : F) = (splitDiagonal s u₀ hu hv)⁻¹)
    (hU : ∀ (x : F) (hx : vF x ≤ 1), vF x ≤ M → splitUpper s x hx = upperLift π hZ hπsurj x)
    (hL : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (a : iwahori F) (ha : a ∈ iwahoriConjDomain (diag2 t ht * wF)) :
    ∃ b : iwahori F, s a * (q * weylLift π hZ hπsurj (1 : F)) =
      (q * weylLift π hZ hπsurj (1 : F)) * s b := by
  let w := weylLift π hZ hπsurj (1 : F)
  let D := iwahoriConjDomain (diag2 t ht * wF)
  have hconj (x : G) : (q * w)⁻¹ * x * (q * w) = w⁻¹ * (q⁻¹ * x * q) * w := by group
  apply iwahori_intertwines_of_ULT s (q * w) D _ _ _ a ha
  · intro x hx hd
    have hdx := (reflectedDomain_upper t x ht hx).mp hd
    have hxf : vF (-(t⁻¹ ^ 2 * x)) < 1 := by
      rw [Valuation.map_neg, map_mul, map_pow, map_inv₀, inv_pow, inv_mul_eq_div,
        div_lt_one₀ (pow_pos ((Valuation.pos_iff _).mpr ht) _)]
      exact hdx
    refine ⟨iLower _ hxf, split_move_of_conj ?_⟩
    change (q * w)⁻¹ * splitUpper s x hx * (q * w) = splitLower s _ hxf
    rw [hU x hx (hdx.le.trans hM), hL, hconj, lift_inv_diagonal_upper π hZ hπsurj q t ht hq]
    exact weylLift_upper_conj_inv_one π hZ hπsurj _
  · intro x hx hv
    refine ⟨reflectedDomain_diagonal t x ht hx hv, (iDiagonal x hx hv)⁻¹, split_move_of_conj ?_⟩
    rw [hconj, map_inv]
    change w⁻¹ * (q⁻¹ * splitDiagonal s x hx hv * q) * w = _
    have hq' : q⁻¹ * splitDiagonal s x hx hv * q = splitDiagonal s x hx hv := by
      rw [mul_assoc, (hT x hx hv).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hq']
    exact hW x hx hv
  · intro x hx
    have hm : vF (-(t ^ 2 * x)) ≤ vF t ^ 2 := by
      rw [Valuation.map_neg, map_mul, map_pow]
      simpa using mul_le_mul_of_nonneg_left hx.le (show 0 ≤ vF t ^ 2 from zero_le)
    have hs := hm.trans (pow_le_one₀ zero_le hvt)
    refine ⟨reflectedDomain_lower t x ht hvt hx, iUpper _ hs, split_move_of_conj ?_⟩
    change (q * w)⁻¹ * splitLower s x hx * (q * w) = splitUpper s _ hs
    rw [hL, hU _ _ (hm.trans hM), hconj, lift_inv_diagonal_lower π hZ hπsurj q t ht hq]
    simpa using weylLift_lower_conj_inv π hZ hπsurj (1 : F) one_ne_zero (t ^ 2 * x)

end IntertwineGeometry

section RootDefects

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

private theorem valuation_add_le_one {x y : F} (hx : vF x ≤ 1) (hy : vF y ≤ 1) :
    vF (x + y) ≤ 1 :=
  (Valuation.map_add_le_max' _ _ _).trans (max_le hx hy)

private theorem splitUpper_add (x y : F) (hx : vF x ≤ 1) (hy : vF y ≤ 1) :
    splitUpper s (x + y) (valuation_add_le_one hx hy) =
      splitUpper s x hx * splitUpper s y hy := by
  change s (iUpper (x + y) (valuation_add_le_one hx hy)) = s (iUpper x hx) * s (iUpper y hy)
  rw [← map_mul]
  apply congrArg s
  apply Subtype.ext
  exact map_mul (upperHom (F := F)) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

private theorem splitUpper_nsmul (x : F) (hx : vF x ≤ 1) (m : ℕ) (hm : vF (m • x) ≤ 1) :
    splitUpper s (m • x) hm = (splitUpper s x hx) ^ m := by
  change s (iUpper (m • x) hm) = (s (iUpper x hx)) ^ m
  rw [← map_pow]
  apply congrArg s
  apply Subtype.ext
  exact map_pow (upperHom (F := F)) (Multiplicative.ofAdd x) m

include hsπ in
private theorem upperSplit_deep (x : F) (hx : vF x ≤ 1)
    (hd : vF x ≤ vF (Nat.card π.ker : F)) :
    splitUpper s x hx = upperLift π hZ hπsurj x := by
  let N := Nat.card π.ker
  have hN : (N : F) ≠ 0 := card_cast_ne_zero π
  let y := x / (N : F)
  have hy : vF y ≤ 1 := valuation_div_le hN hd
  have he : N • y = x := by
    rw [nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ x hN
  have h : π (splitUpper s y hy) = π (upperLift π hZ hπsurj y) :=
    (DFunLike.congr_fun hsπ (iUpper y hy)).trans
      (rootLift_spec π hZ hπsurj upperHom (Multiplicative.ofAdd y)).symm
  have hpow := pow_kernel_card_eq π hZ h
  rw [← splitUpper_nsmul s y hy N (he.symm ▸ hx), ← map_pow] at hpow
  change splitUpper s (N • y) _ = upperLift π hZ hπsurj (N • y) at hpow
  simpa only [he] using hpow

private theorem upperDefect_zero (h : vF (0 : F) ≤ 1) :
    upperDefect π hZ hπsurj s 0 h = 1 := by
  have he : iUpper (0 : F) h = 1 := by
    apply Subtype.ext
    exact map_one (upperHom (F := F))
  change s (iUpper 0 h) * (rootLift π hZ hπsurj upperHom 1)⁻¹ = 1
  simp [he]

include hsπ in
private theorem upperDefect_add (x y : F) (hx : vF x ≤ 1) (hy : vF y ≤ 1) :
    upperDefect π hZ hπsurj s (x + y) (valuation_add_le_one hx hy) =
      upperDefect π hZ hπsurj s x hx * upperDefect π hZ hπsurj s y hy := by
  let X := upperLift π hZ hπsurj x
  let Y := upperLift π hZ hπsurj y
  let a := splitUpper s x hx
  let b := splitUpper s y hy
  have hb : Commute (b * Y⁻¹) X := (Subgroup.mem_center_iff.mp
    (upperDefect_central π hZ hπsurj s hsπ y hy) X).symm
  unfold upperDefect
  rw [splitUpper_add, upperLift_add]
  change (a * b) * (X * Y)⁻¹ = (a * X⁻¹) * (b * Y⁻¹)
  calc
    _ = a * ((b * Y⁻¹) * X⁻¹) := by group
    _ = _ := by rw [hb.inv_right.eq, mul_assoc]

include hsπ in
private theorem upperDefect_vanish_of_square (u₀ x : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1)
    (hx : vF x ≤ 1) (hd : vF x ≤ vF (u₀ ^ 2 - 1)) :
    upperDefect π hZ hπsurj s x hx = 1 := by
  by_cases h : u₀ ^ 2 - 1 = 0
  · have hx0 : x = 0 := by simpa [h] using hd
    subst x
    exact upperDefect_zero π hZ hπsurj s _
  let y := x / (u₀ ^ 2 - 1)
  have hy : vF y ≤ 1 := valuation_div_le h hd
  have hxy := valuation_add_le_one hx hy
  have he : x + y = u₀ ^ 2 * y := by
    have : (u₀ ^ 2 - 1) * y = x := by
      dsimp [y]
      rw [mul_comm, div_mul_cancel₀ _ h]
    linear_combination -this
  have h' := upperDefect_diagonal π hZ hπsurj s hsπ u₀ hu hv y hy (he ▸ hxy)
  have he' (r : F) (hr : x + y = r) :
      upperDefect π hZ hπsurj s r (hr ▸ hxy) =
        upperDefect π hZ hπsurj s (x + y) hxy := by subst r; rfl
  rw [he' _ he, upperDefect_add π hZ hπsurj s hsπ x y hx hy] at h'
  exact mul_right_cancel (h'.trans (one_mul _).symm)

include hsπ in
private theorem unit_sq_principal_of_defect
    (hd : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1)
    (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1) : vF (u₀ ^ 2 - 1) < 1 := by
  by_contra! h
  obtain ⟨x, hx, hn⟩ := hd
  exact hn (upperDefect_vanish_of_square π hZ hπsurj s hsπ u₀ x hu hv hx (hx.trans h))

include hsπ in
private theorem unit_sign_of_defect
    (hd : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1)
    (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1) :
    vF (u₀ - 1) < 1 ∨ vF (u₀ + 1) < 1 := by
  have hu' := unit_sq_principal_of_defect π hZ hπsurj s hsπ hd u₀ hu hv
  rw [show u₀ ^ 2 - 1 = (u₀ - 1) * (u₀ + 1) by ring, map_mul] at hu'
  by_contra! h
  have hm := mul_le_mul' h.1 h.2
  rw [one_mul] at hm
  exact (not_lt_of_ge hm) hu'

private theorem unit_inv_sub_one_small (x : F) (hv : vF x = 1) (h : vF (x - 1) < 1) :
    vF (1 - x⁻¹) < 1 := by
  have hx : x ≠ 0 := by intro he; simp [he] at hv
  rw [show 1 - x⁻¹ = (x - 1) / x by field_simp, map_div₀, hv, div_one]
  exact h

end RootDefects

section RankSetup

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem localfield_uniformizer :
    ∃ t : F, t ≠ 0 ∧ vF t < 1 ∧ ∀ x : F, x ≠ 0 → ∃ m : ℤ, vF x = vF t ^ m := by
  letI : Nontrivial (ValuativeRel.ValueGroupWithZero F)ˣ :=
    ValuativeRel.isNontrivial_iff_nontrivial_units.mp inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := (ValuativeRel.ValueGroupWithZero F)ˣ)
  have hg₁ : g.val ≠ 1 := by
    intro h
    have he : g = 1 := Units.ext h
    obtain ⟨a, b, hab⟩ := exists_pair_ne (ValuativeRel.ValueGroupWithZero F)ˣ
    obtain ⟨i, rfl⟩ := hg a
    obtain ⟨j, rfl⟩ := hg b
    simp [he] at hab
  have hgen : ∃ e : (ValuativeRel.ValueGroupWithZero F)ˣ, e.val < 1 ∧
      Function.Surjective (fun m : ℤ => e ^ m) := by
    rcases lt_or_gt_of_ne hg₁ with h | h
    · exact ⟨g, h, hg⟩
    · refine ⟨g⁻¹, ?_, ?_⟩
      · rw [Units.val_inv_eq_inv_val]
        exact inv_lt_one_of_one_lt₀ h
      · intro x
        obtain ⟨i, hi⟩ := hg x
        exact ⟨-i, by simpa using hi⟩
  obtain ⟨e, he, hgen⟩ := hgen
  obtain ⟨t, ht⟩ := ValuativeRel.valuation_surjective e.val
  have ht₀ : t ≠ 0 := fun h => e.ne_zero (by simpa [h] using ht.symm)
  refine ⟨t, ht₀, ht ▸ he, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hgen (Units.mk0 (vF x) (Valuation.ne_zero_iff _ |>.mpr hx))
  refine ⟨m, ?_⟩
  simpa [ht] using (congrArg Units.val hm).symm

private theorem split_torus_parameter (t x : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (h : ∀ y : F, y ≠ 0 → ∃ m : ℤ, vF y = vF t ^ m) :
    ∃ (m : ℤ) (a : F) (ha : a ≠ 0) (hv : vF a = 1), x = t ^ m * a := by
  obtain ⟨m, hm⟩ := h x hx
  refine ⟨m, x / t ^ m, div_ne_zero hx (zpow_ne_zero _ ht), ?_, ?_⟩
  · rw [map_div₀, map_zpow₀, ← hm, div_self (Valuation.ne_zero_iff _ |>.mpr hx)]
  · rw [mul_comm, div_mul_cancel₀ _ (zpow_ne_zero m ht)]

private theorem diag2_zpow (t : F) (ht : t ≠ 0) (m : ℤ) :
    (diag2 t ht) ^ m = diag2 (t ^ m) (zpow_ne_zero m ht) := by
  have h := (map_zpow (diagonalHom (F := F)) (Units.mk0 t ht) m).symm
  change (diag2 t ht) ^ m = diag2 ((Units.mk0 t ht ^ m : Fˣ).val) (Units.mk0 t ht ^ m : Fˣ).ne_zero at h
  have he : (Units.mk0 t ht ^ m : Fˣ).val = t ^ m := by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  apply Subtype.ext
  rw [congrArg Subtype.val h, diag2_coe', diag2_coe', he]

private theorem wF_times_diag2 (x : F) (hx : x ≠ 0) :
    (wF : SL2 F) * diag2 x hx = antiDiagonal x⁻¹ (inv_ne_zero hx) := by
  apply Subtype.ext
  change !![0, (1 : F); -(1 : F)⁻¹, 0] * (diag2 x hx).val = _
  rw [diag2_coe', mul_fin_two]
  change _ = !![0, x⁻¹; -(x⁻¹)⁻¹, 0]
  simp

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

include hsπ in
private theorem lift_rank_decomposition (t : F) (ht : t ≠ 0)
    (T : G) (hT : π T = diag2 t ht)
    (hval : ∀ y : F, y ≠ 0 → ∃ m : ℤ, vF y = vF t ^ m) (g : G) :
    ∃ (z : π.ker) (a b : iwahori F) (j : Fin 2) (m : ℤ),
      g = z.val * s a * (weylLift π hZ hπsurj (1 : F)) ^ j.val * T ^ m * s b := by
  obtain ⟨a, b, x, hx, h | h⟩ := iwahori_monomial_decomposition (π g)
  · obtain ⟨m, c, hc, hv, rfl⟩ := split_torus_parameter t x ht hx hval
    let d := iDiagonal c hc hv
    have he : π g = a.val * π (T ^ m) * (d * b).val := by
      rw [h, map_zpow, hT, diag2_zpow, ← diag2_mul_eq _ _ (zpow_ne_zero m ht) hc]
      change _ = a.val * _ * (diag2 c hc * b.val)
      simp [mul_assoc]
    obtain ⟨z, hz⟩ := lift_of_iwahori_factors π s hsπ g (T ^ m) a (d * b) he
    exact ⟨z, a, d * b, 0, m, by simpa using hz⟩
  · obtain ⟨m, c, hc, hv, hxc⟩ := split_torus_parameter t x⁻¹ ht (inv_ne_zero hx) hval
    let w := weylLift π hZ hπsurj (1 : F)
    let d := iDiagonal c hc hv
    have he' : (wF : SL2 F) * (diag2 (t ^ m) (zpow_ne_zero m ht) * diag2 c hc) =
        antiDiagonal x hx := by
      rw [diag2_mul_eq, wF_times_diag2]
      apply Subtype.ext
      change !![0, (t ^ m * c)⁻¹; -(t ^ m * c)⁻¹⁻¹, 0] = !![0, x; -x⁻¹, 0]
      rw [← hxc, inv_inv]
    have he : π g = a.val * π (w * T ^ m) * (d * b).val := by
      rw [h, map_mul, map_zpow, hT, diag2_zpow, show π w = wF from weylLift_map π hZ hπsurj 1 one_ne_zero,
        ← he']
      change _ = a.val * _ * (diag2 c hc * b.val)
      simp [mul_assoc]
    obtain ⟨z, hz⟩ := lift_of_iwahori_factors π s hsπ g (w * T ^ m) a (d * b) he
    exact ⟨z, a, d * b, 1, m, by simpa [w, mul_assoc] using hz⟩

end RankSetup

section RankDepth

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (ε : π.ker →* ℂˣ) (K : Subgroup G)

private theorem localfield_deep_roots (hπ : IsCoveringMap π) (hK : IsOpen (K : Set G))
    (L : Finset G) :
    ∃ γ : (ValuativeRel.ValueGroupWithZero F)ˣ, ∀ l ∈ L, ∀ x : F, vF x < γ.val →
      l * upperLift π hZ hπsurj x * l⁻¹ ∈ K ∧
      l * lowerLift π hZ hπsurj x * l⁻¹ ∈ K := by
  let U : G → Set F := fun l => {x | l * upperLift π hZ hπsurj x * l⁻¹ ∈ K}
  let D : G → Set F := fun l => {x | l * lowerLift π hZ hπsurj x * l⁻¹ ∈ K}
  let V : Set F := ⋂ l : L, U l.val ∩ D l.val
  have ho : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro l
    apply IsOpen.inter
    · exact hK.preimage ((continuous_const.mul
        (upperLift_continuous π hZ hπsurj hπ)).mul continuous_const)
    · exact hK.preimage ((continuous_const.mul
        (lowerLift_continuous π hZ hπsurj hπ)).mul continuous_const)
  have h₀ : (0 : F) ∈ V := by
    have hu : upperLift π hZ hπsurj (0 : F) = 1 := map_one _
    have hl : lowerLift π hZ hπsurj (0 : F) = 1 := map_one _
    simp [V, U, D, hu, hl]
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff V).mp (ho.mem_nhds h₀)
  exact ⟨γ, fun l hl x hx => Set.mem_iInter.mp (hγ hx) ⟨l, hl⟩⟩

private theorem localfield_pow_small (t : F) (hvt : vF t < 1)
    (γ : (ValuativeRel.ValueGroupWithZero F)ˣ) :
    ∃ d : ℕ, ∀ a : ℕ, d ≤ a → ∀ x : F, vF x ≤ 1 → vF ((t ^ a) ^ 2 * x) < γ.val := by
  letI : MulArchimedean (ValuativeRel.ValueGroupWithZero F) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  obtain ⟨d, hd⟩ := exists_pow_lt₀ hvt γ
  refine ⟨d, fun a ha x hx => ?_⟩
  rw [map_mul, map_pow, map_pow, ← pow_mul]
  calc
    vF t ^ (a * 2) * vF x ≤ vF t ^ (a * 2) := by
      simpa using mul_le_mul_of_nonneg_left hx (show 0 ≤ vF t ^ (a * 2) from zero_le)
    _ ≤ vF t ^ d := pow_right_anti₀ zero_le hvt.le (by omega)
    _ < γ.val := hd

private theorem orbitCoinvariant_eq_zero_of_split_disagree (hε : Function.Injective ε)
    (hsπ : π.comp s = (iwahori F).subtype)
    (g x : G) (a : iwahori F) (hπx : π x = a.val) (hx : x ≠ s a)
    (hk : g * x * g⁻¹ ∈ K) :
    orbitCoinvariant s hZ ε K g = 0 := by
  have hz : x * (s a)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπx]
    exact mul_inv_eq_one.mpr ((DFunLike.congr_fun hsπ a).symm)
  let z : π.ker := ⟨x * (s a)⁻¹, hz⟩
  have hne : z ≠ 1 := by
    intro h
    have h' := congrArg Subtype.val h
    exact hx (mul_inv_eq_one.mp h')
  apply orbitCoinvariant_eq_zero_of_conflict s hZ ε K hε ⟨g * x * g⁻¹, hk⟩ g (z, a)
    (show z ≠ 1 from hne)
  change (g * x * g⁻¹) * g = g * (x * (s a)⁻¹ * s a)
  group

private theorem diagonal_conjUpper_small (T l : G) (t : F) (ht : t ≠ 0)
    (hT : π T = diag2 t ht) (a : ℕ) (x : F)
    (hk : l * upperLift π hZ hπsurj ((t ^ a) ^ 2 * x) * l⁻¹ ∈ K) :
    (l * T ^ (a : ℤ)) * upperLift π hZ hπsurj x * (l * T ^ (a : ℤ))⁻¹ ∈ K := by
  have hT' : π (T ^ (a : ℤ)) = diag2 (t ^ a) (pow_ne_zero _ ht) := by
    rw [map_zpow, hT, diag2_zpow]
    simp
  convert hk using 1
  rw [show ∀ A B X : G, (A * B) * X * (A * B)⁻¹ = A * (B * X * B⁻¹) * A⁻¹ by
    intros; group,
    lift_diagonal_upper π hZ hπsurj _ _ _ hT']

private theorem diagonal_conjLower_small (T l : G) (t : F) (ht : t ≠ 0)
    (hT : π T = diag2 t ht) (a : ℕ) (x : F)
    (hk : l * lowerLift π hZ hπsurj ((t ^ a) ^ 2 * x) * l⁻¹ ∈ K) :
    (l * T ^ (-(a : ℤ))) * lowerLift π hZ hπsurj x * (l * T ^ (-(a : ℤ)))⁻¹ ∈ K := by
  have hT' : π (T ^ (-(a : ℤ))) = diag2 (t ^ a)⁻¹ (inv_ne_zero (pow_ne_zero _ ht)) := by
    rw [map_zpow, hT, diag2_zpow]
    simp
  convert hk using 1
  rw [show ∀ A B X : G, (A * B) * X * (A * B)⁻¹ = A * (B * X * B⁻¹) * A⁻¹ by
    intros; group,
    lift_diagonal_lower π hZ hπsurj _ _ _ hT', inv_inv]

end RankDepth

section RankSpan

open Representation
open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

include hsπ in
private theorem orbit_rank_normalForm (t : F) (ht : t ≠ 0)
    (T : G) (hT : π T = diag2 t ht)
    (hval : ∀ y : F, y ≠ 0 → ∃ m : ℤ, vF y = vF t ^ m)
    (L : Finset G)
    (hL : ∀ (a : iwahori F) (j : Fin 2), ∃ k : K, ∃ l ∈ L,
      s a * (weylLift π hZ hπsurj (1 : F)) ^ j.val = k.val * l)
    (g : G) :
    ∃ (l : G) (m : ℤ) (z : π.ker), l ∈ L ∧
      orbitCoinvariant s hZ ε K g = (ε z : ℂ) • orbitCoinvariant s hZ ε K (l * T ^ m) := by
  obtain ⟨z, a, b, j, m, he⟩ := lift_rank_decomposition π hZ hπsurj s hsπ t ht T hT hval g
  obtain ⟨k, l, hl, hkl⟩ := hL a j
  refine ⟨l, m, z, hl, ?_⟩
  rw [he, orbitCoinvariant_mul_split, mul_assoc z.val, hkl, mul_assoc z.val,
    orbitCoinvariant_mul_kernel, mul_assoc k.val, orbitCoinvariant_mul_left]

private theorem coinvariantEnd_comp {C : Rep.{u} ℂ G} (A B : Intertwiners C C)
    (v : Coinvariants (C.ρ.comp K.subtype)) :
    coinvariantEnd K (A.comp B) v = coinvariantEnd K A (coinvariantEnd K B v) := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ v
  rfl

private theorem coinvariantSpanning_of_rank_recurrence (T : G) (L : Finset G) (d : ℕ)
    (hcover : ∀ g : G, ∃ (l : G) (m : ℤ) (z : π.ker), l ∈ L ∧
      orbitCoinvariant s hZ ε K g = (ε z : ℂ) • orbitCoinvariant s hZ ε K (l * T ^ m))
    (hstep : ∀ N : Submodule ℂ (Coinvariants ((compactInduction s hZ ε).ρ.comp K.subtype)),
      (∀ (A : Intertwiners (compactInduction s hZ ε) (compactInduction s hZ ε)) v,
        v ∈ N → coinvariantEnd K A v ∈ N) →
      ∀ m : ℤ, d < m.natAbs →
        (∀ (m' : ℤ), m'.natAbs < m.natAbs → ∀ l ∈ L,
          orbitCoinvariant s hZ ε K (l * T ^ m') ∈ N) →
        ∀ l ∈ L, orbitCoinvariant s hZ ε K (l * T ^ m) ∈ N) :
    coinvariantSpanning (compactInduction s hZ ε) K := by
  classical
  let C := compactInduction s hZ ε
  let O := orbitCoinvariant s hZ ε K
  let f : G × ℤ → Coinvariants (C.ρ.comp K.subtype) := fun p => O (p.1 * T ^ p.2)
  let S := (L ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ)).image f
  let U : Set (Coinvariants (C.ρ.comp K.subtype)) :=
    {y | ∃ x ∈ S, ∃ A : Intertwiners C C, coinvariantEnd K A x = y}
  let N := Submodule.span ℂ U
  refine ⟨S, ?_⟩
  change N = ⊤
  have hstable (A : Intertwiners C C) (v) (hv : v ∈ N) : coinvariantEnd K A v ∈ N := by
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, B, rfl⟩ := hy
      exact Submodule.subset_span ⟨x, hx, A.comp B, coinvariantEnd_comp K A B x⟩
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact N.smul_mem r hx
  have hall (m : ℤ) : ∀ l ∈ L, O (l * T ^ m) ∈ N := by
    induction m using (measure Int.natAbs).wf.induction with
    | h m ihm =>
      intro l hl
      by_cases hd : d < m.natAbs
      · exact hstep N hstable m hd ihm l hl
      · have hm : m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
          rw [Finset.mem_Icc]
          omega
        have hx : O (l * T ^ m) ∈ S := Finset.mem_image.mpr
          ⟨(l, m), Finset.mem_product.mpr ⟨hl, hm⟩, rfl⟩
        apply Submodule.subset_span
        refine ⟨_, hx, IntertwiningMap.id C.ρ, ?_⟩
        obtain ⟨u, hu⟩ := Coinvariants.mk_surjective (C.ρ.comp K.subtype) (O (l * T ^ m))
        rw [← hu]
        rfl
  apply top_unique
  rw [← orbitCoinvariant_span s hZ ε K, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨l, m, z, hl, he⟩ := hcover g
  rw [he]
  exact N.smul_mem _ (hall m l hl)

end RankSpan

section RankDiagonal

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (ε : π.ker →* ℂˣ) (K : Subgroup G)

private theorem averagedHecke_quotient_absorb
    (hs : isSmooth (compactInduction s hZ ε)) [CompactSpace s.range]
    (q a : G) (D : Subgroup (iwahori F)) [Fintype (iwahori F ⧸ D)]
    (f : iwahori F ⧸ D → iwahori F) (hf : ∀ i, QuotientGroup.mk (f i) = i)
    (hD : ∀ b ∈ D, ∃ c : iwahori F, s b * q = q * s c)
    (hK : ∀ i, a * s (f i) * a⁻¹ ∈ K) :
    coinvariantEnd K (averagedHecke s hZ ε hs q) (orbitCoinvariant s hZ ε K a) =
      orbitCoinvariant s hZ ε K (a * q) := by
  classical
  rw [averagedHecke_quotient s hZ ε K hs q a D f hf hD]
  have h (i : iwahori F ⧸ D) : orbitCoinvariant s hZ ε K (a * s (f i) * q) =
      orbitCoinvariant s hZ ε K (a * q) := by
    let k : K := ⟨a * s (f i) * a⁻¹, hK i⟩
    have he : a * s (f i) * q = k.val * (a * q) := by dsimp [k]; group
    rw [he, orbitCoinvariant_mul_left]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

private theorem diagonalHecke_absorbed
    (hs : isSmooth (compactInduction s hZ ε)) [CompactSpace s.range]
    (q a : G) (t : F) (ht : t ≠ 0) (hq : π q = diag2 t ht)
    (hT : ∀ (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1), Commute (splitDiagonal s u₀ hu hv) q)
    (hU : ∀ (x : F) (hx : vF x ≤ 1), splitUpper s x hx = upperLift π hZ hπsurj x)
    (hL : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (hdepthU : vF t ≤ 1 → ∀ x : F, vF x ≤ 1 → a * upperLift π hZ hπsurj x * a⁻¹ ∈ K)
    (hdepthL : 1 < vF t → ∀ x : F, vF x < 1 → a * lowerLift π hZ hπsurj x * a⁻¹ ∈ K) :
    coinvariantEnd K (averagedHecke s hZ ε hs q) (orbitCoinvariant s hZ ε K a) =
      orbitCoinvariant s hZ ε K (a * q) := by
  classical
  let D := iwahoriConjDomain (diag2 t ht)
  letI : Finite (iwahori F ⧸ D) := iwahoriConjDomain_finite _
  letI := Fintype.ofFinite (iwahori F ⧸ D)
  have hD := diagonalHecke_intertwines π hZ hπsurj s q t ht hq hT hU hL
  by_cases hv : vF t ≤ 1
  · have hL' (y : F) (hy : vF y < 1) : iLower y hy ∈ D :=
      (diagonalDomain_lower t y ht hy).mpr
        ((mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hv) zero_le).trans_lt
          (by simpa using hy))
    choose f hf using iwahori_upperCoset D (fun x hx h => diagonalDomain_diagonal t x ht hx h) hL'
    apply averagedHecke_quotient_absorb (π := π) (hZ := hZ) (s := s) (ε := ε) (K := K) hs q a D (fun i => iUpper (f i).val (f i).property) hf hD
    intro i
    change a * splitUpper s (f i).val (f i).property * a⁻¹ ∈ K
    rw [hU]
    exact hdepthU hv _ (f i).property
  · have hU' (x : F) (hx : vF x ≤ 1) : iUpper x hx ∈ D :=
      (diagonalDomain_upper t x ht hx).mpr (hx.trans (one_le_pow₀ (le_of_not_ge hv)))
    choose f hf using iwahori_lowerCoset D (fun x hx h => diagonalDomain_diagonal t x ht hx h) hU'
    apply averagedHecke_quotient_absorb (π := π) (hZ := hZ) (s := s) (ε := ε) (K := K) hs q a D (fun i => iLower (f i).val (f i).property) hf hD
    intro i
    change a * splitLower s (f i).val (f i).property * a⁻¹ ∈ K
    rw [hL]
    exact hdepthL (lt_of_not_ge hv) _ (f i).property

include hZ in
private theorem diagonalUnit_commute_pow (hsπ : π.comp s = (iwahori F).subtype)
    (T : G) (t : F) (ht : t ≠ 0) (hT : π T = diag2 t ht)
    (u₀ : F) (hu : u₀ ≠ 0) (hv : vF u₀ = 1) :
    Commute (splitDiagonal s u₀ hu hv) (T ^ Nat.card π.ker) := by
  apply Commute.symm
  apply lift_power_commute π hZ
  change Commute (π (s (iDiagonal u₀ hu hv))) (π T)
  rw [show π (s (iDiagonal u₀ hu hv)) = diag2 u₀ hu from DFunLike.congr_fun hsπ _, hT]
  show diag2 u₀ hu * diag2 t ht = diag2 t ht * diag2 u₀ hu
  rw [diag2_mul_eq, diag2_mul_eq]
  simp [mul_comm]

end RankDiagonal

section RankMatched

open Representation
open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

include hsπ in
private theorem rank_both_agree_step
    (hsm : isSmooth (compactInduction s hZ ε)) [CompactSpace s.range]
    (t : F) (ht : t ≠ 0) (hvt : vF t < 1) (T l : G) (hT : π T = diag2 t ht)
    (a : ℕ)
    (hU : ∀ (x : F) (hx : vF x ≤ 1), splitUpper s x hx = upperLift π hZ hπsurj x)
    (hL : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (hu : ∀ x : F, vF x ≤ 1 → (l * T ^ (a : ℤ)) * upperLift π hZ hπsurj x *
      (l * T ^ (a : ℤ))⁻¹ ∈ K)
    (hd : ∀ x : F, vF x < 1 → (l * T ^ (-(a : ℤ))) * lowerLift π hZ hπsurj x *
      (l * T ^ (-(a : ℤ)))⁻¹ ∈ K) :
    let N := Nat.card π.ker
    (coinvariantEnd K (averagedHecke s hZ ε hsm (T ^ N))
      (orbitCoinvariant s hZ ε K (l * T ^ (a : ℤ))) =
      orbitCoinvariant s hZ ε K (l * T ^ ((a : ℤ) + N))) ∧
    (coinvariantEnd K (averagedHecke s hZ ε hsm (T ^ N)⁻¹)
      (orbitCoinvariant s hZ ε K (l * T ^ (-(a : ℤ)))) =
      orbitCoinvariant s hZ ε K (l * T ^ (-(a : ℤ) - N))) := by
  dsimp only
  let N := Nat.card π.ker
  let q := T ^ N
  let v := t ^ N
  have hv : v ≠ 0 := pow_ne_zero _ ht
  have hq : π q = diag2 v hv := by
    change π (T ^ N) = _
    rw [map_pow, hT, ← zpow_natCast, diag2_zpow]
    simp [v]
  have hq' : π q⁻¹ = diag2 v⁻¹ (inv_ne_zero hv) := by rw [map_inv, hq, diag2_inv]
  have hN : 0 < N := Nat.card_pos
  have hvlt : vF v < 1 := by
    dsimp [v]
    rw [map_pow]
    exact pow_lt_one₀ zero_le hvt hN.ne'
  have hvilt : 1 < vF v⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hv)).mpr hvlt
  have hcomm (u₀ : F) (hu₀ : u₀ ≠ 0) (hv₀ : vF u₀ = 1) :
      Commute (splitDiagonal s u₀ hu₀ hv₀) q :=
    diagonalUnit_commute_pow π hZ s hsπ T t ht hT u₀ hu₀ hv₀
  constructor
  · have hh := diagonalHecke_absorbed π hZ hπsurj s ε K hsm q (l * T ^ (a : ℤ)) v hv
      hq hcomm hU hL (fun _ => hu) (fun h => (not_lt_of_ge hvlt.le h).elim)
    simpa only [q, mul_assoc, zpow_natCast, zpow_add] using hh
  · have hh := diagonalHecke_absorbed π hZ hπsurj s ε K hsm q⁻¹ (l * T ^ (-(a : ℤ)))
      v⁻¹ (inv_ne_zero hv) hq' (fun u₀ hu₀ hv₀ => (hcomm u₀ hu₀ hv₀).inv_right)
      hU hL (fun h => (not_le_of_gt hvilt h).elim) (fun _ => hd)
    simpa only [q, mul_assoc, zpow_natCast, sub_eq_add_neg, zpow_add, zpow_neg] using hh

include hsπ in
private theorem rank_both_disagree_step
    (hε : Function.Injective ε) (T l : G) (a : ℕ)
    (hU : ¬ ∀ (x : F) (hx : vF x ≤ 1), splitUpper s x hx = upperLift π hZ hπsurj x)
    (hL : ¬ ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (hu : ∀ x : F, vF x ≤ 1 → (l * T ^ (a : ℤ)) * upperLift π hZ hπsurj x *
      (l * T ^ (a : ℤ))⁻¹ ∈ K)
    (hd : ∀ x : F, vF x < 1 → (l * T ^ (-(a : ℤ))) * lowerLift π hZ hπsurj x *
      (l * T ^ (-(a : ℤ)))⁻¹ ∈ K) :
    orbitCoinvariant s hZ ε K (l * T ^ (a : ℤ)) = 0 ∧
      orbitCoinvariant s hZ ε K (l * T ^ (-(a : ℤ))) = 0 := by
  push Not at hU hL
  obtain ⟨x, hx, hxe⟩ := hU
  obtain ⟨y, hy, hye⟩ := hL
  constructor
  · exact orbitCoinvariant_eq_zero_of_split_disagree π hZ s ε K hε hsπ _
      (upperLift π hZ hπsurj x) (iUpper x hx) (rootLift_spec π hZ hπsurj upperHom _) hxe.symm
      (hu x hx)
  · exact orbitCoinvariant_eq_zero_of_split_disagree π hZ s ε K hε hsπ _
      (lowerLift π hZ hπsurj y) (iLower y hy) (rootLift_spec π hZ hπsurj lowerHom _) hye.symm
      (hd y hy)

end RankMatched

section RankLeading

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

include hsπ in
private theorem upperDefect_mem_ker (x : F) (hx : vF x ≤ 1) :
    upperDefect π hZ hπsurj s x hx ∈ π.ker := by
  rw [MonoidHom.mem_ker, upperDefect, map_mul, map_inv]
  apply mul_inv_eq_one.mpr
  exact (DFunLike.congr_fun hsπ (iUpper x hx)).trans
    (rootLift_spec π hZ hπsurj upperHom (Multiplicative.ofAdd x)).symm

set_option maxHeartbeats 500000 in
include hsπ in
private theorem reflectedOrbit_unit (a q : G) (t : F) (ht : t ≠ 0)
    (hvt : vF t ≤ 1) (hq : π q = diag2 t ht)
    (hU : ∀ (x : F) (hx : vF x ≤ 1), vF x ≤ vF t ^ 2 →
      splitUpper s x hx = upperLift π hZ hπsurj x)
    (b : F) (hb : b ≠ 0) (hv : vF b = 1)
    (hd : a * lowerLift π hZ hπsurj b⁻¹ * a⁻¹ ∈ K) :
    orbitCoinvariant s hZ ε K (a * splitUpper s b hv.le *
        (q * weylLift π hZ hπsurj (1 : F))) =
      (ε ⟨_, upperDefect_mem_ker π hZ hπsurj s hsπ b hv.le⟩ : ℂ) •
        orbitCoinvariant s hZ ε K
          (a * weylLift π hZ hπsurj b * q * weylLift π hZ hπsurj (1 : F)) := by
  let z : π.ker := ⟨_, upperDefect_mem_ker π hZ hπsurj s hsπ b hv.le⟩
  let L := lowerLift π hZ hπsurj b⁻¹
  let W := weylLift π hZ hπsurj b
  let w := weylLift π hZ hπsurj (1 : F)
  let k : K := ⟨a * L * a⁻¹, hd⟩
  let x := -(t ^ 2 * b⁻¹)
  have hvx : vF x = vF t ^ 2 := by
    dsimp [x]
    rw [Valuation.map_neg, map_mul, map_pow, map_inv₀, hv, inv_one, mul_one]
  have hx : vF x ≤ 1 := hvx.trans_le (pow_le_one₀ zero_le hvt)
  have hmove : L * (q * w) = (q * w) * splitUpper s x hx := by
    apply split_move_of_conj
    rw [show (q * w)⁻¹ * L * (q * w) = w⁻¹ * (q⁻¹ * L * q) * w by group]
    dsimp only [L]
    rw [lift_inv_diagonal_lower π hZ hπsurj q t ht hq]
    have he := weylLift_lower_conj_inv π hZ hπsurj (1 : F) one_ne_zero (t ^ 2 * b⁻¹)
    change w⁻¹ * _ * w = _
    rw [he, hU x hx hvx.le]
    simp [x]
  have hsplit : splitUpper s b hv.le = z.val * (L * W * L) := by
    rw [upperLift_weyl_lower π hZ hπsurj b hb]
    change _ = (splitUpper s b hv.le * (upperLift π hZ hπsurj b)⁻¹) * _
    group
  have hz : a * z.val = z.val * a := (Subgroup.mem_center_iff.mp (hZ z.property) a)
  have he : a * splitUpper s b hv.le * (q * w) =
      z.val * (k.val * ((a * W * q * w) * splitUpper s x hx)) := by
    rw [hsplit, ← mul_assoc a, hz]
    dsimp only [k]
    calc
      _ = z.val * ((a * L * W) * (L * (q * w))) := by group
      _ = _ := by rw [hmove]; group
  rw [he, orbitCoinvariant_mul_kernel, orbitCoinvariant_mul_left]
  exact congrArg ((ε z : ℂ) • ·) (orbitCoinvariant_mul_split s hZ ε K (iUpper x hx) _)

end RankLeading

section RankLeadingPhase

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

private theorem reflectedUnit_phase_aux (a q W W' w : G) (d : iwahori F) (z z' : π.ker)
    (he : z.val * W = z'.val * s d * W')
    (hT : Commute (s d) q)
    (h₁ : s d * W' = W' * (s d)⁻¹) (h₂ : s d * w = w * (s d)⁻¹) :
    (ε z : ℂ) • orbitCoinvariant s hZ ε K (a * W * q * w) =
      (ε z' : ℂ) • orbitCoinvariant s hZ ε K (a * W' * q * w) := by
  have hz : a * z.val = z.val * a := Subgroup.mem_center_iff.mp (hZ z.property) a
  have hz' : a * z'.val = z'.val * a := Subgroup.mem_center_iff.mp (hZ z'.property) a
  have hinv : (s d)⁻¹ * w = w * s d := by
    calc
      _ = (s d)⁻¹ * ((s d * w) * s d) := by rw [h₂]; group
      _ = _ := by group
  have hg : z.val * (a * W * q * w) = z'.val * (a * W' * q * w * s d) := by
    calc
      _ = a * (z.val * W) * q * w := by rw [← mul_assoc a, hz]; group
      _ = (a * z'.val) * (s d * W') * q * w := by rw [he]; group
      _ = z'.val * (a * W' * ((s d)⁻¹ * q) * w) := by rw [hz', h₁]; group
      _ = z'.val * (a * W' * q * ((s d)⁻¹ * w)) := by rw [hT.inv_left.eq]; group
      _ = _ := by rw [hinv]; group
  have h := congrArg (orbitCoinvariant s hZ ε K) hg
  rwa [orbitCoinvariant_mul_kernel, orbitCoinvariant_mul_kernel, orbitCoinvariant_mul_split] at h

include hsπ in
private theorem reflectedUnit_phase (a q : G) (b u₀ : F) (hb : b ≠ 0) (hu : u₀ ≠ 0)
    (hvb : vF b = 1) (hvu : vF u₀ = 1) (hprincipal : vF (u₀ - 1) < 1)
    (hL : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (hT : Commute (splitDiagonal s u₀ hu hvu) q)
    (hWb : splitDiagonal s u₀ hu hvu * weylLift π hZ hπsurj b =
      weylLift π hZ hπsurj b * (splitDiagonal s u₀ hu hvu)⁻¹)
    (hW : splitDiagonal s u₀ hu hvu * weylLift π hZ hπsurj (1 : F) =
      weylLift π hZ hπsurj (1 : F) * (splitDiagonal s u₀ hu hvu)⁻¹)
    (hx : vF (u₀ * b) ≤ 1) :
    (ε ⟨_, upperDefect_mem_ker π hZ hπsurj s hsπ (u₀ * b) hx⟩ : ℂ) •
      orbitCoinvariant s hZ ε K
        (a * weylLift π hZ hπsurj (u₀ * b) * q * weylLift π hZ hπsurj (1 : F)) =
    (ε ⟨_, upperDefect_mem_ker π hZ hπsurj s hsπ b hvb.le⟩ : ℂ) •
      orbitCoinvariant s hZ ε K
        (a * weylLift π hZ hπsurj b * q * weylLift π hZ hπsurj (1 : F)) := by
  have hc : vF ((1 - u₀⁻¹) * b⁻¹) < 1 := by
    rw [map_mul, map_inv₀, hvb, inv_one, mul_one]
    exact unit_inv_sub_one_small u₀ hvu hprincipal
  have hd : vF (-(u₀ - 1) * b⁻¹) < 1 := by
    rwa [map_mul, map_inv₀, hvb, inv_one, mul_one, Valuation.map_neg]
  have he := weylLift_principal_unit_phase π hZ hπsurj s hsπ b u₀ hb hu hvu hvb.le hx hc hd hL
  refine reflectedUnit_phase_aux π hZ s ε K a q _ _ _ (iDiagonal u₀ hu hvu) _ _ ?_ hT hWb hW
  change upperDefect π hZ hπsurj s (u₀ * b) hx * weylLift π hZ hπsurj (u₀ * b) =
    upperDefect π hZ hπsurj s b hvb.le * splitDiagonal s u₀ hu hvu * weylLift π hZ hπsurj b
  rw [← he]
  group

end RankLeadingPhase

section RankHeight

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private def sl2Bound (r : ValuativeRel.ValueGroupWithZero F) (A : SL2 F) : Prop :=
  ∀ i j, vF (A.val i j) < r

private theorem sl2Bound_mul_left {r : ValuativeRel.ValueGroupWithZero F} {A B : SL2 F}
    (hA : ∀ i j, vF (A.val i j) ≤ 1) (hB : sl2Bound r B) : sl2Bound r (A * B) := by
  intro i j
  change vF ((A.val * B.val) i j) < r
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (Valuation.map_add _ _ _).trans_lt
  refine max_lt_iff.mpr ⟨?_, ?_⟩
  all_goals
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hA i _)).trans_lt (hB _ j)

private theorem sl2Bound_mul_right {r : ValuativeRel.ValueGroupWithZero F} {A B : SL2 F}
    (hA : sl2Bound r A) (hB : ∀ i j, vF (B.val i j) ≤ 1) : sl2Bound r (A * B) := by
  intro i j
  change vF ((A.val * B.val) i j) < r
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (Valuation.map_add _ _ _).trans_lt
  refine max_lt_iff.mpr ⟨?_, ?_⟩
  all_goals
    rw [map_mul]
    exact (mul_le_of_le_one_right' (hB _ j)).trans_lt (hA i _)

private theorem iwahori_entries_le_one (a : iwahori F) : ∀ i j, vF (a.val.val i j) ≤ 1 :=
  ((iwahori_mem_iff a.val).mp a.property).1

private theorem wF_entries_le_one (j : ℕ) (hj : j < 2) :
    ∀ i k, vF ((((wF : SL2 F) ^ j)⁻¹).val i k) ≤ 1 := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with (rfl | rfl)
  · simp [Matrix.one_fin_two, Fin.forall_fin_two]
  · simp only [pow_one, wF_inv_val, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [Valuation.map_neg]

private theorem sl2Bound_normalForm {r : ValuativeRel.ValueGroupWithZero F}
    {g : SL2 F} {a b : iwahori F} {j : Fin 2} {x : F} {hx : x ≠ 0}
    (he : g = a.val * (wF : SL2 F) ^ j.val * diag2 x hx * b.val)
    (hg : sl2Bound r g) :
    vF x < r ∧ vF x⁻¹ < r := by
  have h₁ := sl2Bound_mul_left (iwahori_entries_le_one a⁻¹) hg
  have h₂ := sl2Bound_mul_left (wF_entries_le_one j.val j.isLt) h₁
  have h₃ := sl2Bound_mul_right h₂ (iwahori_entries_le_one b⁻¹)
  change sl2Bound r (((wF : SL2 F) ^ j.val)⁻¹ * (a.val⁻¹ * g) * b.val⁻¹) at h₃
  rw [he, show ∀ A B D C : SL2 F,
      B⁻¹ * (A⁻¹ * (A * B * D * C)) * C⁻¹ = D by intros; group] at h₃
  exact ⟨by simpa [diag2_coe'] using h₃ 0 0, by simpa [diag2_coe'] using h₃ 1 1⟩

private theorem zpow_natAbs_lt_of_bound (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (m : ℤ) (d : ℕ) (h : vF (t ^ m) < vF t ^ (-(d : ℤ)))
    (hi : vF (t ^ m)⁻¹ < vF t ^ (-(d : ℤ))) : m.natAbs < d := by
  have hpos := (Valuation.pos_iff (vF : Valuation F _)).mpr ht
  rw [map_zpow₀] at h
  rw [map_inv₀, map_zpow₀, ← _root_.zpow_neg] at hi
  have h₁ := (zpow_lt_zpow_iff_right_of_lt_one₀ hpos hvt).mp h
  have h₂ := (zpow_lt_zpow_iff_right_of_lt_one₀ hpos hvt).mp hi
  omega

end RankHeight

section RankRemainder

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem reflected_nonunit_entries (t u₀ b : F) (ht : t ≠ 0) (hu : u₀ ≠ 0)
    (hvt : vF t < 1) (hvu : vF u₀ < 1) (hb : vF b < 1) :
    sl2Bound (vF t⁻¹ * vF u₀⁻¹)
      (diag2 t⁻¹ (inv_ne_zero ht) * upperRoot b * (diag2 u₀ hu * wF)) := by
  have he : (diag2 t⁻¹ (inv_ne_zero ht) * upperRoot b * (diag2 u₀ hu * wF)).val =
      !![-(t⁻¹ * b * u₀⁻¹), t⁻¹ * u₀; -(t * u₀⁻¹), 0] := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, diag2_coe', upperRoot_val]
    change !![t⁻¹, 0; 0, (t⁻¹)⁻¹] * !![1, b; 0, 1] *
      (!![u₀, 0; 0, u₀⁻¹] * !![0, 1; -(1 : F)⁻¹, 0]) = _
    simp only [mul_fin_two, inv_one, inv_inv, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
      one_mul, add_zero, zero_add, neg_zero]
  have hpt := (Valuation.pos_iff (vF : Valuation F _)).mpr (inv_ne_zero ht)
  have hpu := (Valuation.pos_iff (vF : Valuation F _)).mpr (inv_ne_zero hu)
  have hti : 1 < vF t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr ht)).mpr hvt
  have hui : 1 < vF u₀⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hu)).mpr hvu
  have hb' : vF t⁻¹ * vF b < vF t⁻¹ := by
    simpa using mul_lt_mul_of_pos_left hb hpt
  unfold sl2Bound
  rw [he]
  simp only [Fin.forall_fin_two]
  change (vF (-(t⁻¹ * b * u₀⁻¹)) < _ ∧ vF (t⁻¹ * u₀) < _) ∧
    (vF (-(t * u₀⁻¹)) < _ ∧ vF (0 : F) < _)
  simp only [Valuation.map_neg, map_mul, map_zero]
  exact ⟨⟨mul_lt_mul_of_pos_right hb' hpu,
      mul_lt_mul_of_pos_left (hvu.trans hui) hpt⟩,
    ⟨mul_lt_mul_of_pos_right (hvt.trans hti) hpu, mul_pos hpt hpu⟩⟩

end RankRemainder

section RankOrbitHeight

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

include hsπ in
private theorem orbit_rank_normalForm_bounded (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (T : G) (hT : π T = diag2 t ht)
    (hval : ∀ y : F, y ≠ 0 → ∃ m : ℤ, vF y = vF t ^ m)
    (L : Finset G)
    (hL : ∀ (a : iwahori F) (j : Fin 2), ∃ k : K, ∃ l ∈ L,
      s a * (weylLift π hZ hπsurj (1 : F)) ^ j.val = k.val * l)
    (g : G) (d : ℕ) (hg : sl2Bound (vF t ^ (-(d : ℤ))) (π g)) :
    ∃ (l : G) (m : ℤ) (z : π.ker), l ∈ L ∧ m.natAbs < d ∧
      orbitCoinvariant s hZ ε K g = (ε z : ℂ) • orbitCoinvariant s hZ ε K (l * T ^ m) := by
  obtain ⟨z, a, b, j, m, he⟩ := lift_rank_decomposition π hZ hπsurj s hsπ t ht T hT hval g
  obtain ⟨k, l, hl, hkl⟩ := hL a j
  have ha : π (s a) = a.val := DFunLike.congr_fun hsπ a
  have hb : π (s b) = b.val := DFunLike.congr_fun hsπ b
  have hw : π (weylLift π hZ hπsurj (1 : F)) = wF := weylLift_map π hZ hπsurj 1 one_ne_zero
  have hz := MonoidHom.mem_ker.mp z.property
  have hπg : π g = a.val * (wF : SL2 F) ^ j.val * diag2 (t ^ m) (zpow_ne_zero m ht) * b.val := by
    rw [he, map_mul, map_mul, map_mul, map_mul, hz, one_mul, ha, map_pow, hw, map_zpow, hT,
      diag2_zpow, hb]
  obtain ⟨h, hi⟩ := sl2Bound_normalForm hπg hg
  refine ⟨l, m, z, hl, zpow_natAbs_lt_of_bound t ht hvt m d h hi, ?_⟩
  rw [he, orbitCoinvariant_mul_split, mul_assoc z.val, hkl, mul_assoc z.val,
    orbitCoinvariant_mul_kernel, mul_assoc k.val, orbitCoinvariant_mul_left]

end RankOrbitHeight

section RankLeadingTarget

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

private theorem reflectedLeading_base (b t : F) (hb : b ≠ 0) (ht : t ≠ 0) :
    antiDiagonal b hb * diag2 t ht * (wF : SL2 F) =
      (diag2 t ht)⁻¹ * diag2 (-b) (neg_ne_zero.mpr hb) := by
  rw [diag2_inv, diag2_mul_eq]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, diag2_coe']
  change !![0, b; -b⁻¹, 0] * !![t, 0; 0, t⁻¹] * !![0, 1; -(1 : F)⁻¹, 0] =
    !![t⁻¹ * -b, 0; 0, (t⁻¹ * -b)⁻¹]
  simp [mul_fin_two, mul_comm, mul_assoc]

include hsπ in
private theorem reflectedLeading_target (q : G) (t b : F) (ht : t ≠ 0)
    (hq : π q = diag2 t ht) (hb : b ≠ 0) (hv : vF b = 1) :
    ∃ z : π.ker, weylLift π hZ hπsurj b * q * weylLift π hZ hπsurj (1 : F) =
      z.val * (q⁻¹ * splitDiagonal s (-b) (neg_ne_zero.mpr hb)
        (by rwa [Valuation.map_neg])) := by
  let w := weylLift π hZ hπsurj (1 : F)
  let d := iDiagonal (-b) (neg_ne_zero.mpr hb) (by rwa [Valuation.map_neg])
  let x := weylLift π hZ hπsurj b * q * w
  let y := q⁻¹ * s d
  have hOd : π (s d) = diag2 (-b) (neg_ne_zero.mpr hb) := DFunLike.congr_fun hsπ d
  have hmap : π x = π y := by
    dsimp only [x, y, w]
    rw [map_mul, map_mul, weylLift_map π hZ hπsurj b hb,
      weylLift_map π hZ hπsurj 1 one_ne_zero, map_mul, map_inv, hq, hOd]
    exact reflectedLeading_base b t hb ht
  refine ⟨⟨x * y⁻¹, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hmap, mul_inv_cancel]
  · change x = (x * y⁻¹) * y
    group

end RankLeadingTarget

section RankAverageStep

open Representation

variable {G B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group B]
variable {Z : Subgroup G} (s : B →* G) (hZ : Z ≤ Subgroup.center G) (ε : Z →* ℂˣ)
variable (K : Subgroup G)

private theorem averagedHecke_quotient_mem_of_leading
    (hs : isSmooth (compactInduction s hZ ε)) [CompactSpace s.range]
    (q a : G) (D : Subgroup B) [Fintype (B ⧸ D)]
    (f : B ⧸ D → B) (hf : ∀ i, QuotientGroup.mk (f i) = i)
    (hD : ∀ b ∈ D, ∃ c : B, s b * q = q * s c)
    (M : Submodule ℂ (Coinvariants ((compactInduction s hZ ε).ρ.comp K.subtype)))
    (hM : coinvariantEnd K (averagedHecke s hZ ε hs q) (orbitCoinvariant s hZ ε K a) ∈ M)
    (v : Coinvariants ((compactInduction s hZ ε).ρ.comp K.subtype)) (c : B ⧸ D → ℂ)
    (hc : ∑ i, c i ≠ 0)
    (hr : ∀ i, orbitCoinvariant s hZ ε K (a * s (f i) * q) - c i • v ∈ M) :
    v ∈ M := by
  classical
  rw [averagedHecke_quotient s hZ ε K hs q a D f hf hD] at hM
  have hcard : ((Fintype.card (B ⧸ D) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum := M.smul_mem (Fintype.card (B ⧸ D) : ℂ) hM
  rw [smul_smul, mul_inv_cancel₀ hcard, one_smul] at hsum
  have hrem := M.sum_mem (t := Finset.univ) (fun i _ => hr i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at hrem
  have hs' := M.sub_mem hsum hrem
  rw [sub_sub_cancel] at hs'
  have h := M.smul_mem (∑ i, c i)⁻¹ hs'
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

end RankAverageStep

section RankReflectStep

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

include hZ hsπ in
private theorem reflected_step_exists (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (T : G) (hT : π T = diag2 t ht) :
    ∃ m : ℕ, 0 < m ∧ vF (t ^ m) ^ 2 ≤ vF (Nat.card π.ker : F) ∧
      ∀ (x : F) (hx : x ≠ 0) (hvx : vF x = 1), Commute (splitDiagonal s x hx hvx) (T ^ m) := by
  let N := Nat.card π.ker
  have hN : 0 < N := Nat.card_pos
  have hvN : vF (N : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hN.ne')
  let γ := Units.mk0 (vF (N : F)) hvN
  obtain ⟨d, hd⟩ := localfield_pow_small t hvt γ
  let m := N * (d + 1)
  have hdm : d ≤ m := calc
    d ≤ d + 1 := Nat.le_succ d
    _ = 1 * (d + 1) := (one_mul _).symm
    _ ≤ N * (d + 1) := Nat.mul_le_mul_right _ hN
  refine ⟨m, Nat.mul_pos hN (Nat.succ_pos d), ?_, ?_⟩
  · have h := hd m hdm 1 (by simp)
    rw [map_pow]
    exact (show (vF t ^ m) ^ 2 < vF (N : F) by simpa only [γ, Units.val_mk0, map_one, mul_one, map_pow] using h).le
  · intro x hx hvx
    dsimp only [m]
    rw [pow_mul]
    exact (diagonalUnit_commute_pow π hZ s hsπ T t ht hT x hx hvx).pow_right (d + 1)

end RankReflectStep

section RankResidue

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem same_reflectedCoset_residue (t : F) (ht : t ≠ 0) (hvt : vF t ≤ 1)
    (x y : F) (hx : vF x ≤ 1) (hy : vF y ≤ 1)
    (he : (QuotientGroup.mk (iUpper x hx) : iwahori F ⧸ iwahoriConjDomain (diag2 t ht * wF)) =
      QuotientGroup.mk (iUpper y hy)) :
    vF (y - x) < 1 := by
  have h := (upperCoset_eq_iff (iwahoriConjDomain (diag2 t ht * wF)) x y hx hy).mp he
  exact ((reflectedDomain_upper t (y - x) ht _).mp h).trans_le (pow_le_one₀ zero_le hvt)

private theorem valuation_sub_lt_one_congr (x y c : F) (h : vF (y - x) < 1) :
    vF (y - c) < 1 ↔ vF (x - c) < 1 := by
  have hadd (p q : F) (hp : vF p < 1) (hq : vF q < 1) : vF (p + q) < 1 :=
    (Valuation.map_add _ _ _).trans_lt (max_lt_iff.mpr ⟨hp, hq⟩)
  constructor
  · intro hc
    rw [show x - c = -(y - x) + (y - c) by ring]
    exact hadd _ _ (by rwa [Valuation.map_neg]) hc
  · intro hc
    rw [show y - c = (y - x) + (x - c) by ring]
    exact hadd _ _ h hc

end RankResidue

section RankSmallResidue

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem rank_val_add_lt {x y : F} (hx : vF x < 1) (hy : vF y < 1) :
    vF (x + y) < 1 :=
  (Valuation.map_add _ _ _).trans_lt (max_lt_iff.mpr ⟨hx, hy⟩)

private theorem rank_val_sub_lt {x y : F} (hx : vF x < 1) (hy : vF y < 1) :
    vF (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact rank_val_add_lt hx (by rwa [Valuation.map_neg])

private theorem rank_val_unit_add {x y : F} (hx : vF x = 1) (hy : vF y < 1) :
    vF (x + y) = 1 := by
  rw [(vF : Valuation F _).map_add_eq_of_lt_left (hy.trans_le hx.ge), hx]

private theorem rank_val_two_le : vF (2 : F) ≤ 1 := by
  simpa only [one_add_one_eq_two] using
    (valuation_add_le_one (F := F) (x := 1) (y := 1) (by simp) (by simp))

private theorem rank_small_residue
    (hSign : ∀ (u₀ : F), vF u₀ = 1 → vF (u₀ - 1) < 1 ∨ vF (u₀ + 1) < 1)
    (x : F) (hx : vF x ≤ 1) :
    vF x < 1 ∨ vF (x - 1) < 1 ∨ vF (x + 1) < 1 :=
  hx.lt_or_eq.elim Or.inl (fun h => Or.inr (hSign x h))

private theorem rank_residue_minus_implies_plus (h2 : vF (2 : F) < 1)
    (x : F) (hx : vF (x + 1) < 1) : vF (x - 1) < 1 := by
  rw [show x - 1 = (x + 1) - 2 by ring]
  exact rank_val_sub_lt hx h2

private theorem rank_residue_sign_disjoint (h2 : vF (2 : F) = 1)
    (x : F) (hx : vF (x - 1) < 1) (hy : vF (x + 1) < 1) : False := by
  have h := rank_val_sub_lt hy hx
  rwa [show x + 1 - (x - 1) = 2 by ring, h2, lt_self_iff_false] at h

variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)

include hsπ in
private theorem upperDefect_principal_of_two (h2 : vF (2 : F) = 1)
    (x : F) (hx : vF x < 1) :
    upperDefect π hZ hπsurj s x hx.le = 1 := by
  have hu := rank_val_unit_add (x := 1) (by simp) hx
  have h₁ : 1 + x ≠ 0 := by intro h; simp [h] at hu
  apply upperDefect_vanish_of_square π hZ hπsurj s hsπ (1+x) x h₁ hu hx.le
  rw [show (1 + x) ^ 2 - 1 = x * (2 + x) by ring, map_mul, rank_val_unit_add h2 hx, mul_one]

include hsπ in
private theorem upperDefect_neg (x : F) (hx : vF x ≤ 1)
    (hneg : vF (-x) ≤ 1) :
    upperDefect π hZ hπsurj s (-x) hneg =
      (upperDefect π hZ hπsurj s x hx)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := upperDefect_add π hZ hπsurj s hsπ (-x) x hneg hx
  simp only [neg_add_cancel] at h
  rw [← h]
  exact upperDefect_zero π hZ hπsurj s _

include hsπ in
private theorem upperDefect_one_ne_of_two (h2 : vF (2 : F) = 1)
    (hd : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1) :
    upperDefect π hZ hπsurj s 1 (by simp) ≠ 1 := by
  intro he
  have hs y hy := unit_sign_of_defect π hZ hπsurj s hsπ hd y
    (by intro h; simp [h] at hy) hy
  obtain ⟨x, hx, hne⟩ := hd
  apply hne
  rcases rank_small_residue hs x hx with h | h | h
  · exact upperDefect_principal_of_two π hZ hπsurj s hsπ h2 x h
  · have h' := upperDefect_add π hZ hπsurj s hsπ (x - 1) 1 h.le (by simp)
    simp only [sub_add_cancel] at h'
    rw [h', upperDefect_principal_of_two π hZ hπsurj s hsπ h2 _ h, he, mul_one]
  · have h' := upperDefect_add π hZ hπsurj s hsπ (x + 1) (-1) h.le (by simp)
    simp only [add_neg_cancel_right] at h'
    rw [h', upperDefect_principal_of_two π hZ hπsurj s hsπ h2 _ h,
      upperDefect_neg π hZ hπsurj s hsπ 1 (by simp) (by simp), he, inv_one, mul_one]

include hsπ in
private theorem upperDefect_one_cube_of_two (h2 : vF (2 : F) = 1)
    (hd : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1) :
    upperDefect π hZ hπsurj s 1 (by simp) ^ 3 = 1 := by
  have h2n : (2 : F) ≠ 0 := two_ne_zero
  have h3 : vF (3 : F) < 1 := by
    rcases unit_sign_of_defect π hZ hπsurj s hsπ hd 2 h2n h2 with h | h
    · have he : (2 : F) - 1 = 1 := by ring
      simp [he] at h
    · rwa [show (2 : F) + 1 = 3 by ring] at h
  have h' := upperDefect_add π hZ hπsurj s hsπ 1 1 (by simp) (by simp)
  have h'' := upperDefect_add π hZ hπsurj s hsπ (1+1) 1 (by simpa only [one_add_one_eq_two] using h2.le) (by simp)
  rw [h'] at h''
  rw [show (3 : F) = (1+1)+1 by ring] at h3
  have he : upperDefect π hZ hπsurj s 1 (by simp) ^ 3 =
      upperDefect π hZ hπsurj s ((1+1)+1) h3.le := by
    simpa [pow_succ] using h''.symm
  exact he.trans (upperDefect_principal_of_two π hZ hπsurj s hsπ h2 _ h3)

end RankSmallResidue

section RankVertex

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private noncomputable def rankVertex (F : Type u) [Field F] [ValuativeRel F] :
    Subgroup (SL2 F) :=
  (⊤ : Subgroup (SL2 𝒪[F])).map (Matrix.SpecialLinearGroup.map (𝒪[F]).subtype)

private theorem rankVertex_mem (a : SL2 F) : a ∈ rankVertex F ↔ ∀ i j, vF (a.val i j) ≤ 1 := by
  constructor
  · rintro ⟨a, -, rfl⟩
    exact fun i j => (a.val i j).property
  · intro h
    let b : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun i j => ⟨a.val i j, h i j⟩
    have hb : b.det = 1 := by
      apply Subtype.val_injective
      change (𝒪[F]).subtype b.det = (𝒪[F]).subtype 1
      rw [RingHom.map_det, map_one]
      exact a.property
    exact ⟨⟨b, hb⟩, Subgroup.mem_top _, Subtype.ext rfl⟩

private theorem iwahori_le_rankVertex : iwahori F ≤ rankVertex F :=
  fun a h => (rankVertex_mem a).mpr ((iwahori_mem_iff a).mp h).1

private theorem rankVertex_upper (x : F) (hx : vF x ≤ 1) : upperRoot x ∈ rankVertex F :=
  iwahori_le_rankVertex (upperRoot_mem x hx)

private theorem rankVertex_lower (x : F) (hx : vF x ≤ 1) : lowerRoot x ∈ rankVertex F := by
  rw [rankVertex_mem, lowerRoot_val]
  simp only [Fin.forall_fin_two]
  exact ⟨⟨by simp, by simp⟩, hx, by simp⟩

private theorem rankVertex_wF : (wF : SL2 F) ∈ rankVertex F := by
  rw [rankVertex_mem]
  change ∀ i j : Fin 2, vF ((!![0, 1; -((1 : F)⁻¹), 0] : Matrix _ _ F) i j) ≤ 1
  simp [Fin.forall_fin_two, Valuation.map_neg]

private theorem rankVertex_coset_entry (r : F) (a : SL2 F) :
    (((upperRoot r * wF)⁻¹ * a : SL2 F).val 1 0) = a.val 0 0 - r * a.val 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, SL2_inv_expl]
  change (!![(upperRoot r * wF : SL2 F).val 1 1, -(upperRoot r * wF : SL2 F).val 0 1;
    -(upperRoot r * wF : SL2 F).val 1 0, (upperRoot r * wF : SL2 F).val 0 0] * a.val) 1 0 = _
  rw [Matrix.SpecialLinearGroup.coe_mul, upperRoot_val]
  change (!![(!![1, r; 0, 1] * !![0, 1; -((1 : F)⁻¹), 0]) 1 1,
             -(!![1, r; 0, 1] * !![0, 1; -((1 : F)⁻¹), 0]) 0 1;
             -(!![1, r; 0, 1] * !![0, 1; -((1 : F)⁻¹), 0]) 1 0,
             (!![1, r; 0, 1] * !![0, 1; -((1 : F)⁻¹), 0]) 0 0] * a.val) 1 0 = _
  simp [mul_fin_two, sub_eq_add_neg, vecMul, dotProduct, Fin.sum_univ_two]

private theorem rankVertex_rep_entry (r : F) :
    ((upperRoot r * wF : SL2 F).val 0 0) = -r ∧
      ((upperRoot r * wF : SL2 F).val 1 0) = -1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, upperRoot_val]
  change (!![1, r; 0, 1] * !![0, 1; -((1 : F)⁻¹), 0]) 0 0 = -r ∧
      (!![1, r; 0, 1] * !![0, 1; -((1 : F)⁻¹), 0]) 1 0 = -1
  simp [mul_fin_two]

end RankVertex

section RankVertexCosets

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G]
variable (π : G →* SL2 F)

private noncomputable abbrev vertexPre := (rankVertex F).comap π
private noncomputable abbrev vertexIwahori := ((iwahori F).comap π).subgroupOf (vertexPre π)

private theorem vertexIwahori_mem (g : vertexPre π) :
    g ∈ vertexIwahori π ↔ vF ((π g.val).val 1 0) < 1 := by
  change π g.val ∈ iwahori F ↔ _
  rw [iwahori_mem_iff]
  exact and_iff_right ((rankVertex_mem _).mp g.property)

private def residueRepresentative (i : Fin 3) : F :=
  if i = 0 then 0 else if i = 1 then 1 else -1

private theorem residueRepresentative_int (i : Fin 3) : vF (residueRepresentative i : F) ≤ 1 := by
  fin_cases i <;> simp [residueRepresentative]

private theorem residueRepresentative_distinct (h2 : vF (2 : F) = 1) (i j : Fin 3)
    (h : vF ((residueRepresentative i : F) - residueRepresentative j) < 1) : i = j := by
  fin_cases i <;> fin_cases j <;>
    simp [residueRepresentative, show (1 : F) - (-1) = 2 by ring,
      show (-1 : F) - 1 = -2 by ring, Valuation.map_neg, h2] at h ⊢

private theorem vertexIwahori_index_four (hπsurj : Function.Surjective π)
    (h2 : vF (2 : F) = 1)
    (hSign : ∀ (u₀ : F), vF u₀ = 1 → vF (u₀ - 1) < 1 ∨ vF (u₀ + 1) < 1) :
    (vertexIwahori π).index = 4 := by
  classical
  let J := vertexIwahori π
  let H := vertexPre π
  have hmem (i : Fin 3) : upperRoot (residueRepresentative (F := F) i) * wF ∈ rankVertex F :=
    (rankVertex F).mul_mem (rankVertex_upper _ (residueRepresentative_int i)) rankVertex_wF
  let rep (i : Fin 3) : H :=
    ⟨Classical.choose (hπsurj (upperRoot (residueRepresentative i) * wF)), by
      change π (Classical.choose (hπsurj (upperRoot (residueRepresentative i) * wF))) ∈ rankVertex F
      have hi := Classical.choose_spec (hπsurj (upperRoot (residueRepresentative (F := F) i) * wF))
      rw [hi]
      exact hmem i⟩
  have hrep (i : Fin 3) : π (rep i).val = upperRoot (residueRepresentative i) * wF :=
    Classical.choose_spec (hπsurj _)
  let f : Option (Fin 3) → H ⧸ J := fun i => QuotientGroup.mk (i.elim 1 rep)
  have hf (i : Fin 3) (a : H) :
      f (some i) = QuotientGroup.mk a ↔
        vF ((π a.val).val 0 0 - residueRepresentative i * (π a.val).val 1 0) < 1 := by
    change QuotientGroup.mk (rep i) = QuotientGroup.mk a ↔ _
    rw [QuotientGroup.eq, vertexIwahori_mem, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
      hrep, rankVertex_coset_entry]
  have hnone (a : H) : f none = QuotientGroup.mk a ↔ vF ((π a.val).val 1 0) < 1 := by
    change QuotientGroup.mk (1 : H) = QuotientGroup.mk a ↔ _
    rw [QuotientGroup.eq, inv_one, one_mul, vertexIwahori_mem]
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    let c := (π a.val).val 1 0
    let b := (π a.val).val 0 0
    have hval := (rankVertex_mem _).mp a.property
    by_cases hc : vF c < 1
    · exact ⟨none, (hnone a).mpr hc⟩
    have hc' : vF c = 1 := (hval 1 0).antisymm (le_of_not_gt hc)
    have hcn : c ≠ 0 := by intro he; simp [he] at hc'
    have hbc : vF (b/c) ≤ 1 := by rw [map_div₀, hc', div_one]; exact hval 0 0
    have ⟨i, hi⟩ : ∃ i : Fin 3, vF (b/c - residueRepresentative i) < 1 := by
      rcases rank_small_residue hSign (b/c) hbc with h | h | h
      · exact ⟨0, by simpa [residueRepresentative] using h⟩
      · exact ⟨1, by simpa [residueRepresentative] using h⟩
      · exact ⟨2, by simpa [residueRepresentative, sub_neg_eq_add] using h⟩
    refine ⟨some i, (hf i a).mpr ?_⟩
    change vF (b - residueRepresentative i * c) < 1
    rw [show b - residueRepresentative i * c = (b/c - residueRepresentative i) * c by field_simp,
      map_mul, hc', mul_one]
    exact hi
  have hns (i : Fin 3) : f none ≠ f (some i) := by
    intro h
    have he := (hnone (rep i)).mp h
    rw [hrep, (rankVertex_rep_entry (residueRepresentative i)).2, Valuation.map_neg, map_one] at he
    exact (lt_irrefl _ he)
  have hi : Function.Injective f := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hns j h).elim
    | some i =>
      cases j with
      | none => exact (hns i h.symm).elim
      | some j =>
        have he := (hf i (rep j)).mp h
        rw [hrep, (rankVertex_rep_entry (residueRepresentative j)).1,
          (rankVertex_rep_entry (residueRepresentative j)).2, mul_neg_one, sub_neg_eq_add,
          ← sub_eq_neg_add] at he
        exact congrArg some (residueRepresentative_distinct h2 i j he)
  rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)]
  simp

end RankVertexCosets


section RankTransfer

open Matrix Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ)

private def vertexIwahori_base : vertexIwahori π →* iwahori F where
  toFun g := ⟨π g.val.val, g.property⟩
  map_one' := Subtype.ext (map_one π)
  map_mul' g h := Subtype.ext (map_mul π _ _)

include hsπ in
private noncomputable def vertexIwahori_character : vertexIwahori π →* ℂˣ := by
  let b := vertexIwahori_base π
  let δ (g : vertexIwahori π) : π.ker := ⟨g.val.val * (s (b g))⁻¹, by
    have he : π (s (b g)) = (b g).val := DFunLike.congr_fun hsπ (b g)
    rw [MonoidHom.mem_ker, map_mul, map_inv, he]
    change π g.val.val * (π g.val.val)⁻¹ = 1
    exact mul_inv_cancel _⟩
  have hδ (g : vertexIwahori π) : (δ g).val * s (b g) = g.val.val := by simp [δ]
  refine ε.comp {toFun := δ, map_one' := ?_, map_mul' := ?_}
  · apply Subtype.ext
    change 1 * (s (b 1))⁻¹ = 1
    rw [map_one, map_one, inv_one, mul_one]
  · intro g h
    apply Subtype.ext
    apply mul_right_cancel (b := s (b (g*h)))
    rw [hδ, map_mul b, map_mul s]
    have he := Subgroup.mem_center_iff.mp (hZ (δ h).property) (s (b g))
    change g.val.val * h.val.val = ((δ g).val * (δ h).val) * (s (b g) * s (b h))
    calc
      _ = ((δ g).val * s (b g)) * ((δ h).val * s (b h)) :=
        congrArg₂ (· * ·) (hδ g).symm (hδ h).symm
      _ = ((δ g).val * (s (b g) * (δ h).val)) * s (b h) := by group
      _ = _ := by rw [he]; group

include hsπ in
private theorem vertexIwahori_character_kernel (z : π.ker)
    (hz : (⟨z.val, show π z.val ∈ rankVertex F by rw [MonoidHom.mem_ker.mp z.property]; exact (rankVertex F).one_mem⟩ : vertexPre π) ∈ vertexIwahori π) :
    vertexIwahori_character π hZ s hsπ ε ⟨_, hz⟩ = ε z := by
  change ε ⟨z.val * (s (vertexIwahori_base π ⟨_, hz⟩))⁻¹, _⟩ = ε z
  congr 1
  apply Subtype.ext
  have he : vertexIwahori_base π ⟨_, hz⟩ = 1 := Subtype.ext (MonoidHom.mem_ker.mp z.property)
  change z.val * (s (vertexIwahori_base π ⟨_, hz⟩))⁻¹ = z.val
  rw [he, map_one, inv_one, mul_one]

include hsπ in
private theorem vertex_transfer_central (z : π.ker) [Subgroup.FiniteIndex (vertexIwahori π)] :
    let g : vertexPre π := ⟨z.val, show π z.val ∈ rankVertex F by rw [MonoidHom.mem_ker.mp z.property]; exact (rankVertex F).one_mem⟩
    MonoidHom.transfer (vertexIwahori_character π hZ s hsπ ε) g =
      ε z ^ (vertexIwahori π).index := by
  dsimp only
  let g : vertexPre π := ⟨z.val, show π z.val ∈ rankVertex F by rw [MonoidHom.mem_ker.mp z.property]; exact (rankVertex F).one_mem⟩
  have hkey (k : ℕ) (g₀ : vertexPre π) (_ : g₀⁻¹ * g ^ k * g₀ ∈ vertexIwahori π) :
      g₀⁻¹ * g ^ k * g₀ = g ^ k := by
    apply Subtype.ext
    change g₀.val⁻¹ * z.val ^ k * g₀.val = z.val ^ k
    have hc := Subgroup.mem_center_iff.mp (hZ (π.ker.pow_mem z.property k)) g₀.val
    rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  change MonoidHom.transfer (vertexIwahori_character π hZ s hsπ ε) g = _
  rw [MonoidHom.transfer_eq_pow _ _ hkey, ← map_pow]
  exact vertexIwahori_character_kernel π hZ s hsπ ε (z ^ (vertexIwahori π).index)
    (MonoidHom.transfer_eq_pow_aux g hkey)

private theorem weylSign_base (F : Type u) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ((antiDiagonal (1 : F) one_ne_zero)⁻¹ * (antiDiagonal (1 : F) one_ne_zero)⁻¹) =
      diag2 (-1 : F) (neg_ne_zero.mpr one_ne_zero) := by
  apply Subtype.ext
  change ((wF : SL2 F)⁻¹ * wF⁻¹).val = _
  simp only [Matrix.SpecialLinearGroup.coe_mul, wF_inv_val, diag2_coe']
  simp [mul_fin_two]

include hsπ in
private theorem weylSign_mem :
    (weylLift π hZ hπsurj (1 : F))⁻¹ * (weylLift π hZ hπsurj (1 : F))⁻¹ *
      (splitDiagonal s (-1) (by simp) (by simp))⁻¹ ∈ π.ker := by
  have he : π (splitDiagonal s (-1) (by simp) (by simp)) =
      diag2 (-1 : F) (by simp) := DFunLike.congr_fun hsπ (iDiagonal (-1) (by simp) (by simp))
  simp only [MonoidHom.mem_ker, map_mul, map_inv,
    weylLift_map π hZ hπsurj 1 one_ne_zero, he, weylSign_base]

  exact mul_inv_cancel _

private noncomputable abbrev weylSign (h : π.comp s = (iwahori F).subtype) : π.ker :=
  ⟨_, weylSign_mem π hZ hπsurj s h⟩

private theorem rank_neg_diagonal_sq :
    (iDiagonal (-1 : F) (by simp) (by simp)) ^ 2 = 1 := by
  apply Subtype.ext
  change (diag2 (-1 : F) (by simp)) ^ 2 = 1
  rw [pow_two, diag2_mul_eq]
  apply Subtype.ext
  rw [diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

set_option maxHeartbeats 650000 in
include hsπ in
private theorem weylSign_phase_order_eight (h2 : vF (2 : F) = 1)
    (hSign : ∀ (u₀ : F), vF u₀ = 1 → vF (u₀ - 1) < 1 ∨ vF (u₀ + 1) < 1) :
    ε (weylSign π hZ hπsurj s hsπ) ^ 8 = 1 := by
  let H := vertexPre π
  let J := vertexIwahori π
  have hJ : J.index = 4 := vertexIwahori_index_four π hπsurj h2 hSign
  letI : J.FiniteIndex := ⟨by simp [hJ]⟩
  let τ : H →* ℂˣ := MonoidHom.transfer (vertexIwahori_character π hZ s hsπ ε)
  let U (x : F) (hx : vF x ≤ 1) : H := ⟨upperLift π hZ hπsurj x, by
    change π (upperLift π hZ hπsurj x) ∈ rankVertex F
    rw [show π (upperLift π hZ hπsurj x) = upperRoot x from
      rootLift_spec π hZ hπsurj upperHom (Multiplicative.ofAdd x)]
    exact rankVertex_upper x hx⟩
  let w : H := ⟨weylLift π hZ hπsurj 1, by
    change π (weylLift π hZ hπsurj (1 : F)) ∈ rankVertex F
    rw [weylLift_map π hZ hπsurj 1 one_ne_zero]
    exact rankVertex_wF⟩
  let d : H := ⟨splitDiagonal s (-1) (by simp) (by simp), by
    change π (s (iDiagonal (-1) (by simp) (by simp))) ∈ rankVertex F
    rw [show π (s (iDiagonal (-1) (by simp) (by simp))) = diag2 (-1 : F) (by simp) from
      DFunLike.congr_fun hsπ (iDiagonal (-1) (by simp) (by simp))]
    exact iwahori_le_rankVertex (iDiagonal (-1) (by simp) (by simp)).property⟩
  let a := U 1 (by simp)
  let b : H := ⟨splitDiagonal s 2 two_ne_zero h2, by
    change π (s (iDiagonal 2 two_ne_zero h2)) ∈ rankVertex F
    rw [show π (s (iDiagonal 2 two_ne_zero h2)) = diag2 (2 : F) two_ne_zero from
      DFunLike.congr_fun hsπ (iDiagonal 2 two_ne_zero h2)]
    exact iwahori_le_rankVertex (iDiagonal 2 two_ne_zero h2).property⟩
  have hc : b * a * b⁻¹ = a ^ 4 := by
    apply Subtype.ext
    change splitDiagonal s 2 two_ne_zero h2 * upperLift π hZ hπsurj 1 *
      (splitDiagonal s 2 two_ne_zero h2)⁻¹ = (upperLift π hZ hπsurj 1) ^ 4
    rw [lift_diagonal_upper π hZ hπsurj _ 2 two_ne_zero
      (DFunLike.congr_fun hsπ (iDiagonal 2 two_ne_zero h2))]
    change upperLift π hZ hπsurj (2 ^ 2 * 1) =
      (rootLift π hZ hπsurj upperHom (Multiplicative.ofAdd (1 : F))) ^ 4
    rw [← map_pow]
    congr 1
    change (2 : F)^2 * 1 = 4 • (1 : F)
    norm_num
  have ha : τ a ^ 3 = 1 := by
    have h' : τ a ^ 4 = τ a := calc
      _ = τ (a ^ 4) := (map_pow τ a 4).symm
      _ = τ (b * a * b⁻¹) := congrArg τ hc.symm
      _ = _ := by rw [map_mul, map_mul, map_inv, mul_comm (τ b) (τ a), mul_assoc, mul_inv_cancel, mul_one]
    rw [pow_succ] at h'
    exact mul_right_cancel (h'.trans (one_mul _).symm)
  have hw : w = a * (w * a * w⁻¹) * a := by
    apply Subtype.ext
    change weylLift π hZ hπsurj 1 = upperLift π hZ hπsurj 1 *
      (weylLift π hZ hπsurj 1 * upperLift π hZ hπsurj 1 * (weylLift π hZ hπsurj 1)⁻¹) *
      upperLift π hZ hπsurj 1
    rw [weylLift_upper_conj π hZ hπsurj 1 one_ne_zero]
    simp [weylLift]
  have hτw : τ w = 1 := by
    have he := congrArg τ hw
    simp only [map_mul, map_inv] at he
    have h' : τ w = τ a ^ 3 := by calc
      τ w = τ a * (τ w * τ a * (τ w)⁻¹) * τ a := he
      _ = τ a ^ 3 := by
        rw [mul_comm (τ w) (τ a), mul_assoc (τ a) (τ w), mul_inv_cancel, mul_one]
        simp [pow_succ]
    exact h'.trans ha
  have hd : d ^ 2 = 1 := by
    apply Subtype.ext
    change (s (iDiagonal (-1) (by simp) (by simp))) ^ 2 = 1
    rw [← map_pow, rank_neg_diagonal_sq, map_one]
  let z := weylSign π hZ hπsurj s hsπ
  let zH : H := w⁻¹ * w⁻¹ * d⁻¹
  have hz : τ zH = ε z ^ 4 := by
    rw [← hJ]
    exact vertex_transfer_central π hZ s hsπ ε z
  have hz' : ε z ^ 4 = (τ d)⁻¹ := by
    rw [← hz]
    simp [zH, hτw]
  rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, hz', inv_pow, ← map_pow, hd, map_one, inv_one]

end RankTransfer

section RankShell

open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem rank_sum_const_ite {Q : Type u} [Fintype Q] (P : Q → Prop) [DecidablePred P]
    (c : ℂ) : (∑ i, if P i then c else 0) = (Fintype.card {i // P i} : ℂ) * c := by
  rw [Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 1200000 in
private theorem rank_shell_sum (t : F) (ht : t ≠ 0) (hvt : vF t ≤ 1)
    (cp cm : ℂ) (h2 : vF (2 : F) = 1 → cp + cm ≠ 0) (hc : cp ≠ 0)
    [Fintype (iwahori F ⧸ iwahoriConjDomain (diag2 t ht * wF))]
    (f : (iwahori F ⧸ iwahoriConjDomain (diag2 t ht * wF)) → {x : F // vF x ≤ 1})
    (hf : ∀ i, QuotientGroup.mk (iUpper (f i).val (f i).property) = i) :
    (∑ i, if vF ((f i).val - 1) < 1 then cp
      else if vF (2 : F) = 1 ∧ vF ((f i).val + 1) < 1 then cm else 0) ≠ 0 := by
  classical
  let Q := iwahori F ⧸ iwahoriConjDomain (diag2 t ht * wF)
  let P (i : Q) : Prop := vF ((f i).val - 1) < 1
  let N (i : Q) : Prop := vF ((f i).val + 1) < 1
  have hP : Nonempty {i : Q // P i} := by
    let x : Q := QuotientGroup.mk (iUpper 1 (by simp))
    refine ⟨⟨x, ?_⟩⟩
    have he : (QuotientGroup.mk (iUpper 1 (by simp)) : Q) =
        QuotientGroup.mk (iUpper (f x).val (f x).property) := (hf x).symm
    exact same_reflectedCoset_residue t ht hvt 1 (f x).val (by simp) (f x).property he
  change (∑ i : Q, if P i then cp else if vF (2 : F) = 1 ∧ N i then cm else 0) ≠ 0
  have hcP : (Fintype.card {i : Q // P i} : ℂ) ≠ 0 := by
    letI := hP
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases he : vF (2 : F) = 1
  · let e : Equiv.Perm Q := MulAction.toPerm (iUpper (- (2 : F))
      (by rw [Valuation.map_neg, he]))
    have heq (i : Q) : P i ↔ N (e i) := by
      let y := -(2 : F) + (f i).val
      have hy : vF y ≤ 1 := valuation_add_le_one (by rw [Valuation.map_neg, he]) (f i).property
      have hmul : (iUpper (-(2 : F)) (by rw [Valuation.map_neg, he])) *
          iUpper (f i).val (f i).property = iUpper y hy := by
        apply Subtype.ext
        exact (map_mul (upperHom (F := F)) (Multiplicative.ofAdd (-2))
          (Multiplicative.ofAdd (f i).val)).symm
      have hq : (QuotientGroup.mk (iUpper y hy) : Q) =
          QuotientGroup.mk (iUpper (f (e i)).val (f (e i)).property) := by
        rw [hf, ← hmul]
        let a : iwahori F := iUpper (-(2 : F)) (by rw [Valuation.map_neg, he])
        change (QuotientGroup.mk (a * iUpper (f i).val (f i).property) : Q) = a • i
        exact (MulAction.Quotient.smul_mk (iwahoriConjDomain (diag2 t ht * wF)) a (iUpper (f i).val (f i).property)).symm.trans (congrArg (a • ·) (hf i))
      have hdiff := same_reflectedCoset_residue t ht hvt y (f (e i)).val hy (f (e i)).property hq
      have hiff := valuation_sub_lt_one_congr y (f (e i)).val (-1) hdiff
      change vF ((f i).val - 1) < 1 ↔ vF ((f (e i)).val + 1) < 1
      rw [sub_neg_eq_add, sub_neg_eq_add, show y + 1 = (f i).val - 1 by dsimp [y]; ring] at hiff
      exact hiff.symm
    have hcard := Fintype.card_congr (Equiv.subtypeEquiv e heq)
    have hdis (i : Q) (hp : P i) : ¬ N i := fun hn =>
      rank_residue_sign_disjoint he (f i).val hp hn
    have hsplit (i : Q) :
        (if P i then cp else if vF (2 : F) = 1 ∧ N i then cm else 0) =
          (if P i then cp else 0) + (if N i then cm else 0) := by
      by_cases hp : P i
      · simp [hp, hdis i hp]
      · simp [hp, he]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, rank_sum_const_ite P, rank_sum_const_ite N, ← hcard, ← mul_add]
    exact mul_ne_zero hcP (h2 he)
  · have hsplit (i : Q) :
        (if P i then cp else if vF (2 : F) = 1 ∧ N i then cm else 0) =
          (if P i then cp else 0) := by simp [he]
    simp_rw [hsplit]
    rw [rank_sum_const_ite P]
    exact mul_ne_zero hcP hc

end RankShell

section RankPhaseSum

open Matrix.SpecialLinearGroup
open scoped ValuativeRel Classical

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

include hsπ in
private theorem rank_weyl_inverts
    (hd : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1)
    (hL : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (x : F) (hx : x ≠ 0) (hv : vF x = 1)
    (b : F) (hb : b ≠ 0) (hvb : vF b = 1) :
    splitDiagonal s x hx hv * weylLift π hZ hπsurj b =
      weylLift π hZ hπsurj b * (splitDiagonal s x hx hv)⁻¹ := by
  let X := splitDiagonal s x hx hv
  let B := splitDiagonal s b hb hvb
  let w := weylLift π hZ hπsurj (1 : F)
  let w' := weylLift π hZ hπsurj b
  have hx' := unit_sq_principal_of_defect π hZ hπsurj s hsπ hd x hx hv
  have hw := splitTorus_weylLift_inv π hZ hπsurj s hsπ x hx hv
    (unit_inv_sub_one_small (x ^ 2) (by simp [hv]) hx') hx' hL
  change w * X * w⁻¹ = X⁻¹ at hw
  have hw' : X * w = w * X⁻¹ := by
    have h := congrArg Inv.inv hw
    rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv] at h
    calc
      X * w = (w * (X⁻¹ * w⁻¹)) * w := by rw [h]
      _ = _ := by group
  have hmap : π (w' * w⁻¹) = π B := by
    change π (weylLift π hZ hπsurj b * (weylLift π hZ hπsurj 1)⁻¹) = _
    rw [map_mul, map_inv, weylLift_map π hZ hπsurj b hb, weylLift_map π hZ hπsurj 1 one_ne_zero]
    exact (by simpa only [mul_one] using antiDiagonal_ratio 1 b one_ne_zero hb :
      _ = diag2 b hb).trans (DFunLike.congr_fun hsπ (iDiagonal b hb hvb)).symm
  have hB : Commute X B := by
    change Commute (s (iDiagonal x hx hv)) (s (iDiagonal b hb hvb))
    apply Commute.map _ s
    apply Subtype.ext
    change diag2 x hx * diag2 b hb = diag2 b hb * diag2 x hx
    rw [diag2_mul_eq, diag2_mul_eq]
    congr 1
    exact mul_comm _ _
  let z := w' * w⁻¹ * B⁻¹
  have hz := Subgroup.mem_center_iff.mp (central_difference π hZ hmap) X
  have hzB : w' = z * B * w := by dsimp [z]; group
  change X * w' = w' * X⁻¹
  rw [hzB]
  calc
    X * (z * B * w) = z * ((X * B) * w) := by
      change X * z = z * X at hz
      simp only [← mul_assoc, hz]
    _ = _ := by rw [hB.eq, mul_assoc B, hw']; group

private theorem rank_phase_add_ne (α ζ : ℂˣ) (ha : α ^ 3 = 1) (hn : α ≠ 1)
    (hz : ζ ^ 8 = 1) : (α : ℂ) + (↑α⁻¹ : ℂ) * (ζ : ℂ) ≠ 0 := by
  intro h
  have he := congrArg ((α : ℂ) * ·) h
  have hα : (α : ℂ) * (↑α⁻¹ : ℂ) = 1 := Units.mul_inv _
  rw [mul_add, ← mul_assoc, hα, one_mul, mul_zero, ← pow_two] at he
  have he' : (α : ℂ)^2 = -(ζ : ℂ) := eq_neg_of_add_eq_zero_left he
  have ha' : (α : ℂ) ^ 3 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun z : ℂˣ => (z : ℂ)) ha
  have hz' : (ζ : ℂ) ^ 8 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun z : ℂˣ => (z : ℂ)) hz
  have h16 : (α : ℂ) ^ 16 = 1 := by
    rw [show (16 : ℕ) = 2*8 by decide, pow_mul, he', neg_pow, hz']
    norm_num
  rw [show (16 : ℕ) = 3 * 5 + 1 by decide, pow_succ, pow_mul, ha', one_pow, one_mul] at h16
  exact hn (Units.ext h16)

include hsπ in
private theorem rank_phase_coefficients (hε : Function.Injective ε)
    (hd : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1)
    (a q : G) (t : F) (ht : t ≠ 0) (hq : π q = diag2 t ht)
    (hT : ∀ (x : F) (hx : x ≠ 0) (hv : vF x = 1), Commute (splitDiagonal s x hx hv) q) :
    ∃ cp cm : ℂ, cp ≠ 0 ∧ (vF (2 : F) = 1 → cp + cm ≠ 0) ∧
      (∀ (b : F) (hv : vF b = 1),
        (b = 1 ∨ b = -1) →
        (ε ⟨_, upperDefect_mem_ker π hZ hπsurj s hsπ b hv.le⟩ : ℂ) •
          orbitCoinvariant s hZ ε K
            (a * weylLift π hZ hπsurj b * q * weylLift π hZ hπsurj 1) =
        (if b = 1 then cp else cm) • orbitCoinvariant s hZ ε K (a * q⁻¹)) := by
  classical
  let w := weylLift π hZ hπsurj (1 : F)
  let d := iDiagonal (-1 : F) (by simp) (by simp)
  let z := weylSign π hZ hπsurj s hsπ
  let δ : π.ker := ⟨_, upperDefect_mem_ker π hZ hπsurj s hsπ 1 (by simp)⟩
  obtain ⟨z₀, hz₀⟩ := reflectedLeading_target π hZ hπsurj s hsπ q t 1 ht hq one_ne_zero (by simp)
  let cp := (ε δ : ℂ) * (ε z₀ : ℂ)
  let cm := (↑(ε δ)⁻¹ : ℂ) * (ε z : ℂ) * (ε z₀ : ℂ)
  have hcp : cp ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hsign x hx := unit_sign_of_defect π hZ hπsurj s hsπ hd x
    (by intro h; simp [h] at hx) hx
  refine ⟨cp, cm, hcp, ?_, ?_⟩
  · intro h2
    have ha : (ε δ) ^ 3 = 1 := by
      rw [← map_pow, ← map_one ε]
      apply congrArg ε
      apply Subtype.ext
      change upperDefect π hZ hπsurj s 1 (by simp) ^ 3 = 1
      exact upperDefect_one_cube_of_two π hZ hπsurj s hsπ h2 hd
    have hn : ε δ ≠ 1 := by
      intro he
      have hδ : δ = 1 := hε (he.trans (map_one ε).symm)
      exact upperDefect_one_ne_of_two π hZ hπsurj s hsπ h2 hd (congrArg Subtype.val hδ)
    have hz := weylSign_phase_order_eight π hZ hπsurj s hsπ ε h2 hsign
    change (ε δ : ℂ) * (ε z₀ : ℂ) + (↑(ε δ)⁻¹ : ℂ) * (ε z : ℂ) * (ε z₀ : ℂ) ≠ 0
    rw [← add_mul]
    exact mul_ne_zero (rank_phase_add_ne (ε δ) (ε z) ha hn hz) (Units.ne_zero _)
  · intro b hv hb
    rcases hb with rfl | rfl
    · rw [if_pos rfl]
      change (ε δ : ℂ) • orbitCoinvariant s hZ ε K (a * w * q * w) = _
      rw [show a * w * q * w = a * (w * q * w) by group, hz₀]
      have hz₀c := Subgroup.mem_center_iff.mp (hZ z₀.property) a
      rw [← mul_assoc a, hz₀c, mul_assoc z₀.val, ← mul_assoc a,
        orbitCoinvariant_mul_kernel, orbitCoinvariant_mul_split, smul_smul]
    · rw [if_neg (show (-1 : F) ≠ 1 by norm_num)]
      have hδ : (⟨_, upperDefect_mem_ker π hZ hπsurj s hsπ (-1) hv.le⟩ : π.ker) = δ⁻¹ :=
        Subtype.ext (upperDefect_neg π hZ hπsurj s hsπ 1 (by simp) hv.le)
      rw [hδ, map_inv, weylLift_neg]
      have hdq := (hT (-1) (by simp) (by simp)).inv_right.eq
      have hz' : w⁻¹ * w⁻¹ = z.val * s d := by
        change _ = (w⁻¹ * w⁻¹ * (s d)⁻¹) * s d
        group
      have hz₀d := Subgroup.mem_center_iff.mp (hZ z₀.property) (s d)
      have hzc := Subgroup.mem_center_iff.mp (hZ z.property) a
      have hz₀c := Subgroup.mem_center_iff.mp (hZ z₀.property) a
      have hprod : a * w⁻¹ * q * w = z.val * (z₀.val * (a * q⁻¹ * (s d * s d))) := by
        calc
          _ = a * ((w⁻¹ * w⁻¹) * (w * q * w)) := by group
          _ = a * ((z.val * s d) * (z₀.val * (q⁻¹ * s d))) := by rw [hz', hz₀]
          _ = a * (z.val * (z₀.val * ((s d * q⁻¹) * s d))) := by
            simp only [mul_assoc]
            have h : s d * (z₀.val * (q⁻¹ * s d)) = z₀.val * (s d * (q⁻¹ * s d)) := by
              rw [← mul_assoc, hz₀d, mul_assoc]
            rw [h]
          _ = _ := by
            change s d * q⁻¹ = q⁻¹ * s d at hdq
            rw [hdq, ← mul_assoc a, hzc]
            simp only [mul_assoc]
            rw [← mul_assoc a, hz₀c]
            simp only [mul_assoc]
      rw [hprod, orbitCoinvariant_mul_kernel, orbitCoinvariant_mul_kernel,
        ← map_mul s, orbitCoinvariant_mul_split, smul_smul, smul_smul]

end RankPhaseSum

section RankSwap

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix ValuativeRel

variable {F : Type u} [Field F]

private def rankSwapFun (t : F) (ht : t ≠ 0) (g : SL2 F) : SL2 F :=
  ⟨!![g.val 1 1, g.val 1 0 / t; t * g.val 0 1, g.val 0 0], by
    have hg := g.property
    rw [Matrix.det_fin_two] at hg ⊢
    change g.val 1 1 * g.val 0 0 - (g.val 1 0 / t) * (t * g.val 0 1) = 1
    rw [← mul_assoc, div_mul_cancel₀ _ ht]
    simpa only [mul_comm] using hg⟩

private theorem rankSwapFun_involutive (t : F) (ht : t ≠ 0) :
    Function.Involutive (rankSwapFun t ht) := by
  intro g
  apply Subtype.ext
  change !![g.val 0 0, (t * g.val 0 1) / t; t * (g.val 1 0 / t), g.val 1 1] = g.val
  rw [mul_comm t (g.val 0 1), mul_div_cancel_right₀ _ ht, mul_div_cancel₀ _ ht]
  exact (Matrix.eta_fin_two _).symm

private def rankSwap (t : F) (ht : t ≠ 0) : SL2 F ≃* SL2 F where
  toFun := rankSwapFun t ht
  invFun := rankSwapFun t ht
  left_inv := rankSwapFun_involutive t ht
  right_inv := rankSwapFun_involutive t ht
  map_mul' g h := by
    apply Subtype.ext
    change !![(g.val * h.val) 1 1, (g.val * h.val) 1 0 / t;
       t * (g.val * h.val) 0 1, (g.val * h.val) 0 0] =
      !![g.val 1 1, g.val 1 0 / t; t * g.val 0 1, g.val 0 0] *
        !![h.val 1 1, h.val 1 0 / t; t * h.val 0 1, h.val 0 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring

variable [TopologicalSpace F] [IsTopologicalRing F]

private theorem rankSwap_continuous (t : F) (ht : t ≠ 0) : Continuous (rankSwap t ht) := by
  have he (i j : Fin 2) : Continuous (fun g : SL2 F => g.val i j) :=
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp continuous_subtype_val)
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun g : SL2 F => !![g.val 1 1, g.val 1 0 / t; t * g.val 0 1, g.val 0 0])
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact he 1 1
  · exact (he 1 0).div_const t
  · exact continuous_const.mul (he 0 1)
  · exact he 0 0

private def rankSwapHomeomorph (t : F) (ht : t ≠ 0) : SL2 F ≃ₜ SL2 F where
  toEquiv := (rankSwap t ht).toEquiv
  continuous_toFun := rankSwap_continuous t ht
  continuous_invFun := rankSwap_continuous t ht

variable [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

private theorem rank_uniformizer_bound (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (hgen : ∀ y : F, y ≠ 0 → ∃ m : ℤ, vF y = vF t ^ m) (x : F) (hx : vF x < 1) :
    vF x ≤ vF t := by
  by_cases h : x = 0
  · simp [h]
  obtain ⟨n, hn⟩ := hgen x h
  have hpos := (Valuation.pos_iff (vF : Valuation F _)).mpr ht
  have hx' : vF t ^ n < vF t ^ (0 : ℤ) := by simpa only [zpow_zero, ← hn] using hx
  have hn' := (zpow_lt_zpow_iff_right_of_lt_one₀ hpos hvt).mp hx'
  calc
    vF x = vF t ^ n := hn
    _ ≤ vF t ^ (1 : ℤ) := (zpow_le_zpow_iff_right_of_lt_one₀ hpos hvt).mpr (by omega)
    _ = vF t := zpow_one _

private theorem rankSwap_iwahori (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (hgen : ∀ y : F, y ≠ 0 → ∃ m : ℤ, vF y = vF t ^ m)
    (g : SL2 F) (hg : g ∈ iwahori F) : rankSwap t ht g ∈ iwahori F := by
  obtain ⟨ha, hc⟩ := (iwahori_mem_iff g).mp hg
  apply (iwahori_mem_iff _).mpr
  have hdiv : vF (g.val 1 0 / t) ≤ 1 :=
    valuation_div_le ht (rank_uniformizer_bound t ht hvt hgen _ hc)
  have hmul : vF (t * g.val 0 1) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (ha 0 1) zero_le).trans_lt (by simpa using hvt)
  change (∀ i j, vF ((!![g.val 1 1, g.val 1 0 / t; t * g.val 0 1, g.val 0 0] :
    Matrix (Fin 2) (Fin 2) F) i j) ≤ 1) ∧ vF (t * g.val 0 1) < 1
  exact ⟨by simp only [Fin.forall_fin_two]; exact ⟨⟨ha 1 1, hdiv⟩, hmul.le, ha 0 0⟩, hmul⟩

private noncomputable def rankSwapSplit (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (hgen : ∀ y : F, y ≠ 0 → ∃ m : ℤ, vF y = vF t ^ m) : iwahori F ≃* iwahori F where
  toFun g := ⟨rankSwap t ht g.val, rankSwap_iwahori t ht hvt hgen _ g.property⟩
  invFun g := ⟨rankSwap t ht g.val, rankSwap_iwahori t ht hvt hgen _ g.property⟩
  left_inv g := Subtype.ext (rankSwapFun_involutive t ht g.val)
  right_inv g := Subtype.ext (rankSwapFun_involutive t ht g.val)
  map_mul' g h := Subtype.ext (map_mul (rankSwap t ht) g.val h.val)

private theorem rankSwap_upper (t : F) (ht : t ≠ 0) (x : F) :
    rankSwap t ht (upperRoot x) = lowerRoot (t * x) := by
  apply Subtype.ext
  change !![(↑(upperRoot x) : Matrix (Fin 2) (Fin 2) F) 1 1,
    (↑(upperRoot x) : Matrix (Fin 2) (Fin 2) F) 1 0 / t;
    t * (↑(upperRoot x) : Matrix (Fin 2) (Fin 2) F) 0 1,
    (↑(upperRoot x) : Matrix (Fin 2) (Fin 2) F) 0 0] = (lowerRoot (t * x)).val
  rw [upperRoot_val, lowerRoot_val]
  simp

private theorem rankSwap_lower (t : F) (ht : t ≠ 0) (x : F) :
    rankSwap t ht (lowerRoot x) = upperRoot (x / t) := by
  apply Subtype.ext
  change !![(↑(lowerRoot x) : Matrix (Fin 2) (Fin 2) F) 1 1,
    (↑(lowerRoot x) : Matrix (Fin 2) (Fin 2) F) 1 0 / t;
    t * (↑(lowerRoot x) : Matrix (Fin 2) (Fin 2) F) 0 1,
    (↑(lowerRoot x) : Matrix (Fin 2) (Fin 2) F) 0 0] = (upperRoot (x / t)).val
  rw [lowerRoot_val, upperRoot_val]
  simp

end RankSwap


section RankReflected

open Representation Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker] (hZ : π.ker ≤ Subgroup.center G)
  (hπsurj : Function.Surjective π)
variable (s : iwahori F →* G) (hsπ : π.comp s = (iwahori F).subtype)
variable (ε : π.ker →* ℂˣ) (K : Subgroup G)

set_option maxHeartbeats 650000 in
include hsπ in
private theorem rank_reflected_mem (hs : isSmooth (compactInduction s hZ ε))
    [CompactSpace s.range] (hε : Function.Injective ε)
    (hd : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1)
    (hL : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)
    (a q : G) (t : F) (ht : t ≠ 0) (hvt : vF t ≤ 1) (hq : π q = diag2 t ht)
    (hdeep : vF t ^ 2 ≤ vF (Nat.card π.ker : F))
    (hT : ∀ (x : F) (hx : x ≠ 0) (hv : vF x = 1), Commute (splitDiagonal s x hx hv) q)
    (hK : ∀ (x : F), vF x ≤ 1 → a * lowerLift π hZ hπsurj x * a⁻¹ ∈ K)
    (M : Submodule ℂ (Coinvariants ((compactInduction s hZ ε).ρ.comp K.subtype)))
    (hM : coinvariantEnd K (averagedHecke s hZ ε hs (q * weylLift π hZ hπsurj 1))
      (orbitCoinvariant s hZ ε K a) ∈ M)
    (hr : ∀ (x : F) (hx : vF x < 1),
      orbitCoinvariant s hZ ε K
        (a * splitUpper s x hx.le * (q * weylLift π hZ hπsurj 1)) ∈ M) :
    orbitCoinvariant s hZ ε K (a * q⁻¹) ∈ M := by
  classical
  let w := weylLift π hZ hπsurj (1 : F)
  let D := iwahoriConjDomain (diag2 t ht * wF)
  letI : Finite (iwahori F ⧸ D) := iwahoriConjDomain_finite _
  letI : Fintype (iwahori F ⧸ D) := Fintype.ofFinite _
  let hrep := iwahori_upperCoset D (fun x hx hv => reflectedDomain_diagonal t x ht hx hv)
    (fun y hy => reflectedDomain_lower t y ht hvt hy)
  let f (i : iwahori F ⧸ D) := Classical.choose (hrep i)
  have hf (i : iwahori F ⧸ D) :
      QuotientGroup.mk (iUpper (f i).val (f i).property) = i := Classical.choose_spec (hrep i)
  have hW x hx hv b hb hvb := rank_weyl_inverts π hZ hπsurj s hsπ hd hL x hx hv b hb hvb
  have hWi (x : F) (hx : x ≠ 0) (hv : vF x = 1) :
      w⁻¹ * splitDiagonal s x hx hv * w = (splitDiagonal s x hx hv)⁻¹ := by
    have he := hW x hx hv 1 one_ne_zero (by simp)
    change splitDiagonal s x hx hv * w = w * (splitDiagonal s x hx hv)⁻¹ at he
    rw [mul_assoc, he, ← mul_assoc, inv_mul_cancel, one_mul]
  have hU (x : F) (hx : vF x ≤ 1) (hx' : vF x ≤ vF (Nat.card π.ker : F)) :=
    upperSplit_deep π hZ hπsurj s hsπ x hx hx'
  obtain ⟨cp, cm, hcp, hsum, hphase⟩ := rank_phase_coefficients π hZ hπsurj s hsπ ε K hε hd a q t ht hq hT
  let c (i : iwahori F ⧸ D) : ℂ := if vF ((f i).val - 1) < 1 then cp
    else if vF (2 : F) = 1 ∧ vF ((f i).val + 1) < 1 then cm else 0
  refine averagedHecke_quotient_mem_of_leading s hZ ε K hs (q*w) a D
    (fun i => iUpper (f i).val (f i).property) hf
    (reflectedHecke_intertwines π hZ hπsurj s q t ht hq hvt _ hdeep hT hWi hU hL)
    M hM _ c (rank_shell_sum t ht hvt cp cm hsum hcp f hf) ?_
  intro i
  let x := (f i).val
  have hx : vF x ≤ 1 := (f i).property
  have hres (b : F) (hb : b = 1 ∨ b = -1) (hb' : vF (x - b) < 1) (hxu : vF x = 1) :
      orbitCoinvariant s hZ ε K (a * splitUpper s x hx * (q*w)) =
        (if b = 1 then cp else cm) • orbitCoinvariant s hZ ε K (a * q⁻¹) := by
    have hvb : vF b = 1 := by rcases hb with rfl | rfl <;> simp
    have hbn : b ≠ 0 := by intro he; simp [he] at hvb
    have hxn : x ≠ 0 := by intro he; simp [he] at hxu
    have huv : vF (x/b) = 1 := by rw [map_div₀, hxu, hvb, div_one]
    have hu : x/b ≠ 0 := div_ne_zero hxn hbn
    have hp : vF (x/b - 1) < 1 := by
      rw [show x/b - 1 = (x-b)/b by field_simp, map_div₀, hvb, div_one]
      exact hb'
    have he : x/b*b = x := div_mul_cancel₀ x hbn
    have hφ := reflectedUnit_phase π hZ hπsurj s hsπ ε K a q b (x/b) hbn hu hvb huv hp hL
      (hT _ hu huv) (hW _ hu huv b hbn hvb) (hW _ hu huv 1 one_ne_zero (by simp)) (he.symm ▸ hx)
    have hk : a * lowerLift π hZ hπsurj x⁻¹ * a⁻¹ ∈ K :=
      hK _ (by rw [map_inv₀, hxu, inv_one])
    rw [reflectedOrbit_unit π hZ hπsurj s hsπ ε K a q t ht hvt hq
      (fun y hy h => hU y hy (h.trans hdeep)) x hxn hxu hk]
    exact (by simpa only [he] using hφ : _ = _).trans (hphase b hvb hb)
  change orbitCoinvariant s hZ ε K (a * splitUpper s x hx * (q*w)) -
    c i • orbitCoinvariant s hZ ε K (a * q⁻¹) ∈ M
  rcases hx.lt_or_eq with hx' | hx'
  · have h₁ : ¬vF (x-1) < 1 := by
      rw [show x-1 = -1+x by ring, rank_val_unit_add (by simp) hx']
      exact lt_irrefl _
    have h₂ : ¬vF (x+1) < 1 := by
      rw [add_comm, rank_val_unit_add (by simp) hx']
      exact lt_irrefl _
    simpa [c, x, h₁, h₂] using hr x hx'
  · have hxn : x ≠ 0 := by intro he; simp [he] at hx'
    rcases unit_sign_of_defect π hZ hπsurj s hsπ hd x hxn hx' with h₁ | h₂
    · have he := hres 1 (Or.inl rfl) h₁ hx'
      rw [he]
      simp [c, x, h₁]
    · by_cases htwo : vF (2 : F) = 1
      · have h₁ : ¬ vF ((f i).val - 1) < 1 := fun h => rank_residue_sign_disjoint htwo x h h₂
        have he := hres (-1) (Or.inr rfl) (by simpa only [sub_neg_eq_add] using h₂) hx'
        rw [he]
        simp [c, x, h₁, h₂, htwo, (show (-1 : F) ≠ 1 by norm_num)]
      · have h₁ := rank_residue_minus_implies_plus ((rank_val_two_le (F := F)).lt_of_ne htwo) x h₂
        have he := hres 1 (Or.inl rfl) h₁ hx'
        rw [he]
        simp [c, x, h₁]

end RankReflected

section RankUpper

open Set
open Matrix.SpecialLinearGroup
open scoped ValuativeRel

variable (F : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
variable (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker]
variable (hπ : IsCoveringMap π) (hπsurj : Function.Surjective π)
variable (hZ : π.ker ≤ Subgroup.center G)
variable (ε : π.ker →* ℂˣ) (hε : Function.Injective ε)
variable (s : iwahori F →* G) (hs : Continuous s) (hsπ : π.comp s = (iwahori F).subtype)

private theorem finite_iwahori_integral_leftReps (K : Subgroup G) (hs : Continuous s) (hK : IsOpen (K : Set G)) :
    ∃ L : Finset G, (∀ (a : iwahori F) (j : Fin 2), ∃ k : K, ∃ l ∈ L,
      s a * (weylLift π hZ hπsurj (1 : F)) ^ j.val = k.val * l) ∧
      (∀ l ∈ L, ∃ (a : iwahori F) (j : Fin 2),
        l = s a * (weylLift π hZ hπsurj (1 : F)) ^ j.val) := by
  classical
  let D := K.comap s
  letI : CompactSpace (iwahori F) := isCompact_iff_compactSpace.mp iwahori_isCompact
  have hD : IsOpen (D : Set (iwahori F)) := hK.preimage hs
  letI := QuotientGroup.discreteTopology hD
  letI : Finite (iwahori F ⧸ D) := finite_of_compact_of_discrete
  letI := Fintype.ofFinite (iwahori F ⧸ D)
  let w := weylLift π hZ hπsurj (1 : F)
  let f : (iwahori F ⧸ D) × Fin 2 → G := fun x => s x.1.out⁻¹ * w ^ x.2.val
  refine ⟨Finset.univ.image f, fun a j => ?_, fun l hl => ?_⟩
  swap
  · obtain ⟨⟨a,j⟩, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨a.out⁻¹, j, rfl⟩
  let q : iwahori F ⧸ D := QuotientGroup.mk a⁻¹
  have he : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
  have hd : q.out⁻¹ * a⁻¹ ∈ D := QuotientGroup.eq.mp he
  let k : K := ⟨(s (q.out⁻¹ * a⁻¹))⁻¹, K.inv_mem hd⟩
  refine ⟨k, f (q, j), Finset.mem_image.mpr ⟨(q,j), Finset.mem_univ _, rfl⟩, ?_⟩
  change s a * w ^ j.val = (s (q.out⁻¹ * a⁻¹))⁻¹ * (s q.out⁻¹ * w ^ j.val)
  rw [map_mul, map_inv, map_inv]
  group

set_option maxHeartbeats 850000 in
include hπ hπsurj hε hs hsπ in
private theorem sl2_coinvariantSpanning_upperOrMatched (K : Subgroup G)
    (hKopen : IsOpen (K : Set G))
    (hroot : (∀ (x : F) (hx : vF x ≤ 1), splitUpper s x hx = upperLift π hZ hπsurj x) →
      (∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x)) :
    coinvariantSpanning (compactInduction s hZ ε) K := by
  letI : CompactSpace s.range := isCompact_iff_compactSpace.mp
    (splitting_range_isCompact (iwahori F) s hs iwahori_isCompact)
  have hsopen := splitting_range_isOpen π (iwahori F) s hs hsπ hπ iwahori_isOpen
  have hsm := compactInduction_smooth s hZ ε hsopen
  obtain ⟨t, ht, hvt, hvgen⟩ := localfield_uniformizer (F := F)
  obtain ⟨T, hT⟩ := hπsurj (Matrix.SpecialLinearGroup.diag2 t ht)
  obtain ⟨L, hLrep, hLint⟩ := finite_iwahori_integral_leftReps F G π hπsurj hZ s K hs hKopen
  obtain ⟨γ, hγ⟩ := localfield_deep_roots π hZ hπsurj K hπ hKopen L
  obtain ⟨d, hd⟩ := localfield_pow_small t hvt γ
  have hupper (l : G) (hl : l ∈ L) (a : ℕ) (ha : d ≤ a) (x : F) (hx : vF x ≤ 1) :
      (l * T ^ (a : ℤ)) * upperLift π hZ hπsurj x * (l * T ^ (a : ℤ))⁻¹ ∈ K :=
    diagonal_conjUpper_small π hZ hπsurj K T l t ht hT a x ((hγ l hl _ (hd a ha x hx)).1)
  have hlower (l : G) (hl : l ∈ L) (a : ℕ) (ha : d ≤ a) (x : F) (hx : vF x ≤ 1) :
      (l * T ^ (-(a : ℤ))) * lowerLift π hZ hπsurj x * (l * T ^ (-(a : ℤ)))⁻¹ ∈ K :=
    diagonal_conjLower_small π hZ hπsurj K T l t ht hT a x ((hγ l hl _ (hd a ha x hx)).2)
  let N := Nat.card π.ker
  have hN : 0 < N := Nat.card_pos
  let U := ∀ (x : F) (hx : vF x ≤ 1), splitUpper s x hx = upperLift π hZ hπsurj x
  let D := ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x
  by_cases hmatch : U ↔ D
  · apply coinvariantSpanning_of_rank_recurrence (π := π) (hZ := hZ) (s := s)
      (ε := ε) (K := K) (T := T) (L := L) (d := d + N)
      (hcover := orbit_rank_normalForm π hZ hπsurj s hsπ ε K t ht T hT hvgen L hLrep)
    intro M hM m hm ih l hl
    by_cases hU : U
    · let a := m.natAbs - N
      have ha : d ≤ a := by dsimp [a]; omega
      have ham : a < m.natAbs := by dsimp [a]; omega
      obtain ⟨hpos, hneg⟩ := rank_both_agree_step π hZ hπsurj s hsπ ε K hsm
        t ht hvt T l hT a hU (hmatch.mp hU) (hupper l hl a ha)
        (fun x hx => hlower l hl a ha x hx.le)
      by_cases hsign : 0 ≤ m
      · have he : m = (a : ℤ) + N := by dsimp [a]; omega
        rw [he, ← hpos]
        exact hM _ _ (ih (a : ℤ) (by simpa using ham) l hl)
      · have he : m = -(a : ℤ) - N := by dsimp [a]; omega
        rw [he, ← hneg]
        exact hM _ _ (ih (-(a : ℤ)) (by simpa using ham) l hl)
    · have ha : d ≤ m.natAbs := by omega
      obtain ⟨hpos, hneg⟩ := rank_both_disagree_step π hZ hπsurj s hsπ ε K hε T l m.natAbs
        hU (fun hD => hU (hmatch.mpr hD)) (hupper l hl _ ha)
        (fun x hx => hlower l hl _ ha x hx.le)
      by_cases hsign : 0 ≤ m
      · have he : m = (m.natAbs : ℤ) := by omega
        nth_rw 1 [he]
        rw [hpos]
        exact M.zero_mem
      · have he : m = -(m.natAbs : ℤ) := by omega
        nth_rw 1 [he]
        rw [hneg]
        exact M.zero_mem
  · have hU : ¬ U := fun h => hmatch ⟨hroot, fun _ => h⟩
    have hD : D := by
      by_contra hn
      exact hmatch ⟨fun h => (hU h).elim, fun h => (hn h).elim⟩
    have hdef : ∃ (x : F) (hx : vF x ≤ 1), upperDefect π hZ hπsurj s x hx ≠ 1 := by
      dsimp only [U] at hU
      push Not at hU
      obtain ⟨x, hx, hne⟩ := hU
      exact ⟨x, hx, fun he => hne (mul_inv_eq_one.mp he)⟩
    obtain ⟨k, hk, hdeep, hcomm⟩ := reflected_step_exists π hZ s hsπ t ht hvt T hT
    let q := T ^ k
    let w := weylLift π hZ hπsurj (1 : F)
    have hq : π q = Matrix.SpecialLinearGroup.diag2 (t ^ k) (pow_ne_zero k ht) := by
      dsimp only [q]
      rw [map_pow, hT]
      simpa only [zpow_natCast] using diag2_zpow t ht (k : ℤ)
    have hvq : vF (t ^ k) < 1 := by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hvt (by omega)
    apply coinvariantSpanning_of_rank_recurrence (π := π) (hZ := hZ) (s := s)
      (ε := ε) (K := K) (T := T) (L := L) (d := d + k + 1)
      (hcover := orbit_rank_normalForm π hZ hπsurj s hsπ ε K t ht T hT hvgen L hLrep)
    intro M hM m hm ih l hl
    by_cases hsign : 0 ≤ m
    · obtain ⟨x, hx, hne⟩ := hdef
      have hne' : upperLift π hZ hπsurj x ≠ splitUpper s x hx := by
        intro he
        apply hne
        unfold upperDefect
        rw [he, mul_inv_cancel]
      have he : m = (m.natAbs : ℤ) := by omega
      nth_rw 1 [he]
      rw [orbitCoinvariant_eq_zero_of_split_disagree π hZ s ε K hε hsπ _
        (upperLift π hZ hπsurj x) (iUpper x hx) (rootLift_spec π hZ hπsurj upperHom _)
        hne' (hupper l hl _ (by omega) x hx)]
      exact M.zero_mem
    · let b := m.natAbs - k
      let a := l * T ^ (-(b : ℤ))
      have hdb : d ≤ b := by dsimp [b]; omega
      have hb : 0 < b := by dsimp [b]; omega
      have hbm : b < m.natAbs := by dsimp [b]; omega
      have hm' : m = -(b : ℤ) - (k : ℤ) := by dsimp [b]; omega
      have he : l * T ^ m = a * q⁻¹ := by
        rw [hm', sub_eq_add_neg, zpow_add]
        simp only [a, q, zpow_neg, zpow_natCast, mul_assoc]
      rw [he]
      apply rank_reflected_mem π hZ hπsurj s hsπ ε K hsm hε hdef hD a q _ _
        hvq.le hq hdeep hcomm (hlower l hl b hdb) M
      · exact hM _ _ (ih (-(b : ℤ)) (by simpa using hbm) l hl)
      · intro x hx
        let g := a * splitUpper s x hx.le * (q * w)
        have ha : π a = π l * Matrix.SpecialLinearGroup.diag2 (t ^ b)⁻¹
            (inv_ne_zero (pow_ne_zero b ht)) := by
          dsimp only [a]
          rw [map_mul, map_zpow, hT, zpow_neg]
          have hb' : (diag2 t ht) ^ (b : ℤ) = diag2 (t ^ b) (pow_ne_zero b ht) := by
            simpa only [zpow_natCast] using diag2_zpow t ht (b : ℤ)
          rw [hb', diag2_inv]
        have hvb : vF (t ^ b) < 1 := by
          rw [map_pow]
          exact pow_lt_one₀ zero_le hvt (by omega)
        have hl' : π l ∈ rankVertex F := by
          obtain ⟨c, j, rfl⟩ := hLint l hl
          rw [map_mul, map_pow, weylLift_map π hZ hπsurj 1 one_ne_zero]
          have hc : π (s c) = c.val := DFunLike.congr_fun hsπ c
          rw [hc]
          exact (rankVertex F).mul_mem (iwahori_le_rankVertex c.property)
            ((rankVertex F).pow_mem rankVertex_wF _)
        have hcalc := reflected_nonunit_entries (t ^ b) (t ^ k) x
          (pow_ne_zero b ht) (pow_ne_zero k ht) hvb hvq hx
        have hheight : vF (t ^ b)⁻¹ * vF (t ^ k)⁻¹ = vF t ^ (-(m.natAbs : ℤ)) := by
          rw [map_inv₀, map_inv₀, map_pow, map_pow, ← zpow_natCast, ← zpow_natCast,
            ← zpow_neg, ← zpow_neg, ← zpow_add₀ (ne_of_gt ((Valuation.pos_iff _).mpr ht))]
          congr 1
          dsimp [b]
          omega
        have hπg : π g = π l * (Matrix.SpecialLinearGroup.diag2 (t ^ b)⁻¹
            (inv_ne_zero (pow_ne_zero b ht)) * upperRoot x *
            (Matrix.SpecialLinearGroup.diag2 (t ^ k) (pow_ne_zero k ht) * wF)) := by
          have hx' : π (splitUpper s x hx.le) = upperRoot x := DFunLike.congr_fun hsπ (iUpper x hx.le)
          calc
            π g = (π a * π (splitUpper s x hx.le)) * (π q * π w) :=
              (map_mul π (a * splitUpper s x hx.le) (q * w)).trans
                (congrArg₂ (· * ·) (map_mul π a (splitUpper s x hx.le)) (map_mul π q w))
            _ = _ := by
              rw [ha, hx', hq, show π w = wF from weylLift_map π hZ hπsurj 1 one_ne_zero]
              simp only [mul_assoc]
        have hbound : sl2Bound (vF t ^ (-(m.natAbs : ℤ))) (π g) := by
          rw [hπg, ← hheight]
          exact sl2Bound_mul_left ((rankVertex_mem _).mp hl') hcalc
        obtain ⟨l', m', z, hl', hm', hz⟩ := orbit_rank_normalForm_bounded π hZ hπsurj
          s hsπ ε K t ht hvt T hT hvgen L hLrep g m.natAbs hbound
        change orbitCoinvariant s hZ ε K g ∈ M
        rw [hz]
        exact M.smul_mem _ (ih m' hm' l' hl')


end RankUpper

section RankTransport

open Representation

variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem coinvariantSpanning_of_retraction (K : Subgroup G)
    {A C : Rep.{u} ℂ G} (f : Intertwiners A C) (g : Intertwiners C A)
    (hfg : f.comp g = IntertwiningMap.id C.ρ) (hgf : g.comp f = IntertwiningMap.id A.ρ) (hA : coinvariantSpanning A K) :
    coinvariantSpanning C K := by
  classical
  let F₀ := Coinvariants.map _ _ (restrictIntertwiner K f)
  let G₀ := Coinvariants.map _ _ (restrictIntertwiner K g)
  have hfg' (x : C) : f (g x) = x := DFunLike.congr_fun hfg x
  have hcancel (x : Coinvariants (C.ρ.comp K.subtype)) : F₀ (G₀ x) = x := by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
    change Coinvariants.mk _ (f (g v)) = Coinvariants.mk _ v
    rw [hfg']
  obtain ⟨S, hS⟩ := hA
  refine ⟨S.image F₀, ?_⟩
  apply top_unique
  intro z _
  let M := Submodule.span ℂ
    {y | ∃ x ∈ S.image F₀, ∃ T : Intertwiners C C, coinvariantEnd K T x = y}
  change z ∈ M
  have hs : Submodule.span ℂ
      {y | ∃ x ∈ S, ∃ T : Intertwiners A A, coinvariantEnd K T x = y} ≤ M.comap F₀ := by
    apply Submodule.span_le.mpr
    rintro y ⟨x,hx,T,rfl⟩
    apply Submodule.subset_span
    refine ⟨F₀ x, Finset.mem_image.mpr ⟨x,hx,rfl⟩, f.comp (T.comp g), ?_⟩
    have h (v : Coinvariants (C.ρ.comp K.subtype)) :
        coinvariantEnd K (f.comp (T.comp g)) v = F₀ (coinvariantEnd K T (G₀ v)) := by
      obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective _ v
      rfl
    rw [h]
    apply congrArg F₀
    apply congrArg (coinvariantEnd K T)
    obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective _ x
    change Coinvariants.mk (A.ρ.comp K.subtype) (g (f w)) = Coinvariants.mk (A.ρ.comp K.subtype) w
    exact congrArg (Coinvariants.mk _) (DFunLike.congr_fun hgf w)
  rw [hS] at hs
  simpa only [Submodule.mem_comap, hcancel] using hs (show G₀ z ∈ ⊤ from trivial)

variable {Z Z' : Subgroup G} {B : Type u} [Group B] (s s' : B →* G)
  (hZ : Z ≤ Subgroup.center G) (hZ' : Z' ≤ Subgroup.center G)
  (ε : Z →* ℂˣ) (ε' : Z' →* ℂˣ)

private theorem coinvariantSpanning_of_split_reparametrization (K : Subgroup G)
    (e : Z' ≃* Z) (he : ∀ z : Z', (e z).val = z.val)
    (b : B ≃* B) (hb : ∀ x : B, s' x = s (b x))
    (hε : ∀ z : Z', ε' z = ε (e z))
    (hsp : coinvariantSpanning (compactInduction s' hZ' ε') K) :
    coinvariantSpanning (compactInduction s hZ ε) K := by
  let C := compactInduction s hZ ε
  let A := compactInduction s' hZ' ε'
  have hf : ∀ a : Z' × B, C.ρ (liftedProduct s' hZ' a) (inducingVector s hZ ε) =
      (ε' a.1 : ℂ) • inducingVector s hZ ε := by
    intro a
    have h : liftedProduct s' hZ' a = liftedProduct s hZ (e a.1, b a.2) := by
      change a.1.val * s' a.2 = (e a.1).val * s (b a.2)
      rw [he, hb]
    rw [h, hε]
    exact inducingVector_eigen s hZ ε (e a.1, b a.2)
  have hg : ∀ a : Z × B, A.ρ (liftedProduct s hZ a) (inducingVector s' hZ' ε') =
      (ε a.1 : ℂ) • inducingVector s' hZ' ε' := by
    intro a
    have hval : (e.symm a.1).val = a.1.val := by
      simpa only [MulEquiv.apply_symm_apply] using (he (e.symm a.1)).symm
    have hb' : s' (b.symm a.2) = s a.2 := by rw [hb, MulEquiv.apply_symm_apply]
    have h : liftedProduct s hZ a = liftedProduct s' hZ' (e.symm a.1, b.symm a.2) := by
      change a.1.val * s a.2 = (e.symm a.1).val * s' (b.symm a.2)
      rw [hval, hb']
    rw [h]
    simpa only [hε, MulEquiv.apply_symm_apply] using
      inducingVector_eigen s' hZ' ε' (e.symm a.1, b.symm a.2)
  let f := characterInductionLift s' hZ' ε' (inducingVector s hZ ε) hf
  let g := characterInductionLift s hZ ε (inducingVector s' hZ' ε') hg
  have hfg : f.comp g = IntertwiningMap.id C.ρ := by
    apply characterInduction_ext s hZ ε
    change f (g (inducingVector s hZ ε)) = inducingVector s hZ ε
    rw [show g (inducingVector s hZ ε) = inducingVector s' hZ' ε' from
      characterInductionLift_seed s hZ ε _ hg]
    exact characterInductionLift_seed s' hZ' ε' _ hf
  have hgf : g.comp f = IntertwiningMap.id A.ρ := by
    apply characterInduction_ext s' hZ' ε'
    change g (f (inducingVector s' hZ' ε')) = inducingVector s' hZ' ε'
    rw [show f (inducingVector s' hZ' ε') = inducingVector s hZ ε from
      characterInductionLift_seed s' hZ' ε' _ hf]
    exact characterInductionLift_seed s hZ ε _ hg
  exact coinvariantSpanning_of_retraction K f g hfg hgf hsp

end RankTransport

section RankLower

open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]

private def postcomposeKernelEquiv {H : Type u} [Group H]
    (π : G →* H) (a : H ≃* H) : (a.toMonoidHom.comp π).ker ≃* π.ker where
  toFun g := ⟨g.val, a.injective (g.property.trans (map_one a).symm)⟩
  invFun g := ⟨g.val, by
    change a (π g.val) = 1
    rw [show π g.val = 1 from g.property, map_one]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (π : G →* SL2 F) [Finite π.ker]
  (hπsurj : Function.Surjective π) (hZ : π.ker ≤ Subgroup.center G)
variable (s : iwahori F →* G)

include hπsurj in
private theorem rank_swap_upperLift
    (p : G →* SL2 F) [Finite p.ker] (hp : Function.Surjective p)
    (hC : p.ker ≤ Subgroup.center G) (t : F) (ht : t ≠ 0)
    (hbase : ∀ y : F, p (lowerLift π hZ hπsurj y) = upperRoot (y / t))
    (x : F) : lowerLift π hZ hπsurj (t * x) = upperLift p hC hp x := by
  let f := (rootLift π hZ hπsurj lowerHom).comp (rootScale t)
  have hf : p.comp f = upperHom := by
    apply MonoidHom.ext
    intro y
    change p (lowerLift π hZ hπsurj (t * y.toAdd)) = upperRoot y.toAdd
    rw [hbase, mul_comm t, mul_div_cancel_right₀ _ ht]
  have he := rootLift_unique p hC hp upperHom f hf
  exact DFunLike.congr_fun he (Multiplicative.ofAdd x)

include hπsurj in
private theorem rank_reparam_upper_disagrees
    (p : G →* SL2 F) [Finite p.ker] (hp : Function.Surjective p)
    (hC : p.ker ≤ Subgroup.center G) (S : iwahori F →* G)
    (t : F) (ht : t ≠ 0)
    (hbase : ∀ y : F, p (lowerLift π hZ hπsurj y) = upperRoot (y / t))
    (hbound : ∀ (y : F), vF y < 1 → vF (y / t) ≤ 1)
    (hsplit : ∀ (y : F) (hy : vF y < 1),
      S (iUpper (y / t) (hbound y hy)) = s (iLower y hy))
    (hD : ¬ ∀ (y : F) (hy : vF y < 1), splitLower s y hy = lowerLift π hZ hπsurj y) :
    ¬ ∀ (x : F) (hx : vF x ≤ 1), splitUpper S x hx = upperLift p hC hp x := by
  intro h
  apply hD
  intro y hy
  have he : t * (y / t) = y := mul_div_cancel₀ y ht
  calc
    splitLower s y hy = splitUpper S (y / t) (hbound y hy) := (hsplit y hy).symm
    _ = upperLift p hC hp (y / t) := h _ _
    _ = lowerLift π hZ hπsurj (t * (y / t)) :=
      (rank_swap_upperLift π hπsurj hZ p hp hC t ht hbase (y / t)).symm
    _ = lowerLift π hZ hπsurj y := congrArg (lowerLift π hZ hπsurj) he

set_option maxHeartbeats 350000 in
include hπsurj in
private theorem rank_reparam_spanning
    (hπ : IsCoveringMap π) (ε : π.ker →* ℂˣ) (hε : Function.Injective ε)
    (hs : Continuous s) (hsπ : π.comp s = (iwahori F).subtype)
    (K : Subgroup G) (hKopen : IsOpen (K : Set G))
    (a : SL2 F ≃* SL2 F) (A : SL2 F ≃ₜ SL2 F) (hA : ∀ g, A g = a g)
    (b : iwahori F ≃* iwahori F) (hb : Continuous b)
    (hab : ∀ x : iwahori F, a (b x).val = x.val)
    (t : F) (ht : t ≠ 0)
    (hlower : ∀ y : F, a (lowerRoot y) = upperRoot (y / t))
    (hbound : ∀ y : F, vF y < 1 → vF (y / t) ≤ 1)
    (hsplit : ∀ (y : F) (hy : vF y < 1),
      b (iUpper (y / t) (hbound y hy)) = iLower y hy)
    (hD : ¬ ∀ (y : F) (hy : vF y < 1), splitLower s y hy = lowerLift π hZ hπsurj y) :
    coinvariantSpanning (compactInduction s hZ ε) K := by
  let p := a.toMonoidHom.comp π
  let S := s.comp b.toMonoidHom
  let e : p.ker ≃* π.ker := postcomposeKernelEquiv π a
  let _ : Finite p.ker := Finite.of_injective e e.injective
  let χ := ε.comp e.toMonoidHom
  have hχ : Function.Injective χ := hε.comp e.injective
  have hp : Function.Surjective p := a.surjective.comp hπsurj
  have hpq : IsCoveringMap p := by
    have he : (⇑p : G → SL2 F) = A ∘ π := funext fun g => (hA (π g)).symm
    rw [he]
    exact hπ.homeomorph_comp A
  have hC : p.ker ≤ Subgroup.center G := fun g hg => hZ (e ⟨g, hg⟩).property
  have hS : Continuous S := hs.comp hb
  have hSp : p.comp S = (iwahori F).subtype := by
    apply MonoidHom.ext
    intro x
    change a (π (s (b x))) = x.val
    exact (congrArg a (DFunLike.congr_fun hsπ (b x))).trans (hab x)
  have hbase (y : F) : p (lowerLift π hZ hπsurj y) = upperRoot (y / t) := by
    change a (π (rootLift π hZ hπsurj lowerHom (Multiplicative.ofAdd y))) =
      upperRoot (y / t)
    exact (congrArg a (rootLift_spec π hZ hπsurj lowerHom (Multiplicative.ofAdd y))).trans (hlower y)
  have hU := rank_reparam_upper_disagrees π hπsurj hZ s p hp hC S t ht hbase hbound
    (fun y hy => congrArg s (hsplit y hy)) hD
  have hsp : coinvariantSpanning (compactInduction S hC χ) K :=
    sl2_coinvariantSpanning_upperOrMatched F G p hpq hp hC χ hχ S hS hSp K hKopen
      (fun h => (hU h).elim)
  exact coinvariantSpanning_of_split_reparametrization
    (Z := π.ker) (Z' := p.ker) (B := iwahori F) s S hZ hC ε χ K
    e (fun _ => rfl) b (fun _ => rfl) (fun _ => rfl) hsp

end RankLower

section RankSwapApply

open scoped ValuativeRel

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]

private theorem rankSwapSplit_continuous (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (hgen : ∀ (x : F), x ≠ 0 → ∃ k : ℤ, vF x = vF t ^ k) :
    Continuous (rankSwapSplit t ht hvt hgen) :=
  Continuous.subtype_mk ((rankSwap_continuous t ht).comp continuous_subtype_val) _

private theorem rankSwapSplit_upper (t : F) (ht : t ≠ 0) (hvt : vF t < 1)
    (hgen : ∀ (x : F), x ≠ 0 → ∃ k : ℤ, vF x = vF t ^ k)
    (y : F) (hy : vF y < 1) (hx : vF (y / t) ≤ 1) :
    rankSwapSplit t ht hvt hgen (iUpper (y / t) hx) = iLower y hy := by
  apply Subtype.ext
  change rankSwap t ht (upperRoot (y / t)) = lowerRoot y
  rw [rankSwap_upper, mul_div_cancel₀ _ ht]

set_option maxHeartbeats 350000 in
private theorem rank_swap_reduce
    (π : G →* SL2 F) [Finite π.ker] (hπ : IsCoveringMap π)
    (hπsurj : Function.Surjective π) (hZ : π.ker ≤ Subgroup.center G)
    (ε : π.ker →* ℂˣ) (hε : Function.Injective ε)
    (s : iwahori F →* G) (hs : Continuous s) (hsπ : π.comp s = (iwahori F).subtype)
    (K : Subgroup G) (hKopen : IsOpen (K : Set G))
    (hD : ¬ ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x) :
    coinvariantSpanning (compactInduction s hZ ε) K := by
  obtain ⟨t, ht, hvt, hgen⟩ := localfield_uniformizer (F := F)
  have hbound (y : F) (hy : vF y < 1) : vF (y / t) ≤ 1 :=
    valuation_div_le ht (rank_uniformizer_bound t ht hvt hgen y hy)
  have hab (x : iwahori F) :
      rankSwap t ht (rankSwapSplit t ht hvt hgen x).val = x.val :=
    rankSwapFun_involutive t ht x.val
  exact rank_reparam_spanning π hπsurj hZ s hπ ε hε hs hsπ K hKopen
    (rankSwap t ht) (rankSwapHomeomorph t ht) (fun _ => rfl)
    (rankSwapSplit t ht hvt hgen) (rankSwapSplit_continuous t ht hvt hgen)
    hab t ht (rankSwap_lower t ht) hbound
    (fun y hy => rankSwapSplit_upper t ht hvt hgen y hy (hbound y hy)) hD

end RankSwapApply

section SL2Cover

open scoped ValuativeRel

variable (F : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
variable (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
variable (π : G →* SL2 F) [Finite π.ker]
variable (hπ : IsCoveringMap π) (hπsurj : Function.Surjective π)
variable (hZ : π.ker ≤ Subgroup.center G)
variable (ε : π.ker →* ℂˣ) (hε : Function.Injective ε)
variable (s : iwahori F →* G) (hs : Continuous s) (hsπ : π.comp s = (iwahori F).subtype)

include hπ hπsurj hε hs hsπ in
private theorem sl2_coinvariantSpanning (K : Subgroup G)
    (_hKcompact : IsCompact (K : Set G)) (hKopen : IsOpen (K : Set G)) :
    coinvariantSpanning (compactInduction s hZ ε) K := by
  by_cases hD : ∀ (x : F) (hx : vF x < 1), splitLower s x hx = lowerLift π hZ hπsurj x
  · exact sl2_coinvariantSpanning_upperOrMatched F G π hπ hπsurj hZ ε hε s hs hsπ K hKopen
      (fun _ => hD)
  · exact rank_swap_reduce π hπ hπsurj hZ ε hε s hs hsπ K hKopen hD

end SL2Cover
end OMA

open OMA.S_mo_421579 in
theorem OMA.solution : type_of% @OMA.S_mo_421579.main := by
  intro F _ _ _ _ _ G _ _ _ _ n π _ hπ hπsurj hZ hn ε hε s hs hsπ E _ _ _ r
  have hsopen : IsOpen (s.range : Set G) :=
    splitting_range_isOpen π (iwahori F) s hs hsπ hπ (iwahori_isOpen (F := F))
  have hsm := compactInduction_smooth s hZ ε hsopen
  constructor
  · refine ⟨balancedRep r, balancedRep_genuine r ε (compactInduction_genuine s hZ ε),
      balancedRep_admissible r hsm (sl2_coinvariantSpanning F G π hπ hπsurj hZ ε hε s hs hsπ),
      balancedRep_induced r ε⟩
  · let η := inverseCharacter ε
    have hη : ∀ z, η z = ε z⁻¹ := fun _ => rfl
    have hηinj : Function.Injective η := hε.comp inv_injective
    letI : CompactSpace s.range := isCompact_iff_compactSpace.mp
      (splitting_range_isCompact (iwahori F) s hs (iwahori_isCompact (F := F)))
    have hsmη := compactInduction_smooth s hZ η hsopen
    exact ⟨smoothCoinducedRep s hZ ε η hη hsmη r,
      smoothCoinducedRep_genuine s hZ ε η hη hsmη r,
      smoothCoinducedRep_admissible s hZ ε η hη hsm hsmη r
        (sl2_coinvariantSpanning F G π hπ hπsurj hZ η hηinj s hs hsπ),
      smoothCoinducedRep_coinduced s hZ ε η hη hsmη r⟩
