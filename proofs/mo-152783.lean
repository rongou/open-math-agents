import OMAStatements.S_mo_152783

/-
Crux. For every X : Type u with a topology, every E : ComplexBundle.{u,v} X,
and every τ : Involution X, set P x = E.Fiber x × E.Fiber (τ.homeo x).
Give Sigma P the topology induced by the map
  ⟨x, (a, b)⟩ ↦ (⟨x, a⟩, ⟨τ.homeo x, b⟩) : Sigma E.Fiber × Sigma E.Fiber.
For every x : X there exist W : Set X and n : ℕ such that W is open,
x ∈ W, and there exists a family e : ∀ y : W, P y ≃ₗ[ℂ] (Fin n → ℂ)
for which the map
  {p : Sigma P // p.1 ∈ W} → W × (Fin n → ℂ),
  p ↦ (⟨p.val.1, p.property⟩, e ⟨p.val.1, p.property⟩ p.val.2)
is a homeomorphism.
-/

open Topology
open OMA.S_mo_152783

namespace Mo152783

universe u v

variable {X : Type u} [TopologicalSpace X]

private def coordinates (E : ComplexBundle.{u,v} X) (τ : Involution X)
    (p : Sigma (fun x => E.Fiber x × E.Fiber (τ.homeo x))) :
    Sigma E.Fiber × Sigma E.Fiber :=
  (⟨p.1, p.2.1⟩, ⟨τ.homeo p.1, p.2.2⟩)

private abbrev sumTopology (E : ComplexBundle.{u,v} X) (τ : Involution X) :
    TopologicalSpace (Sigma (fun x => E.Fiber x × E.Fiber (τ.homeo x))) :=
  TopologicalSpace.induced (coordinates E τ) inferInstance

private theorem product_locally_trivial (E : ComplexBundle.{u,v} X) (τ : Involution X) :
    letI := sumTopology E τ
    ∀ x : X, ∃ (W : Set X) (n : ℕ), IsOpen W ∧ x ∈ W ∧
      ∃ e : ∀ y : W, (E.Fiber y × E.Fiber (τ.homeo y)) ≃ₗ[ℂ] (Fin n → ℂ),
        IsHomeomorph
          (fun p : {p : Sigma (fun y => E.Fiber y × E.Fiber (τ.homeo y)) // p.1 ∈ W} =>
            ((⟨p.val.1, p.property⟩, e ⟨p.val.1, p.property⟩ p.val.2) : W × (Fin n → ℂ))) := by
  letI := sumTopology E τ
  intro x
  obtain ⟨U, m, hU, hxU, a, ha⟩ := E.locally_trivial x
  obtain ⟨V, n, hV, hxV, b, hb⟩ := E.locally_trivial (τ.homeo x)
  let W := U ∩ τ.homeo ⁻¹' V
  let P := {p : Sigma (fun y => E.Fiber y × E.Fiber (τ.homeo y)) // p.1 ∈ W}
  let c : ((Fin m → ℂ) × (Fin n → ℂ)) ≃L[ℂ] (Fin (m + n) → ℂ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin m) (Fin n) (fun _ => ℂ)).symm.trans
      (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) finSumFinEquiv)
  let e : ∀ y : W, (E.Fiber y × E.Fiber (τ.homeo y)) ≃ₗ[ℂ] (Fin (m + n) → ℂ) :=
    fun y => (LinearEquiv.prodCongr (a ⟨y, y.2.1⟩) (b ⟨τ.homeo y, y.2.2⟩)).trans
      c.toLinearEquiv
  refine ⟨W, m + n, hU.inter (hV.preimage τ.homeo.continuous), ⟨hxU, hxV⟩, e, ?_⟩
  let forward : P → W × (Fin (m + n) → ℂ) := fun p => (⟨p.1.1, p.2⟩, e ⟨p.1.1, p.2⟩ p.1.2)
  let backward : W × (Fin (m + n) → ℂ) → P := fun z => ⟨⟨z.1, (e z.1).symm z.2⟩, z.1.2⟩
  have hcoord : IsInducing (coordinates E τ) := IsInducing.induced _
  have hp : Continuous (fun p : P => coordinates E τ p.1) :=
    hcoord.continuous.comp continuous_subtype_val
  have hpU : Continuous (fun p : P =>
      (⟨(coordinates E τ p.1).1, p.2.1⟩ : {p : Sigma E.Fiber // p.1 ∈ U})) :=
    hp.fst.subtype_mk _
  have hpV : Continuous (fun p : P =>
      (⟨(coordinates E τ p.1).2, p.2.2⟩ : {p : Sigma E.Fiber // p.1 ∈ V})) :=
    hp.snd.subtype_mk _
  have hforward : Continuous forward :=
    ((E.continuous_proj.comp hp.fst).subtype_mk _).prodMk
      (c.continuous.comp ((ha.continuous.comp hpU).snd.prodMk (hb.continuous.comp hpV).snd))
  have hbase : Continuous (fun z : W × (Fin (m + n) → ℂ) => (z.1 : X)) :=
    continuous_subtype_val.comp continuous_fst
  have hsplit : Continuous (fun z : W × (Fin (m + n) → ℂ) => c.symm z.2) :=
    c.symm.continuous.comp continuous_snd
  have hbackU : Continuous (fun z : W × (Fin (m + n) → ℂ) =>
      (⟨⟨z.1, (a ⟨z.1, z.1.2.1⟩).symm (c.symm z.2).1⟩, z.1.2.1⟩ :
        {p : Sigma E.Fiber // p.1 ∈ U})) := by
    apply ha.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, LinearEquiv.apply_symm_apply]
    exact (hbase.subtype_mk (fun z => z.1.2.1)).prodMk hsplit.fst
  have hbackV : Continuous (fun z : W × (Fin (m + n) → ℂ) =>
      (⟨⟨τ.homeo z.1, (b ⟨τ.homeo z.1, z.1.2.2⟩).symm (c.symm z.2).2⟩, z.1.2.2⟩ :
        {p : Sigma E.Fiber // p.1 ∈ V})) := by
    apply hb.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, LinearEquiv.apply_symm_apply]
    have hbaseV : Continuous (fun z : W × (Fin (m + n) → ℂ) =>
        (⟨τ.homeo z.1, z.1.2.2⟩ : V)) :=
      (τ.homeo.continuous.comp hbase).subtype_mk _
    exact hbaseV.prodMk hsplit.snd
  have hbackward : Continuous backward := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply hcoord.continuous_iff.mpr
    exact (continuous_subtype_val.comp hbackU).prodMk (continuous_subtype_val.comp hbackV)
  let h : P ≃ₜ W × (Fin (m + n) → ℂ) :=
    { toFun := forward
      invFun := backward
      left_inv := by
        rintro ⟨⟨y, w⟩, hy⟩
        change (⟨⟨y, (e ⟨y, hy⟩).symm (e ⟨y, hy⟩ w)⟩, hy⟩ : P) = ⟨⟨y, w⟩, hy⟩
        simp only [LinearEquiv.symm_apply_apply]
      right_inv := by
        rintro ⟨y, w⟩
        change (y, e y ((e y).symm w)) = (y, w)
        simp only [LinearEquiv.apply_symm_apply]
      continuous_toFun := hforward
      continuous_invFun := hbackward }
  exact h.isHomeomorph

private theorem coordinates_injective (E : ComplexBundle.{u,v} X) (τ : Involution X) :
    Function.Injective (coordinates E τ) := by
  rintro ⟨x, a, b⟩ ⟨y, c, d⟩ h
  have hxy : x = y := congrArg (fun p => p.1.1) h
  subst y
  have hac : a = c := sigma_mk_injective (congrArg Prod.fst h)
  have hbd : b = d := sigma_mk_injective (congrArg Prod.snd h)
  cases hac
  cases hbd
  rfl

private def sumBundle (E : ComplexBundle.{u,v} X) (τ : Involution X) : ComplexBundle.{u,v} X where
  Fiber x := E.Fiber x × E.Fiber (τ.homeo x)
  fiberAdd _ := inferInstance
  fiberModule _ := inferInstance
  totalTopology := sumTopology E τ
  continuous_proj := by
    letI := sumTopology E τ
    exact E.continuous_proj.comp (IsInducing.induced (coordinates E τ)).continuous.fst
  locally_trivial := product_locally_trivial E τ

private theorem coordinates_embedding (E : ComplexBundle.{u,v} X) (τ : Involution X) :
    IsEmbedding (fun p : Sigma (sumBundle E τ).Fiber => coordinates E τ p) :=
  IsEmbedding.induced (coordinates_injective E τ)

private def transportFiber (E : ComplexBundle.{u,v} X) {x y : X} (h : x = y) :
    E.Fiber x ≃ₗ[ℂ] E.Fiber y := by
  cases h
  exact LinearEquiv.refl ℂ _

private theorem transport_total (E : ComplexBundle.{u,v} X) {x y : X} (h : x = y) (a : E.Fiber x) :
    (⟨y, transportFiber E h a⟩ : Sigma E.Fiber) = ⟨x, a⟩ := by
  cases h
  rfl

private def swapFibers (E : ComplexBundle.{u,v} X) (τ : Involution X) (x : X) :
    (sumBundle E τ).Fiber x ≃ₗ[ℂ] (sumBundle E τ).Fiber (τ.homeo x) :=
  (LinearEquiv.prodComm ℂ (E.Fiber x) (E.Fiber (τ.homeo x))).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _) (transportFiber E (τ.square x).symm))

private def swapTotal (E : ComplexBundle.{u,v} X) (τ : Involution X)
    (p : Sigma (sumBundle E τ).Fiber) : Sigma (sumBundle E τ).Fiber :=
  ⟨τ.homeo p.1, swapFibers E τ p.1 p.2⟩

private theorem coordinates_swap (E : ComplexBundle.{u,v} X) (τ : Involution X)
    (p : Sigma (sumBundle E τ).Fiber) :
    coordinates E τ (swapTotal E τ p) = (coordinates E τ p).swap :=
  Prod.ext rfl (transport_total E (τ.square p.1).symm p.2.1)

private def swapBundle (E : ComplexBundle.{u,v} X) (τ : Involution X) : EquivariantBundle.{u,v} τ where
  bundle := sumBundle E τ
  action := swapFibers E τ
  continuous_action := by
    apply (coordinates_embedding E τ).continuous_iff.mpr
    change Continuous ((fun p : Sigma (sumBundle E τ).Fiber => coordinates E τ p) ∘ swapTotal E τ)
    have he : ((fun p : Sigma (sumBundle E τ).Fiber => coordinates E τ p) ∘ swapTotal E τ) =
        Prod.swap ∘ (fun p : Sigma (sumBundle E τ).Fiber => coordinates E τ p) :=
      funext (coordinates_swap E τ)
    rw [he]
    exact continuous_swap.comp (coordinates_embedding E τ).continuous
  involutive_action := by
    intro p
    apply (coordinates_embedding E τ).injective
    calc
      coordinates E τ (swapTotal E τ (swapTotal E τ p)) =
          (coordinates E τ (swapTotal E τ p)).swap := coordinates_swap E τ _
      _ = ((coordinates E τ p).swap).swap := congrArg Prod.swap (coordinates_swap E τ p)
      _ = coordinates E τ p := rfl

private theorem swapBundle_isSwapSum (E : ComplexBundle.{u,v} X) (τ : Involution X) :
    IsSwapSum E (swapBundle E τ) :=
  ⟨{ fiberEquiv := fun _ => LinearEquiv.refl ℂ _
     embedding := coordinates_embedding E τ },
   coordinates_swap E τ⟩

private theorem hom_total_injective (A B : ComplexBundle.{u,v} X) :
    Function.Injective (BundleHom.total (E := A) (F := B)) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  have he : f = g := by
    funext x
    apply LinearMap.ext
    intro a
    exact sigma_mk_injective (congrFun h ⟨x, a⟩)
  cases he
  rfl

private theorem swapBundle_isCoinduced (E : ComplexBundle.{u,v} X) (τ : Involution X) :
    IsCoinduced E (swapBundle E τ) := by
  let ev : BundleHom (swapBundle E τ).bundle E :=
    { fiberMap := fun x => LinearMap.fst ℂ (E.Fiber x) (E.Fiber (τ.homeo x))
      continuous_total := (coordinates_embedding E τ).continuous.fst }
  refine ⟨ev, ?_⟩
  intro F f
  let lift : BundleHom F.bundle (swapBundle E τ).bundle :=
    { fiberMap := fun x => (f.fiberMap x).prod ((f.fiberMap (τ.homeo x)).comp (F.action x).toLinearMap)
      continuous_total := by
        apply (coordinates_embedding E τ).continuous_iff.mpr
        exact f.continuous_total.prodMk (f.continuous_total.comp F.continuous_action) }
  have lift_coords (p : Sigma F.bundle.Fiber) :
      coordinates E τ (lift.total p) = (f.total p, f.total (F.act p)) := rfl
  refine ⟨lift, ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro p
    apply coordinates_injective E τ
    calc
      coordinates E τ (lift.total (F.act p)) = (f.total (F.act p), f.total (F.act (F.act p))) :=
        lift_coords (F.act p)
      _ = (f.total (F.act p), f.total p) :=
        congrArg (fun q => (f.total (F.act p), f.total q)) (F.involutive_action p)
      _ = (coordinates E τ (lift.total p)).swap := (congrArg Prod.swap (lift_coords p)).symm
      _ = coordinates E τ (swapTotal E τ (lift.total p)) :=
        (coordinates_swap E τ (lift.total p)).symm
  · intro g hg
    apply hom_total_injective
    funext p
    apply coordinates_injective E τ
    rw [lift_coords]
    apply Prod.ext
    · exact hg.2 p
    · calc
        (coordinates E τ (g.total p)).2 =
            (coordinates E τ ((swapBundle E τ).act (g.total p))).1 :=
          (congrArg Prod.fst (coordinates_swap E τ (g.total p))).symm
        _ = (coordinates E τ (g.total (F.act p))).1 := by rw [hg.1 p]
        _ = f.total (F.act p) := hg.2 (F.act p)

end Mo152783

open Mo152783

theorem OMA.solution : type_of% @OMA.S_mo_152783.main := by
  intro X _ τ E
  exact ⟨swapBundle E τ, swapBundle E τ,
    swapBundle_isCoinduced E τ, swapBundle_isSwapSum E τ, rfl⟩

