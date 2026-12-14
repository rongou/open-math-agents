import OMAStatements.S_mo_435922

/-
Crux (exists_torus_invariant_cartan_metric)

∀ (G E : Type*) [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ConnectedSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G] [IsTopologicalGroup G],
  IsSemisimpleLieGroup G E →
  ∀ (D : Subgroup G), IsTorus D →
    identityComponent (Subgroup.centralizer (D : Set G)) = D →
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (∀ a : bracketAutomorphisms (transportBracket e (groupContinuousLieBracket G E)),
        star a.val ∈ bracketAutomorphisms (transportBracket e (groupContinuousLieBracket G E))) ∧
      (∀ d ∈ D, transportUnit e ((continuousAdjoint G E).toHomUnits d) ∈
        unitarySubgroup (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
-/

open scoped ContDiff Manifold Topology Pointwise commutatorElement
open OMA.S_mo_435922

namespace OMA.Mo435922

open Filter Set in
private theorem local_image_of_eq_tangent_ker
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : E → V} {c : V → W} {p : E} {A : E →L[ℝ] V} {B : V →L[ℝ] W}
    (hf : HasStrictFDerivAt f A p) (hc : HasStrictFDerivAt c B (f p))
    (hA : Function.Injective A) (hAB : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap)
    (hzero : ∀ᶠ x in 𝓝 p, c (f x) = 0) (U : Set E) (hU : U ∈ 𝓝 p) :
    f '' U ∈ 𝓝[{y | c y = 0}] (f p) := by
  obtain ⟨P₀, hP₀⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hA)
  let P := P₀.toContinuousLinearMap
  have hP (x : E) : P (A x) = x := by
    change P₀ (A.toLinearMap x) = x
    exact DFunLike.congr_fun hP₀ x
  have hBA (x : E) : B (A x) = 0 := by
    have hx : A x ∈ LinearMap.range A.toLinearMap := ⟨x, rfl⟩
    rwa [hAB] at hx
  let S := LinearMap.ker P.toLinearMap
  let BS : S →L[ℝ] W := B.comp S.subtypeL
  have hBS : Function.Injective BS := by
    change Function.Injective BS.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : (x : V) ∈ LinearMap.ker B.toLinearMap := hx
    rw [← hAB] at hx'
    obtain ⟨u, hu⟩ := hx'
    have hz : P (x : V) = 0 := x.property
    change A u = (x : V) at hu
    rw [← hu, hP] at hz
    subst u
    exact Subtype.ext (by simpa using hu.symm)
  obtain ⟨Q₀, hQ₀⟩ := BS.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hBS)
  let Q := Q₀.toContinuousLinearMap
  have hQ (x : S) : Q (B (x : V)) = x := by
    change Q₀ (BS.toLinearMap x) = x
    exact DFunLike.congr_fun hQ₀ x
  let L : V →L[ℝ] E × S := P.prod (Q.comp B)
  have hL (x : E) (y : S) : L (A x + (y : V)) = (x, y) := by
    have hy : P (y : V) = 0 := y.property
    change (P (A x + (y : V)), Q (B (A x + (y : V)))) = (x, y)
    rw [map_add P, hP, hy, add_zero, map_add B, hBA, zero_add, hQ]
  have hLi : Function.Injective L := by
    intro x y hxy
    let remainder (z : V) : S :=
      ⟨z - A (P z), by
        change P (z - A (P z)) = 0
        rw [map_sub, hP, sub_self]⟩
    have zsplit (z : V) : A (P z) + (remainder z : V) = z := by
      change A (P z) + (z - A (P z)) = z
      abel
    have he (z : V) : L z = (P z, remainder z) := by
      have heq := hL (P z) (remainder z)
      rwa [zsplit] at heq
    rw [he x, he y] at hxy
    calc
      x = A (P x) + (remainder x : V) := (zsplit x).symm
      _ = A (P y) + (remainder y : V) := by
        rw [(Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]
      _ = y := zsplit y
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hLi,
    fun ⟨x, y⟩ => ⟨A x + (y : V), hL x y⟩⟩).toContinuousLinearEquiv
  let F (y : V) := (P y, Q (c y))
  have hF : HasStrictFDerivAt F (e : V →L[ℝ] E × S) (f p) :=
    P.hasStrictFDerivAt.prodMk (Q.hasStrictFDerivAt.comp _ hc)
  have hPf : HasStrictFDerivAt (P ∘ f)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p := by
    have h := P.hasStrictFDerivAt.comp p hf
    have heq : P.comp A = ContinuousLinearMap.id ℝ E := DFunLike.ext _ _ hP
    rwa [heq] at h
  let r := hPf.localInverse (P ∘ f) (ContinuousLinearEquiv.refl ℝ E) p
  have hr : r (P (f p)) = p := hPf.localInverse_apply_image
  have hrc : ContinuousAt r (P (f p)) := hPf.localInverse_continuousAt
  have hR : Tendsto (r ∘ P) (𝓝 (f p)) (𝓝 p) := by
    have h := (hrc.comp P.continuous.continuousAt).tendsto
    change Tendsto (r ∘ P) (𝓝 (f p)) (𝓝 (r (P (f p)))) at h
    rwa [hr] at h
  have hI := hF.eventually_left_inverse
  have hz := hR.eventually hzero
  have hmem := hR hU
  have hfnear : Tendsto (fun y => f (r (P y))) (𝓝 (f p)) (𝓝 (f p)) :=
    hf.hasFDerivAt.continuousAt.tendsto.comp hR
  have hpf := P.continuous.continuousAt.tendsto.eventually hPf.eventually_right_inverse
  change ∀ᶠ y in 𝓝[{y | c y = 0}] (f p), y ∈ f '' U
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hI, hfnear.eventually hI, hz, hmem, hpf] with y hy hy' hzero' hmem' hpf' hy0
  have hy0' : c y = 0 := hy0
  change c (f (r (P y))) = 0 at hzero'
  have hu : F (f (r (P y))) = F y := Prod.ext hpf' (by simp only [F, hzero', hy0'])
  have happ := congrArg (hF.localInverse F e (f p)) hu
  exact ⟨r (P y), hmem', hy'.symm.trans (happ.trans hy)⟩


private theorem exists_bracket_residual (L : Type*) [NormedAddCommGroup L]
    [NormedSpace ℝ L] (bracket : L →L[ℝ] (L →L[ℝ] L)) :
    ∃ (c : (L →L[ℝ] L) → (L →L[ℝ] (L →L[ℝ] L)))
      (B : (L →L[ℝ] L) →L[ℝ] (L →L[ℝ] (L →L[ℝ] L))),
      HasStrictFDerivAt c B 1 ∧
      (∀ A, c A = 0 ↔ ∀ x y : L, A (bracket x y) = bracket (A x) (A y)) ∧
      (∀ D, B D = 0 ↔ ∀ x y : L, D (bracket x y) = bracket (D x) y + bracket x (D y)) := by
  let compEnd := ContinuousLinearMap.compL ℝ L L L
  let post := ContinuousLinearMap.compL ℝ L (L →L[ℝ] L) (L →L[ℝ] L)
  let lhs : (L →L[ℝ] L) →L[ℝ] (L →L[ℝ] (L →L[ℝ] L)) := (post.flip bracket).comp compEnd
  let pre : (L →L[ℝ] L) →L[ℝ] ((L →L[ℝ] (L →L[ℝ] L)) →L[ℝ] (L →L[ℝ] (L →L[ℝ] L))) := post.comp compEnd.flip
  let act : (L →L[ℝ] L) →L[ℝ] (L →L[ℝ] (L →L[ℝ] L)) := ContinuousLinearMap.compL ℝ L L (L →L[ℝ] L) bracket
  let c (u : (L →L[ℝ] L)) := lhs u - pre u (act u)
  have hp : HasStrictFDerivAt (fun u : (L →L[ℝ] L) => pre u) pre (1 : (L →L[ℝ] L)) := by
    change HasStrictFDerivAt (⇑pre) pre _
    exact ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ)
      (E := L →L[ℝ] L) (F := (L →L[ℝ] (L →L[ℝ] L)) →L[ℝ] (L →L[ℝ] (L →L[ℝ] L))) pre
  have ha : HasStrictFDerivAt (fun u : (L →L[ℝ] L) => act u) act (1 : (L →L[ℝ] L)) := by
    change HasStrictFDerivAt (⇑act) act _
    exact ContinuousLinearMap.hasStrictFDerivAt act
  have hc := (lhs.hasStrictFDerivAt (x := (1 : (L →L[ℝ] L)))).sub (HasStrictFDerivAt.clm_apply (𝕜 := ℝ) (E := L →L[ℝ] L)
      (G := L →L[ℝ] (L →L[ℝ] L)) (H := L →L[ℝ] (L →L[ℝ] L)) hp ha)
  refine ⟨c, _, hc, ?_, ?_⟩
  · intro u
    constructor
    · intro hu x y
      have h := DFunLike.congr_fun (DFunLike.congr_fun hu x) y
      change u (bracket x y) - bracket (u x) (u y) = 0 at h
      exact sub_eq_zero.mp h
    · intro hu
      ext x y
      change u (bracket x y) - bracket (u x) (u y) = 0
      rw [hu, sub_self]
  · intro D
    constructor
    · intro hD x y
      have h := DFunLike.congr_fun (DFunLike.congr_fun hD x) y
      change D (bracket x y) - (bracket (D x) y + bracket x (D y)) = 0 at h
      exact sub_eq_zero.mp h
    · intro hD
      ext x y
      change D (bracket x y) - (bracket (D x) y + bracket x (D y)) = 0
      rw [hD, sub_self]

section BracketAutomorphisms

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
variable (br : L →L[ℝ] (L →L[ℝ] L))

private def bracketLocus : Set (L →L[ℝ] L) :=
  {a | ∀ x y : L, a (br x y) = br (a x) (a y)}

private def bracketAutomorphisms : Subgroup (L →L[ℝ] L)ˣ where
  carrier := Units.val ⁻¹' bracketLocus br
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb x y
    change (a : L →L[ℝ] L) ((b : L →L[ℝ] L) (br x y)) =
      br ((a : L →L[ℝ] L) ((b : L →L[ℝ] L) x)) ((a : L →L[ℝ] L) ((b : L →L[ℝ] L) y))
    rw [hb x y, ha]
  inv_mem' := by
    intro a ha x y
    let A := (a : L →L[ℝ] L)
    let B := (↑a⁻¹ : L →L[ℝ] L)
    have hab (z : L) : A (B z) = z := by
      change (↑(a * a⁻¹) : L →L[ℝ] L) z = z
      rw [mul_inv_cancel]
      rfl
    have hba (z : L) : B (A z) = z := by
      change (↑(a⁻¹ * a) : L →L[ℝ] L) z = z
      rw [inv_mul_cancel]
      rfl
    have h := ha (B x) (B y)
    change A (br (B x) (B y)) = br (A (B x)) (A (B y)) at h
    simp only [hab] at h
    simpa only [hba] using (congrArg B h).symm

private theorem isClosed_bracketAutomorphisms :
    IsClosed (bracketAutomorphisms br : Set (L →L[ℝ] L)ˣ) := by
  have he : (bracketAutomorphisms br : Set (L →L[ℝ] L)ˣ) =
      ⋂ x : L, ⋂ y : L, {a : (L →L[ℝ] L)ˣ |
        (a : L →L[ℝ] L) (br x y) = br ((a : L →L[ℝ] L) x) ((a : L →L[ℝ] L) y)} := by
    ext a
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [he]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_
  · exact (ContinuousLinearMap.apply ℝ L (br x y)).continuous.comp Units.continuous_val
  · exact (br.continuous.comp ((ContinuousLinearMap.apply ℝ L x).continuous.comp
      Units.continuous_val)).clm_apply
      ((ContinuousLinearMap.apply ℝ L y).continuous.comp Units.continuous_val)

end BracketAutomorphisms

section CartanMetricHelpers

noncomputable section

open Filter Set

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

private abbrev Endomorphism (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :=
  L →L[ℝ] L

private abbrev BracketTensor (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :=
  L →L[ℝ] Endomorphism L

private def endomorphismTrace : Endomorphism L →L[ℝ] ℝ :=
  (show Endomorphism L →ₗ[ℝ] ℝ from
    { toFun := fun f => LinearMap.trace ℝ L f.toLinearMap
      map_add' := fun f g => map_add (LinearMap.trace ℝ L) f.toLinearMap g.toLinearMap
      map_smul' := fun r f => map_smul (LinearMap.trace ℝ L) r f.toLinearMap
    }).toContinuousLinearMap

private def tracePairing (u v : BracketTensor L) : LinearMap.BilinForm ℝ L where
  toFun x := (endomorphismTrace.comp
    ((ContinuousLinearMap.compL ℝ L L L).flip (u x))).comp v |>.toLinearMap
  map_add' x y := by
    ext z
    change endomorphismTrace (v z * u (x + y)) =
      endomorphismTrace (v z * u x) + endomorphismTrace (v z * u y)
    rw [map_add, mul_add, map_add]
  map_smul' a x := by
    ext z
    change endomorphismTrace (v z * u (a • x)) = a • endomorphismTrace (v z * u x)
    rw [map_smul, mul_smul_comm, map_smul]

private theorem tracePairing_apply (u v : BracketTensor L) (x y : L) :
    tracePairing u v x y = LinearMap.trace ℝ L ((u x).toLinearMap * (v y).toLinearMap) := by
  exact LinearMap.trace_mul_comm ℝ (v y).toLinearMap (u x).toLinearMap

private theorem tracePairing_invariant (b : BracketTensor L)
    (hjac : ∀ x y z, b x (b y z) - b y (b x z) = b (b x y) z)
    (x y z : L) :
    tracePairing b b (b x y) z = tracePairing b b x (b y z) := by
  have h (x y : L) : (b (b x y)).toLinearMap = ⁅(b x).toLinearMap, (b y).toLinearMap⁆ := by
    ext z
    exact (hjac x y z).symm
  simp only [tracePairing_apply, h, LinearMap.trace_lie_mul_eq]

private theorem infinitesimal_bracket_change (b d : BracketTensor L)
    (hb : (tracePairing b b).Nondegenerate)
    (hjac : ∀ x y z, b x (b y z) - b y (b x z) = b (b x y) z)
    (hd : ∀ x y z, b x (d y z) - d y (b x z) + (d x (b y z) - b y (d x z)) =
      d (b x y) z + b (d x y) z) :
    ∃ A : Endomorphism L,
      (∀ x y, d x y = b (A x) y + b x (A y) - A (b x y)) ∧
      (∀ a : L ≃L[ℝ] L,
        (∀ x y, a (b x y) = b (a x) (a y)) →
        (∀ x y, a (d x y) = d (a x) (a y)) → ∀ x, A (a x) = a (A x)) := by
  let B := tracePairing b b
  let P := tracePairing d b
  let A := ((B.toDual hb).symm.toLinearMap.comp P).toContinuousLinearMap
  have hA (x z : L) : B (A x) z = P x z := by
    change B.toDual hb ((B.toDual hb).symm (P x)) z = P x z
    rw [LinearEquiv.apply_symm_apply]
  have hcomm (x y : L) :
      (b (b x y)).toLinearMap = ⁅(b x).toLinearMap, (b y).toLinearMap⁆ := by
    ext z
    exact (hjac x y z).symm
  refine ⟨A, ?_, ?_⟩
  · intro x y
    apply (B.toDual hb).injective
    apply LinearMap.ext
    intro z
    let tr := LinearMap.trace ℝ L
    let bx := (b x).toLinearMap
    let byy := (b y).toLinearMap
    let bz := (b z).toLinearMap
    let dx := (d x).toLinearMap
    let dy := (d y).toLinearMap
    have he : ⁅bx, dy⁆ + ⁅dx, byy⁆ = (d (b x y)).toLinearMap + (b (d x y)).toLinearMap := by
      ext w
      exact hd x y w
    have h1 : tr (⁅bx, dy⁆ * bz) = P y (b z x) := by
      change tr (⁅bx, dy⁆ * bz) = _
      rw [tracePairing_apply, hcomm]
      symm
      rw [← LinearMap.trace_lie_mul_eq, LinearMap.trace_mul_comm,
        LinearMap.trace_lie_mul_eq]
    have h2 : tr (⁅dx, byy⁆ * bz) = P x (b y z) := by
      rw [tracePairing_apply, hcomm, LinearMap.trace_lie_mul_eq]
    have ht := congrArg (fun v : Module.End ℝ L => tr (v * bz)) he
    change tr ((⁅bx, dy⁆ + ⁅dx, byy⁆) * bz) =
      tr (((d (b x y)).toLinearMap + (b (d x y)).toLinearMap) * bz) at ht
    rw [add_mul, add_mul, map_add, map_add, h1, h2] at ht
    have hright : tr ((d (b x y)).toLinearMap * bz) + tr ((b (d x y)).toLinearMap * bz) =
        P (b x y) z + B (d x y) z := by simp only [P, B, tracePairing_apply]; rfl
    rw [hright] at ht
    have hsymm (u v : L) : B u v = B v u := by
      simp only [B, tracePairing_apply]
      exact LinearMap.trace_mul_comm ℝ _ _
    have hleft : P y (b z x) = B (b x (A y)) z := calc
      _ = B (A y) (b z x) := (hA _ _).symm
      _ = B (b z x) (A y) := hsymm _ _
      _ = B z (b x (A y)) := tracePairing_invariant b hjac _ _ _
      _ = _ := hsymm _ _
    rw [hleft, ← hA x, ← tracePairing_invariant b hjac, ← hA (b x y)] at ht
    change B (d x y) z = B (b (A x) y + b x (A y) - A (b x y)) z
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    linarith
  · intro a ha hda x
    have hpair {u v : BracketTensor L}
        (hu : ∀ x y, a (u x y) = u (a x) (a y))
        (hv : ∀ x y, a (v x y) = v (a x) (a y)) (x y : L) :
        tracePairing u v (a x) (a y) = tracePairing u v x y := by
      have h (c : BracketTensor L) (hc : ∀ x y, a (c x y) = c (a x) (a y)) (z : L) :
          (c (a z)).toLinearMap = a.toLinearEquiv.conjAlgEquiv ℝ (c z).toLinearMap := by
        ext w
        change c (a z) w = a (c z (a.symm w))
        rw [hc, a.apply_symm_apply]
      rw [tracePairing_apply, tracePairing_apply, h u hu, h v hv, ← map_mul,
        ]
      exact LinearMap.trace_conj' _ _
    apply (B.toDual hb).injective
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := a.surjective y
    change B (A (a x)) (a z) = B (a (A x)) (a z)
    rw [hA]
    exact (hpair hda ha x z).trans ((hA x z).symm.trans (hpair ha ha (A x) z).symm)

private abbrev JacobiTensor (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :=
  L →L[ℝ] BracketTensor L

private def jacobiBilinear (u v : BracketTensor L) : JacobiTensor L :=
  let op := ContinuousLinearMap.compL ℝ L L L
  let first := ((ContinuousLinearMap.compL ℝ L (Endomorphism L) (Endomorphism L)).flip v).comp
    (op.comp u)
  let last := (ContinuousLinearMap.compL ℝ L L (Endomorphism L) u).comp v
  first - first.flip - last

private theorem jacobiBilinear_apply (u v : BracketTensor L) (x y z : L) :
    jacobiBilinear u v x y z = u x (v y z) - u y (v x z) - u (v x y) z := rfl

private abbrev JacobiCoordinates (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :=
  (Fin (Module.finrank ℝ L) × Fin (Module.finrank ℝ L) × Fin (Module.finrank ℝ L)) → L

private theorem jacobiTensor_zero_of_coordinates (v : JacobiTensor L)
    (h : ∀ i j k, v (Module.finBasis ℝ L i) (Module.finBasis ℝ L j)
      (Module.finBasis ℝ L k) = 0) : v = 0 := by
  let q := Module.finBasis ℝ L
  apply ContinuousLinearMap.coe_injective
  apply q.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply q.ext
  intro j
  apply ContinuousLinearMap.coe_injective
  apply q.ext
  intro k
  exact h i j k

private def continuousBilinearOfLinear {V J : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (F : V →ₗ[ℝ] V →ₗ[ℝ] J) :
    V →L[ℝ] V →L[ℝ] J :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)).toLinearMap.comp F)

private def jacobiOperator : BracketTensor L →L[ℝ] BracketTensor L →L[ℝ] JacobiCoordinates L := by
  let q := Module.finBasis ℝ L
  let F := LinearMap.mk₂ ℝ (jacobiBilinear (L := L))
    (by intros; ext x y z; simp only [jacobiBilinear_apply, add_apply]; abel)
    (by intros; ext x y z; simp only [jacobiBilinear_apply, smul_apply, smul_sub])
    (by intros; ext x y z; simp only [jacobiBilinear_apply, add_apply, map_add]; abel)
    (by intros; ext x y z; simp only [jacobiBilinear_apply, smul_apply, map_smul, smul_sub])
  let coords : JacobiTensor L →ₗ[ℝ] JacobiCoordinates L :=
    { toFun := fun v a => v (q a.1) (q a.2.1) (q a.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact continuousBilinearOfLinear (V := BracketTensor L) (J := JacobiCoordinates L) (F.compr₂ coords)

private theorem jacobiOperator_apply (u v : BracketTensor L)
    (a : Fin (Module.finrank ℝ L) × Fin (Module.finrank ℝ L) × Fin (Module.finrank ℝ L)) :
    jacobiOperator (L := L) u v a = jacobiBilinear u v (Module.finBasis ℝ L a.1)
      (Module.finBasis ℝ L a.2.1) (Module.finBasis ℝ L a.2.2) := rfl

private def bilinearDiagonalDerivative {V J : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup J] [NormedSpace ℝ J]
    (F : V →L[ℝ] V →L[ℝ] J) (b : V) : V →L[ℝ] J :=
  F b + F.flip b

private theorem strictDerivative_bilinear_diagonal {V J : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup J] [NormedSpace ℝ J]
    (F : V →L[ℝ] V →L[ℝ] J) (b : V) :
    HasStrictFDerivAt (fun c : V => F c c) (bilinearDiagonalDerivative F b) b := by
  have h := F.hasStrictFDerivAt.clm_apply ((ContinuousLinearMap.id ℝ V).hasStrictFDerivAt (x := b))
  simpa only [bilinearDiagonalDerivative, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply] using h

private theorem continuous_bilinear_diagonal {V J : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup J] [NormedSpace ℝ J]
    (F : V →L[ℝ] V →L[ℝ] J) : Continuous (fun c : V => F c c) :=
  F.continuous.clm_apply continuous_id

private def bracketChangeMap (b : BracketTensor L) (u v : Endomorphism L) : BracketTensor L :=
  let op := ContinuousLinearMap.compL ℝ L L L
  ((op v).comp (op.flip u)).comp (b.comp u)

private theorem bracketChangeMap_apply (b : BracketTensor L) (u v : Endomorphism L) (x y : L) :
    bracketChangeMap b u v x y = v (b (u x) (u y)) := rfl

private theorem bracketChange_strictDerivative (b : BracketTensor L) :
    ∃ A : Endomorphism L →L[ℝ] BracketTensor L,
      HasStrictFDerivAt (fun u => bracketChangeMap b u (Ring.inverse u)) A 1 ∧
      ∀ u x y, A u x y = b (u x) y + b x (u y) - u (b x y) := by
  let _ : CompleteSpace L := FiniteDimensional.complete ℝ L
  let V := Endomorphism L
  let W := BracketTensor L
  let op := ContinuousLinearMap.compL ℝ L L L
  let inner : V →L[ℝ] W := ContinuousLinearMap.compL ℝ L L V b
  let pre : V →L[ℝ] (V →L[ℝ] V) := op.flip
  let post : V →L[ℝ] (V →L[ℝ] V) := op
  have hi : HasStrictFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℝ V)) (1 : V) := by
    have h := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Vˣ)
    have he : (ContinuousLinearMap.mulLeftRight ℝ V) 1 1 = ContinuousLinearMap.id ℝ V := by
      ext u
      simp
    simpa only [inv_one, Units.val_one, he] using h
  have hpre : HasStrictFDerivAt (⇑pre) pre (1 : V) := pre.hasStrictFDerivAt
  have hin : HasStrictFDerivAt (⇑inner) inner (1 : V) := inner.hasStrictFDerivAt
  have hp := hpre.clm_comp hin
  have hpost : HasStrictFDerivAt (fun u : V => post (Ring.inverse u))
      (post.comp (-(ContinuousLinearMap.id ℝ V))) (1 : V) :=
    HasStrictFDerivAt.comp (1 : V) (g := ⇑post) (f := Ring.inverse) post.hasStrictFDerivAt hi
  have h := hpost.clm_comp hp
  refine ⟨_, h, ?_⟩
  intro u x y
  rw [show Ring.inverse (1 : V) = 1 by simp]
  change (b (u x) y + b x (u y)) + -u (b x y) = _
  abel

private def invariantTensors {ι : Type*} (r : ι → L ≃L[ℝ] L) :
    Submodule ℝ (BracketTensor L) where
  carrier := {b | ∀ i x y, r i (b x y) = b (r i x) (r i y)}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc i x y
    exact (map_add (r i) _ _).trans (congrArg₂ (· + ·) (hb i x y) (hc i x y))
  smul_mem' := by
    intro a b hb i x y
    exact (map_smul (r i) _ _).trans (congrArg (a • ·) (hb i x y))

private def commutingEndomorphisms {ι : Type*} (r : ι → L ≃L[ℝ] L) :
    Submodule ℝ (Endomorphism L) where
  carrier := {u | ∀ i x, u (r i x) = r i (u x)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i x
    exact (congrArg₂ (· + ·) (ha i x) (hb i x)).trans (map_add (r i) _ _).symm
  smul_mem' := by
    intro a b hb i x
    exact (congrArg (a • ·) (hb i x)).trans (map_smul (r i) _ _).symm

private def lieTensors {ι : Type*} (r : ι → L ≃L[ℝ] L) : Set (BracketTensor L) :=
  {b | (∀ x y, b x y = -b y x) ∧ (∀ x y z, jacobiBilinear b b x y z = 0) ∧
    b ∈ invariantTensors r}

private theorem transfer_lieTensor {ι : Type*} (r : ι → L ≃L[ℝ] L)
    {b : BracketTensor L} (hb : b ∈ lieTensors r) (a : L ≃L[ℝ] L)
    (ha : a.toContinuousLinearMap ∈ commutingEndomorphisms r) :
    bracketChangeMap b a a.symm ∈ lieTensors r := by
  have hc (i : ι) (x : L) : r i (a.symm x) = a.symm (r i x) := by
    apply a.injective
    rw [show a (r i (a.symm x)) = r i (a (a.symm x)) from ha i _, a.apply_symm_apply,
      a.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change a.symm (b (a x) (a y)) = -a.symm (b (a y) (a x))
    rw [hb.1 (a x) (a y), map_neg]
  · intro x y z
    simp only [jacobiBilinear_apply, bracketChangeMap_apply]
    change a.symm (b (a x) (a (a.symm (b (a y) (a z))))) -
      a.symm (b (a y) (a (a.symm (b (a x) (a z))))) -
      a.symm (b (a (a.symm (b (a x) (a y)))) (a z)) = 0
    rw [a.apply_symm_apply, a.apply_symm_apply, a.apply_symm_apply,
      ← map_sub, ← map_sub, ← jacobiBilinear_apply, hb.2.1, map_zero]
  · intro i x y
    simp only [bracketChangeMap_apply, hc]
    change r i (a.symm (b (a x) (a y))) = a.symm (b (a (r i x)) (a (r i y)))
    rw [hc]
    rw [show a (r i x) = r i (a x) from ha i x,
      show a (r i y) = r i (a y) from ha i y, show r i (b (a x) (a y)) = _ from hb.2.2 i _ _]

set_option maxHeartbeats 600000 in
private theorem lieTensor_local_rigidity {ι : Type*} (r : ι → L ≃L[ℝ] L)
    (b : BracketTensor L) (hb : b ∈ lieTensors r) (hB : (tracePairing b b).Nondegenerate) :
    ∀ᶠ c in 𝓝[lieTensors r] b, ∃ a : L ≃L[ℝ] L,
      a.toContinuousLinearMap ∈ commutingEndomorphisms r ∧ c = bracketChangeMap b a a.symm := by
  let _ : CompleteSpace L := FiniteDimensional.complete ℝ L
  let V := Endomorphism L
  let W := BracketTensor L
  letI : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (Endomorphism L))
  letI : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (Endomorphism L))
  letI : NormedAddCommGroup W := inferInstanceAs (NormedAddCommGroup (BracketTensor L))
  letI : NormedSpace ℝ W := inferInstanceAs (NormedSpace ℝ (BracketTensor L))
  let C := commutingEndomorphisms r
  let D := invariantTensors r
  obtain ⟨Q, hQ⟩ := D.exists_isCompl
  letI : NormedSpace ℝ Q := Submodule.normedSpace (show Submodule ℝ (BracketTensor L) from Q)
  let p₀ : W →ₗ[ℝ] Q := Q.projectionOnto D hQ.symm
  let p : W →L[ℝ] Q := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := Q) p₀
  have hp (x : W) : p x = 0 ↔ x ∈ D := Submodule.projectionOnto_apply_eq_zero_iff hQ.symm
  let J : W →L[ℝ] W →L[ℝ] JacobiCoordinates L := jacobiOperator
  let j : W →L[ℝ] JacobiCoordinates L :=
    bilinearDiagonalDerivative (V := W) (J := JacobiCoordinates L) J b
  have hj : HasStrictFDerivAt (fun c : W => J c c) j b :=
    strictDerivative_bilinear_diagonal (V := W) (J := JacobiCoordinates L) J b
  let res (c : W) : Q × JacobiCoordinates L := (p c, J c c)
  let B : W →L[ℝ] Q × JacobiCoordinates L := p.prod j
  have hpderiv : HasStrictFDerivAt (fun c : W => p c) p b := by
    change HasStrictFDerivAt (⇑p) p b
    exact ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ) (E := W) (F := Q) p
  have hres : HasStrictFDerivAt res B b := by
    change HasStrictFDerivAt (fun c : W => (p c, J c c)) (p.prod j) b
    exact HasStrictFDerivAt.prodMk (𝕜 := ℝ) (E := W) (F := Q) (G := JacobiCoordinates L)
      (f₁ := fun c : W => p c) (f₁' := p) (f₂ := fun c : W => J c c) (f₂' := j)
      (x := b) hpderiv hj
  have hz {c : W} (hc : c ∈ lieTensors r) : res c = 0 := by
    refine Prod.ext ((hp c).mpr hc.2.2) ?_
    funext a
    exact hc.2.1 _ _ _
  obtain ⟨A, hA, hAx⟩ := bracketChange_strictDerivative b
  let AC := A.comp C.subtypeL
  let u (v : C) : V := (1 : V) + v.val
  have hu : HasStrictFDerivAt u C.subtypeL (0 : C) := by
    have hc := hasStrictFDerivAt_const (𝕜 := ℝ) (1 : V) (0 : C)
    have hd : HasStrictFDerivAt (⇑C.subtypeL) C.subtypeL (0 : C) := C.subtypeL.hasStrictFDerivAt
    have h := HasStrictFDerivAt.add (𝕜 := ℝ) (E := C) (F := V)
      (f := fun _ : C => (1 : V)) (g := ⇑C.subtypeL)
      (f' := 0) (g' := C.subtypeL) (x := (0 : C)) hc hd
    rw [zero_add] at h
    exact h
  have hu0 : u 0 = 1 := add_zero _
  have hunit : ∀ᶠ v in 𝓝 (0 : C), IsUnit (u v) := by
    have hn : {w : V | IsUnit w} ∈ 𝓝 (u 0) := by
      rw [hu0]
      exact Units.isOpen.mem_nhds (show IsUnit (1 : V) from isUnit_one)
    exact hu.hasFDerivAt.continuousAt.preimage_mem_nhds hn
  let f (v : C) := bracketChangeMap b (u v) (Ring.inverse (u v))
  have hf : HasStrictFDerivAt f AC (0 : C) := by
    have hA' : HasStrictFDerivAt (fun w => bracketChangeMap b w (Ring.inverse w)) A (u 0) := by
      rw [hu0]
      exact hA
    exact HasStrictFDerivAt.comp (𝕜 := ℝ) (E := C) (F := V) (G := W)
      (0 : C) (g := fun w => bracketChangeMap b w (Ring.inverse w))
      (g' := A) (f := u) (f' := C.subtypeL) hA' hu
  have hf0 : f 0 = b := by
    ext x y
    simp [f, hu0, bracketChangeMap_apply]
  have hfmem : ∀ᶠ v in 𝓝 (0 : C), ∃ a : L ≃L[ℝ] L,
      a.toContinuousLinearMap ∈ C ∧ f v = bracketChangeMap b a a.symm := by
    filter_upwards [hunit] with v hv
    let a := ContinuousLinearEquiv.unitsEquiv ℝ L hv.unit
    have ha : a.toContinuousLinearMap = (1 : V) + v.val := hv.unit_spec
    have hai : a.symm.toContinuousLinearMap = Ring.inverse ((1 : V) + v.val) := by
      change a.symm.toContinuousLinearMap = Ring.inverse (u v)
      rw [← hv.unit_spec, Ring.inverse_unit]
      rfl
    refine ⟨a, ?_, ?_⟩
    · rw [ha]
      exact C.add_mem (fun _ _ => rfl) v.property
    · change bracketChangeMap b _ _ = bracketChangeMap b a.toContinuousLinearMap a.symm.toContinuousLinearMap
      rw [ha, hai]
  have hfzero : ∀ᶠ v in 𝓝 (0 : C), res (f v) = 0 :=
    hfmem.mono fun _ ⟨a, ha, he⟩ => he.symm ▸ hz (transfer_lieTensor r hb a ha)
  have hker : LinearMap.range AC.toLinearMap = LinearMap.ker B.toLinearMap := by
    refine le_antisymm ?_ ?_
    · have hr0 : HasStrictFDerivAt res B (f (0 : C)) := by
        rw [hf0]
        exact hres
      have hz' : HasStrictFDerivAt (res ∘ f) (B.comp AC) (0 : C) := by
        have hh := HasStrictFDerivAt.comp (𝕜 := ℝ) (E := C) (F := W) (G := Q × JacobiCoordinates L)
          (0 : C) (g := res) (g' := B) (f := f) (f' := AC) hr0 hf
        change HasStrictFDerivAt (fun x : C => res (f x)) (B.comp AC) (0 : C)
        exact hh
      have hconst := hasStrictFDerivAt_const (𝕜 := ℝ) (0 : Q × JacobiCoordinates L) (0 : C)
      have he : (res ∘ f) =ᶠ[𝓝 (0 : C)] (fun _ => (0 : Q × JacobiCoordinates L)) := hfzero
      have hh : B.comp AC = 0 :=
        hz'.hasFDerivAt.unique ((hconst.congr_of_eventuallyEq he.symm).hasFDerivAt)
      rintro _ ⟨u, rfl⟩
      exact DFunLike.congr_fun hh u
    · intro d hd
      have hd' : B d = 0 := hd
      have hc : d ∈ D := (hp d).mp (congrArg Prod.fst hd')
      have hj' : j d = 0 := congrArg Prod.snd hd'
      have hjac (x y z : L) : b x (b y z) - b y (b x z) = b (b x y) z :=
        sub_eq_zero.mp (hb.2.1 x y z)
      have hdjac (x y z : L) : b x (d y z) - d y (b x z) + (d x (b y z) - b y (d x z)) =
          d (b x y) z + b (d x y) z := by
        have hh : jacobiBilinear b d + jacobiBilinear d b = 0 := by
          apply jacobiTensor_zero_of_coordinates
          intro i j k
          exact congrFun hj' (i, j, k)
        have h := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hh x) y) z
        change jacobiBilinear b d x y z + jacobiBilinear d b x y z = 0 at h
        rw [jacobiBilinear_apply, jacobiBilinear_apply] at h
        apply sub_eq_zero.mp
        exact (show _ = _ by abel).trans h
      obtain ⟨u, hu, huc⟩ := infinitesimal_bracket_change b d hB hjac hdjac
      have hcu : u ∈ C := fun i => huc (r i) (hb.2.2 i) (hc i)
      refine ⟨⟨u, hcu⟩, ?_⟩
      ext x y
      exact (hAx u x y).trans (hu x y).symm
  obtain ⟨P, hP⟩ := AC.toLinearMap.ker.exists_isCompl
  let AR := AC.comp P.subtypeL
  have hAR : Function.Injective AR := by
    intro x y hxy
    apply Subtype.ext
    have hx : (x.val - y.val : C) ∈ AC.toLinearMap.ker := by
      change AC (x.val - y.val) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    have hz : (x.val - y.val : C) ∈ AC.toLinearMap.ker ⊓ P := ⟨hx, P.sub_mem x.property y.property⟩
    rw [hP.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hz
    exact hz
  have hR : LinearMap.range AR.toLinearMap = LinearMap.ker B.toLinearMap := by
    rw [← hker]
    rw [show AR.toLinearMap.range = P.map AC.toLinearMap from LinearMap.range_comp _ _ |>.trans (by simp)]
    exact Submodule.map_eq_range_iff.mpr hP.codisjoint.symm
  let g : P → W := f ∘ Subtype.val
  have hg : HasStrictFDerivAt g AR (0 : P) := by
    have hsub : HasStrictFDerivAt (⇑P.subtypeL) P.subtypeL (0 : P) :=
      ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ) (E := P) (F := C) P.subtypeL
    have h_at : HasStrictFDerivAt f AC (P.subtypeL (0 : P)) := by
      rw [map_zero]
      exact hf
    exact HasStrictFDerivAt.comp (𝕜 := ℝ) (E := P) (F := C) (G := W)
      (0 : P) (g := f) (g' := AC) (f := ⇑P.subtypeL) (f' := P.subtypeL) h_at hsub
  have ht : Tendsto (⇑P.subtypeL) (𝓝 (0 : P)) (𝓝 (0 : C)) := by
    rw [← P.subtypeL.map_zero]
    exact P.subtypeL.continuous.continuousAt
  have hn : {v : P | ∃ a : L ≃L[ℝ] L, a.toContinuousLinearMap ∈ C ∧
      g v = bracketChangeMap b a a.symm} ∈ 𝓝 0 := ht.eventually hfmem
  have hpz : ∀ᶠ v in 𝓝 (0 : P), res (g v) = 0 := ht.eventually hfzero
  have hg0 : g 0 = b := hf0
  have hr0 : HasStrictFDerivAt res B (g (0 : P)) := by
    rw [hg0]
    exact hres
  have himage := local_image_of_eq_tangent_ker (E := P) (V := W)
    (W := Q × JacobiCoordinates L) (f := g) (c := res) (p := (0 : P)) (A := AR) (B := B)
    hg hr0 hAR hR hpz _ hn
  rw [hg0] at himage
  refine (Filter.Eventually.filter_mono (nhdsWithin_mono _ (fun c hc => hz hc)) himage).mono ?_
  rintro _ ⟨v, ⟨a, ha, he⟩, rfl⟩
  exact ⟨a, ha, he⟩

private def killDet (b : BracketTensor L) : ℝ :=
  (LinearMap.BilinForm.toMatrix (Module.finBasis ℝ L) (tracePairing b b)).det

private theorem killDet_ne_zero (b : BracketTensor L) :
    killDet b ≠ 0 ↔ (tracePairing b b).Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis ℝ L)).symm

private theorem continuous_killDet : Continuous (killDet (L := L)) := by
  unfold killDet
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [LinearMap.BilinForm.toMatrix_apply]
  let e := Module.finBasis ℝ L
  change Continuous fun b : BracketTensor L => endomorphismTrace (b (e j) * b (e i))
  exact endomorphismTrace.continuous.comp
    (((ContinuousLinearMap.apply ℝ (Endomorphism L) (e j)).continuous).mul
      ((ContinuousLinearMap.apply ℝ (Endomorphism L) (e i)).continuous))

private theorem killDet_bracketChange (b : BracketTensor L) (a : L ≃L[ℝ] L) :
    killDet (bracketChangeMap b a a.symm) = killDet b * (LinearMap.det a.toLinearMap)^2 := by
  let c := bracketChangeMap b a a.symm
  have h (x : L) : (c x).toLinearMap = a.symm.toLinearEquiv.conjAlgEquiv ℝ (b (a x)).toLinearMap := by
    ext y
    rfl
  have ht : tracePairing c c = (tracePairing b b).comp a.toLinearMap a.toLinearMap := by
    ext x y
    change tracePairing c c x y = tracePairing b b (a x) (a y)
    rw [tracePairing_apply, tracePairing_apply, h, h, ← map_mul]
    exact LinearMap.trace_conj' _ _
  unfold killDet
  change (LinearMap.BilinForm.toMatrix _ (tracePairing c c)).det = _
  rw [ht, LinearMap.BilinForm.toMatrix_comp (Module.finBasis ℝ L), Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, ← LinearMap.det_toMatrix (Module.finBasis ℝ L), pow_two]
  ring

private theorem isClosed_lieTensors {ι : Type*} (r : ι → L ≃L[ℝ] L) :
    IsClosed (lieTensors r) := by
  classical
  let W := BracketTensor L
  let eval (x y : L) : W →L[ℝ] L :=
    (ContinuousLinearMap.apply ℝ L y).comp (ContinuousLinearMap.apply ℝ (Endomorphism L) x)
  let J : W →L[ℝ] W →L[ℝ] JacobiCoordinates L := jacobiOperator
  have hJ : Continuous (fun b : W => J b b) := continuous_bilinear_diagonal (V := W) (J := JacobiCoordinates L) J
  have he : lieTensors r =
      (⋂ x, ⋂ y, {b | eval x y b = -eval y x b}) ∩
      {b | J b b = 0} ∩
      (⋂ i, ⋂ x, ⋂ y, {b | r i (eval x y b) = eval (r i x) (r i y) b}) := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, lieTensors]
    constructor
    · rintro ⟨ha, hj, hi⟩
      exact ⟨⟨ha, funext fun a => hj _ _ _⟩, hi⟩
    · rintro ⟨⟨ha, hj⟩, hi⟩
      have hz : jacobiBilinear b b = 0 := jacobiTensor_zero_of_coordinates _ fun i j k =>
        congrFun hj (i,j,k)
      exact ⟨ha, fun x y z => by rw [hz]; rfl, hi⟩
  rw [he]
  exact ((isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (eval x y).continuous (eval y x).continuous.neg).inter
    (isClosed_eq hJ continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ((r i).continuous.comp (eval x y).continuous) (eval (r i x) (r i y)).continuous)

private def fixedDetOrbit {ι : Type*} (r : ι → L ≃L[ℝ] L) (b : BracketTensor L) :
    Set (BracketTensor L) :=
  {c | ∃ a : L ≃L[ℝ] L, a.toContinuousLinearMap ∈ commutingEndomorphisms r ∧
    (LinearMap.det a.toLinearMap)^2 = 1 ∧ c = bracketChangeMap b a a.symm}

private theorem mem_fixedDetOrbit_self {ι : Type*} (r : ι → L ≃L[ℝ] L)
    (b : BracketTensor L) : b ∈ fixedDetOrbit r b :=
  ⟨ContinuousLinearEquiv.refl ℝ L, fun _ _ => rfl, by change (LinearMap.det (LinearMap.id : L →ₗ[ℝ] L))^2 = 1; rw [LinearMap.det_id, one_pow], rfl⟩

set_option maxHeartbeats 1200000 in
private theorem isClosed_fixedDetOrbit {ι : Type*} (r : ι → L ≃L[ℝ] L)
    (b : BracketTensor L) (hb : b ∈ lieTensors r) (hn : (tracePairing b b).Nondegenerate) :
    IsClosed (fixedDetOrbit r b) := by
  let O := fixedDetOrbit r b
  let S := lieTensors r ∩ {c | killDet c = killDet b}
  have hOS : O ⊆ S := by
    rintro c ⟨a, ha, hd, rfl⟩
    exact ⟨transfer_lieTensor r hb a ha, by rw [Set.mem_setOf_eq, killDet_bracketChange, hd, mul_one]⟩
  have hcl := closure_minimal hOS ((isClosed_lieTensors r).inter
    (isClosed_eq continuous_killDet continuous_const))
  rw [← closure_subset_iff_isClosed]
  intro c hc
  obtain ⟨hclie, hcd⟩ := hcl hc
  have hcd' : killDet c = killDet b := hcd
  have hB := (killDet_ne_zero c).mp (hcd' ▸ (killDet_ne_zero b).mpr hn)
  have hloc := Filter.Eventually.filter_mono (nhdsWithin_mono c (fun x hx => (hOS hx).1))
    (lieTensor_local_rigidity r c hclie hB)
  haveI : NeBot (𝓝[O] c) := mem_closure_iff_nhdsWithin_neBot.mp hc
  obtain ⟨d, hdO, a, ha, hda⟩ := ((show ∀ᶠ d in 𝓝[O] c, d ∈ O from self_mem_nhdsWithin).and hloc).exists
  have hdcd := (hOS hdO).2
  obtain ⟨v, hv, hvdet, hdv⟩ := hdO
  change killDet d = killDet b at hdcd
  rw [hda, killDet_bracketChange, hcd'] at hdcd
  have hadet : (LinearMap.det a.toLinearMap)^2 = 1 := by
    apply mul_left_cancel₀ ((killDet_ne_zero b).mpr hn)
    rwa [mul_one]
  have hai : a.symm.toContinuousLinearMap ∈ commutingEndomorphisms r := by
    intro i x
    apply a.injective
    change a (a.symm (r i x)) = a (r i (a.symm x))
    rw [a.apply_symm_apply, show a (r i (a.symm x)) = r i (a (a.symm x)) from ha i _,
      a.apply_symm_apply]
  have hda_inv : (LinearMap.det a.symm.toLinearMap)^2 = 1 := by
    have hm : LinearMap.det a.toLinearMap * LinearMap.det a.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      simp
    have he := congrArg (fun t : ℝ => t ^ 2) hm
    rwa [mul_pow, hadet, one_mul, one_pow] at he
  refine ⟨a.symm.trans v, ?_, ?_, ?_⟩
  · intro i x
    change v (a.symm (r i x)) = r i (v (a.symm x))
    rw [show a.symm (r i x) = r i (a.symm x) from hai i x]
    exact hv i _
  · change (LinearMap.det (v.toLinearMap.comp a.symm.toLinearMap))^2 = 1
    rw [LinearMap.det_comp, mul_pow, hvdet, hda_inv, one_mul]
  · ext x y
    have he := DFunLike.congr_fun (DFunLike.congr_fun (hda.symm.trans hdv) (a.symm x)) (a.symm y)
    change a.symm (c (a (a.symm x)) (a (a.symm y))) =
      v.symm (b (v (a.symm x)) (v (a.symm y))) at he
    rw [a.apply_symm_apply, a.apply_symm_apply] at he
    change c x y = a (v.symm (b (v (a.symm x)) (v (a.symm y))))
    rw [← he, a.apply_symm_apply]

end

universe uBasis

noncomputable section BracketEnergy
open scoped BigOperators
open Filter Set

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

private def bracketEnergy {ι : Type*} [Fintype ι]
    (q : OrthonormalBasis ι ℝ L) (b : BracketTensor L) : ℝ :=
  ∑ i, ∑ j, ‖b (q i) (q j)‖ ^ 2

private theorem energy_linearMap_basis_independent
    {ι κ : Type uBasis} [Fintype ι] [Fintype κ]
    (q : OrthonormalBasis ι ℝ L) (p : OrthonormalBasis κ ℝ L) (a : Endomorphism L) :
    (∑ i, ‖a (q i)‖ ^ 2) = ∑ j, ‖a (p j)‖ ^ 2 := by
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  let k := q
  have h {δ : Type uBasis} [Fintype δ] (o : OrthonormalBasis δ ℝ L) :
      (∑ i, ‖a (o i)‖ ^ 2) = ∑ j, ‖a.adjoint (k j)‖ ^ 2 := by
    calc
      (∑ i, ‖a (o i)‖ ^ 2) =
          ∑ i, ∑ j, ‖inner ℝ (a (o i)) (k j)‖ ^ 2 := by
        exact Finset.sum_congr rfl fun i _ => (k.sum_sq_norm_inner_left (a (o i))).symm
      _ = ∑ j, ∑ i, ‖inner ℝ (o i) (a.adjoint (k j))‖ ^ 2 := by
        simp only [ContinuousLinearMap.adjoint_inner_right]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => o.sum_sq_norm_inner_right _
  exact (h q).trans (h p).symm

private theorem bracketEnergy_basis_independent
    {ι κ : Type uBasis} [Fintype ι] [Fintype κ]
    (q : OrthonormalBasis ι ℝ L) (p : OrthonormalBasis κ ℝ L) (b : BracketTensor L) :
    bracketEnergy q b = bracketEnergy p b := by
  unfold bracketEnergy
  calc
    (∑ i, ∑ j, ‖b (q i) (q j)‖ ^ 2) = ∑ i, ∑ j, ‖b (q i) (p j)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => energy_linearMap_basis_independent q p (b (q i))
    _ = ∑ j, ∑ i, ‖b (q i) (p j)‖ ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, ‖b (p i) (p j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => energy_linearMap_basis_independent q p (b.flip (p j))
    _ = _ := Finset.sum_comm

private theorem continuous_bracketEnergy
    {ι : Type*} [Fintype ι] (q : OrthonormalBasis ι ℝ L) :
    Continuous (bracketEnergy q) := by
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  exact (((ContinuousLinearMap.apply ℝ L (q j)).continuous.comp
    (ContinuousLinearMap.apply ℝ (Endomorphism L) (q i)).continuous).norm).pow 2

private theorem isCompact_bracketEnergy_sublevel
    {ι : Type*} [Fintype ι] (q : OrthonormalBasis ι ℝ L) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {b : BracketTensor L | bracketEnergy q b ≤ R} := by
  let T : BracketTensor L →ₗ[ℝ] (ι × ι → L) :=
    LinearMap.pi fun p => ((ContinuousLinearMap.apply ℝ L (q p.2)).comp
      (ContinuousLinearMap.apply ℝ (Endomorphism L) (q p.1))).toLinearMap
  have hT (b : BracketTensor L) (i j : ι) : T b (i, j) = b (q i) (q j) := rfl
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro b hb
    have hz : ∀ i j, b (q i) (q j) = 0 := fun i j => congrFun (LinearMap.mem_ker.mp hb) (i,j)
    have hx (i : ι) : b (q i) = 0 := by
      have hl : (b (q i)).toLinearMap = 0 := q.toBasis.ext (fun j => hz i j)
      ext y
      exact LinearMap.congr_fun hl y
    have hl : b.toLinearMap = 0 := q.toBasis.ext hx
    ext y z
    exact DFunLike.congr_fun (LinearMap.congr_fun hl y) z
  refine (T.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).isCompact_preimage (isCompact_closedBall 0 (Real.sqrt R))
    |>.of_isClosed_subset (isClosed_le (continuous_bracketEnergy q) continuous_const) ?_
  intro b hb
  change bracketEnergy q b ≤ R at hb
  change T b ∈ Metric.closedBall 0 _
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
  rintro ⟨i, j⟩
  rw [hT]
  apply (Real.le_sqrt (norm_nonneg _) hR).mpr
  exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖b (q i) (q k)‖) (Finset.mem_univ j)).trans
    ((Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖b (q k) (q l)‖)
      (Finset.mem_univ i)).trans hb)

private theorem exists_minimum_bracketEnergy {ι κ : Type*} [Fintype κ]
    (q : OrthonormalBasis κ ℝ L) (r : ι → L ≃L[ℝ] L)
    (b : BracketTensor L) (hb : b ∈ lieTensors r) (hB : (tracePairing b b).Nondegenerate) :
    ∃ c ∈ fixedDetOrbit r b, ∀ d ∈ fixedDetOrbit r b, bracketEnergy q c ≤ bracketEnergy q d := by
  let O := fixedDetOrbit r b
  let S := {c : BracketTensor L | bracketEnergy q c ≤ bracketEnergy q b}
  have hbO : b ∈ O := mem_fixedDetOrbit_self r b
  have hS : IsCompact S :=
    isCompact_bracketEnergy_sublevel q (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hOS : IsCompact (S ∩ O) := hS.inter_right (isClosed_fixedDetOrbit r b hb hB)
  obtain ⟨c, hc, hmin⟩ := hOS.exists_isMinOn ⟨b, (by change bracketEnergy q b ≤ bracketEnergy q b; exact le_rfl), hbO⟩ (continuous_bracketEnergy q).continuousOn
  refine ⟨c, hc.2, fun d hd => ?_⟩
  by_cases h : d ∈ S
  · exact hmin ⟨h, hd⟩
  · exact hc.1.trans (le_of_not_ge h)



private theorem bracketEnergy_firstVariation {ι : Type*} [Fintype ι]
    (q : OrthonormalBasis ι ℝ L) (c : BracketTensor L) :
    ∃ ℓ : Endomorphism L →L[ℝ] ℝ,
      HasStrictFDerivAt (fun u => bracketEnergy q (bracketChangeMap c u (Ring.inverse u))) ℓ 1 ∧
      ∀ u, ℓ u = ∑ i, ∑ j, 2 * inner ℝ (c (q i) (q j))
        (c (u (q i)) (q j) + c (q i) (u (q j)) - u (c (q i) (q j))) := by
  obtain ⟨A, hA, hAx⟩ := bracketChange_strictDerivative c
  let ev (i j : ι) : BracketTensor L →L[ℝ] L :=
    (ContinuousLinearMap.apply ℝ L (q j)).comp
      (ContinuousLinearMap.apply ℝ (Endomorphism L) (q i))
  let f (u : Endomorphism L) := bracketChangeMap c u (Ring.inverse u)
  have hf1 : f 1 = c := by
    ext x y
    simp [f, bracketChangeMap_apply]
  let D (i j : ι) := (2 : ℝ) • (innerSL ℝ (c (q i) (q j))).comp ((ev i j).comp A)
  refine ⟨∑ i, ∑ j, D i j, ?_, ?_⟩
  · have hd (i j : ι) : HasStrictFDerivAt (fun u => ‖ev i j (f u)‖ ^ 2) (D i j) 1 := by
      have hev : HasStrictFDerivAt (⇑(ev i j)) (ev i j) (f 1) := (ev i j).hasStrictFDerivAt
      have hh : HasStrictFDerivAt (fun u => ev i j (f u)) ((ev i j).comp A) (1 : Endomorphism L) :=
        HasStrictFDerivAt.comp (𝕜 := ℝ) (E := Endomorphism L) (F := BracketTensor L) (G := L)
          (1 : Endomorphism L) (g := ⇑(ev i j)) (g' := ev i j) (f := f) (f' := A) hev hA
      have hn := (hasStrictFDerivAt_norm_sq (ev i j (f 1))).comp 1 hh
      rw [hf1] at hn
      have he : ((2 : ℕ) • innerSL ℝ (ev i j c)).comp ((ev i j).comp A) = D i j := by
        apply ContinuousLinearMap.ext
        intro u
        simp only [D, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
          two_nsmul, two_smul, ContinuousLinearMap.add_apply]
        <;> rfl
      rw [← he]
      exact hn
    exact HasStrictFDerivAt.fun_sum fun i _ => HasStrictFDerivAt.fun_sum fun j _ => hd i j
  · intro u
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change 2 * inner ℝ (c (q i) (q j)) (A u (q i) (q j)) = _
    rw [hAx]


private theorem bracketEnergy_firstVariation_invariant
    {ι : Type uBasis} [Fintype ι] (q : OrthonormalBasis ι ℝ L) (c : BracketTensor L)
    (a : L ≃L[ℝ] L) (ha : ∀ x y, a (c x y) = c (a x) (a y))
    (hi : ∀ x y, inner ℝ (a x) (a y) = inner ℝ x y)
    (ℓ : Endomorphism L →L[ℝ] ℝ)
    (hℓ : HasStrictFDerivAt (fun u => bracketEnergy q (bracketChangeMap c u (Ring.inverse u))) ℓ 1)
    (u : Endomorphism L) :
    ℓ (a.toContinuousLinearMap * u * a.symm.toContinuousLinearMap) = ℓ u := by
  let s : L ≃ₗᵢ[ℝ] L :=
    { a.toLinearEquiv with norm_map' := fun x =>
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          exact hi x x) }
  let p := q.map s
  have hp (i : ι) : p i = a (q i) := rfl
  obtain ⟨ℓq, hq, hqx⟩ := bracketEnergy_firstVariation q c
  obtain ⟨ℓp, hpd, hpx⟩ := bracketEnergy_firstVariation p c
  have hqp : (fun u => bracketEnergy q (bracketChangeMap c u (Ring.inverse u))) =
      (fun u => bracketEnergy p (bracketChangeMap c u (Ring.inverse u))) :=
    funext fun u => bracketEnergy_basis_independent q p _
  have hqℓ : ℓq = ℓ := hq.hasFDerivAt.unique hℓ.hasFDerivAt
  have hpℓ : ℓp = ℓ := hpd.hasFDerivAt.unique (hqp ▸ hℓ).hasFDerivAt
  rw [(congrArg (fun f : Endomorphism L →L[ℝ] ℝ => f (a.toContinuousLinearMap * u * a.symm.toContinuousLinearMap)) hpℓ).symm.trans (hpx _),
    (congrArg (fun f : Endomorphism L →L[ℝ] ℝ => f u) hqℓ).symm.trans (hqx _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let u' := a.toContinuousLinearMap * u * a.symm.toContinuousLinearMap
  change 2 * inner ℝ (c (p i) (p j))
    (c (u' (p i)) (p j) + c (p i) (u' (p j)) - u' (c (p i) (p j))) = _
  have hx (x : L) : u' (a x) = a (u x) := by
    change a (u (a.symm (a x))) = _
    rw [a.symm_apply_apply]
  rw [hp, hp, hx, hx, ← ha, hx, ← ha, ← ha, ← map_add, ← map_sub, hi]


open MeasureTheory in
private theorem invariant_functional_zero_of_commuting
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] (r : K →* (Endomorphism L)ˣ)
    (hr : Continuous fun k : K => (r k).val)
    (ℓ : Endomorphism L →L[ℝ] ℝ)
    (hconj : ∀ (k : K) (u : Endomorphism L), ℓ ((r k).val * u * (r k⁻¹).val) = ℓ u)
    (hstar : ∀ k : K, star (r k).val = (r k⁻¹).val)
    (hz : ∀ u : Endomorphism L, endomorphismTrace u = 0 → IsSelfAdjoint u →
      (∀ k : K, Commute (r k).val u) → ℓ u = 0)
    (u : Endomorphism L) (hu : endomorphismTrace u = 0) (hs : IsSelfAdjoint u) :
    ℓ u = 0 := by
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let P : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure P
  let f (k : K) := (r k).val * u * (r k⁻¹).val
  have hf : Continuous f := (hr.mul continuous_const).mul (hr.comp continuous_inv)
  have hfi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v := ∫ k, f k ∂μ
  have ht (k : K) : endomorphismTrace (f k) = endomorphismTrace u := by
    change LinearMap.trace ℝ L ((r k).val.toLinearMap * u.toLinearMap *
      (r k⁻¹).val.toLinearMap) = _
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← ContinuousLinearMap.toLinearMap_mul,
      ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
    simp [endomorphismTrace]
  have hv : endomorphismTrace v = 0 := by
    rw [← endomorphismTrace.integral_comp_comm hfi]
    simp only [ht, hu, integral_zero]
  have hfs (k : K) : star (f k) = f k := by
    simp only [f, star_mul, hstar, inv_inv, hs.star_eq, mul_assoc]
  have hvs : IsSelfAdjoint v := by
    let S : Endomorphism L →L[ℝ] Endomorphism L :=
      ⟨{ toFun := star
         map_add' := star_add
         map_smul' := fun t w => by rw [star_smul, star_trivial]; rfl },
        ContinuousLinearMap.adjoint.continuous⟩
    change S (∫ k, f k ∂μ) = v
    rw [← S.integral_comp_comm hfi]
    exact congrArg (fun g : K → Endomorphism L => ∫ k, g k ∂μ) (funext hfs)
  have hvcomm (k : K) : Commute (r k).val v := by
    let C := ContinuousLinearMap.mulLeftRight ℝ (Endomorphism L) (r k).val (r k⁻¹).val
    have he : C v = v := by
      rw [← C.integral_comp_comm hfi]
      calc
        (∫ d, C (f d) ∂μ) = ∫ d, f (k * d) ∂μ := by
          congr 1
          funext d
          change (r k).val * f d * (r k⁻¹).val = _
          simp only [f, mul_inv_rev, map_mul, Units.val_mul, mul_assoc]
        _ = v := integral_mul_left_eq_self f k
    change (r k).val * v * (r k⁻¹).val = v at he
    have h := congrArg (· * (r k).val) he
    rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_one] at h
    exact h
  have hℓ : ℓ v = ℓ u := by
    rw [← ℓ.integral_comp_comm hfi]
    have hμ : μ Set.univ = 1 := Measure.haarMeasure_self (K₀ := P)
    simp only [f, hconj, integral_const, Measure.real, hμ, ENNReal.toReal_one, one_smul]
  rw [← hℓ]
  exact hz v hv hvs hvcomm


open scoped Matrix.Norms.L2Operator in
private theorem det_exp_of_symmetric (u : Endomorphism L) (hu : u.toLinearMap.IsSymmetric) :
    LinearMap.det (NormedSpace.exp u).toLinearMap = Real.exp (endomorphismTrace u) := by
  classical
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  letI : NormedAlgebra ℚ (Endomorphism L) := NormedAlgebra.restrictScalars ℚ ℝ _
  let n := Module.finrank ℝ L
  let q := (hu.eigenvectorBasis (rfl : Module.finrank ℝ L = n)).toBasis
  let T : Endomorphism L →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.toMatrixAlgEquiv q).toAlgHom.comp
      { toFun := ContinuousLinearMap.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
  have hT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hdiag : T u = Matrix.diagonal (hu.eigenvalues (rfl : Module.finrank ℝ L = n)) := by
    change LinearMap.toMatrix q q u.toLinearMap = _
    simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Function.id_comp] using
      hu.toMatrix_eigenvectorBasis (rfl : Module.finrank ℝ L = n)
  rw [← LinearMap.det_toMatrix q]
  change (T (NormedSpace.exp u)).det = Real.exp (LinearMap.trace ℝ L u.toLinearMap)
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [NormedSpace.map_exp T hT, hdiag, Matrix.exp_diagonal, Matrix.det_diagonal,
    LinearMap.trace_eq_matrix_trace ℝ q]
  change _ = Real.exp (Matrix.trace (T u))
  rw [hdiag, Matrix.trace_diagonal, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

private theorem fixedDetOrbit_closedUnder_change {ι : Type*} (r : ι → L ≃L[ℝ] L)
    {b c : BracketTensor L} (hc : c ∈ fixedDetOrbit r b)
    (a : L ≃L[ℝ] L) (ha : a.toContinuousLinearMap ∈ commutingEndomorphisms r)
    (hd : (LinearMap.det a.toLinearMap)^2 = 1) :
    bracketChangeMap c a a.symm ∈ fixedDetOrbit r b := by
  obtain ⟨v, hv, hvd, rfl⟩ := hc
  refine ⟨a.trans v, ?_, ?_, ?_⟩
  · intro i x
    change v (a (r i x)) = r i (v (a x))
    rw [show a (r i x) = r i (a x) from ha i x]
    exact hv i _
  · change (LinearMap.det (v.toLinearMap.comp a.toLinearMap))^2 = 1
    rw [LinearMap.det_comp, mul_pow, hvd, hd, one_mul]
  · ext x y
    rfl

private theorem bracketEnergy_firstVariation_zero {ι κ : Type*} [Fintype κ]
    (q : OrthonormalBasis κ ℝ L) (r : ι → L ≃L[ℝ] L) {b c : BracketTensor L}
    (hc : c ∈ fixedDetOrbit r b)
    (hmin : ∀ d ∈ fixedDetOrbit r b, bracketEnergy q c ≤ bracketEnergy q d)
    {ℓ : Endomorphism L →L[ℝ] ℝ}
    (hℓ : HasStrictFDerivAt (fun u => bracketEnergy q (bracketChangeMap c u (Ring.inverse u))) ℓ 1)
    {u : Endomorphism L} (hu : u ∈ commutingEndomorphisms r)
    (hs : u.toLinearMap.IsSymmetric) (ht : endomorphismTrace u = 0) :
    ℓ u = 0 := by
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  letI : NormedAlgebra ℚ (Endomorphism L) := NormedAlgebra.restrictScalars ℚ ℝ _
  let f (t : ℝ) : Endomorphism L := NormedSpace.exp (t • u)
  have hf0 : f 0 = 1 := by simp [f]
  have hf : HasDerivAt f u 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const u (0 : ℝ)
  let F (t : ℝ) := bracketEnergy q (bracketChangeMap c (f t) (Ring.inverse (f t)))
  have hF : HasDerivAt F (ℓ u) 0 := by
    have hbase := hℓ.hasFDerivAt
    rw [← hf0] at hbase
    exact hbase.comp_hasDerivAt (0 : ℝ) hf
  have hloc : IsLocalMin F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have hF0 : F 0 = bracketEnergy q c := by
      simp only [F, hf0, Ring.inverse_one]
      rfl
    rw [hF0]
    obtain ⟨v, hv⟩ := NormedSpace.isUnit_exp (t • u)
    let a := ContinuousLinearEquiv.unitsEquiv ℝ L v
    have ha : a.toContinuousLinearMap = f t := hv
    have hai : a.symm.toContinuousLinearMap = Ring.inverse (f t) := by
      change (↑v⁻¹ : Endomorphism L) = Ring.inverse (f t)
      have hv' : (v : Endomorphism L) = f t := hv
      rw [← hv', Ring.inverse_unit]
    apply hmin
    change bracketChangeMap c (f t) (Ring.inverse (f t)) ∈ fixedDetOrbit r b
    have hmap : bracketChangeMap c (f t) (Ring.inverse (f t)) =
        bracketChangeMap c a.toContinuousLinearMap a.symm.toContinuousLinearMap := by
      exact congrArg₂ (bracketChangeMap c) ha.symm hai.symm
    rw [hmap]
    apply fixedDetOrbit_closedUnder_change r hc a
    · rw [ha]
      intro i x
      have hcomm : Commute (r i).toContinuousLinearMap u := by
        ext y
        exact (hu i y).symm
      exact (DFunLike.congr_fun (hcomm.smul_right t).exp_right.eq x).symm
    · change (LinearMap.det a.toContinuousLinearMap.toLinearMap)^2 = 1
      rw [ha, show f t = NormedSpace.exp (t • u) from rfl,
        det_exp_of_symmetric _ (hs.smul (c := t) (by simp)), map_smul, ht, smul_zero, Real.exp_zero, one_pow]
  exact hloc.hasDerivAt_eq_zero hF

open scoped BigOperators in
private theorem positive_eigenvalues_eq_one_of_weighted_sum
    {ι : Type*} [Fintype ι] (w eigen : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (heigen : ∀ i, 0 < eigen i)
    (hs : ∑ i, w i * eigen i = ∑ i, w i)
    (hlog : ∑ i, w i * Real.log (eigen i) = 0) :
    ∀ i, 0 < w i → eigen i = 1 := by
  classical
  let f (i : ι) := w i * (eigen i - 1 - Real.log (eigen i))
  have hf (i : ι) : 0 ≤ f i :=
    mul_nonneg (hw i) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (heigen i)))
  have hsum : ∑ i, f i = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, mul_one, hs, sub_self, hlog]
  intro i hi
  by_contra hne
  have hp : 0 < f i :=
    mul_pos hi (sub_pos.mpr (Real.log_lt_sub_one_of_pos (heigen i) hne))
  have hle : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  rw [hsum] at hle
  exact (not_lt_of_ge hle) hp


open scoped BigOperators in
private theorem preserves_bracket_of_nonzero_coefficients
    {L ι : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [Fintype ι]
    (q : OrthonormalBasis ι ℝ L) (c : BracketTensor L)
    (P : Endomorphism L) (eig : ι → ℝ)
    (heig : ∀ i, P (q i) = eig i • q i)
    (hP : P.toLinearMap.IsSymmetric)
    (h : ∀ i j k, inner ℝ (q k) (c (q i) (q j)) ≠ 0 → eig k = eig i * eig j) :
    ∀ x y, P (c x y) = c (P x) (P y) := by
  have hPq (i j : ι) : P (c (q i) (q j)) = c (P (q i)) (P (q j)) := by
    apply q.repr.injective
    ext k
    rw [q.repr_apply_apply, q.repr_apply_apply]
    have hs : inner ℝ (q k) (P (c (q i) (q j))) = inner ℝ (P (q k)) (c (q i) (q j)) :=
      (hP (q k) (c (q i) (q j))).symm
    simp only [hs, heig, map_smul, ContinuousLinearMap.smul_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    rw [mul_comm (eig j) (eig i)]
    by_cases hz : inner ℝ (q k) (c (q i) (q j)) = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [h i j k hz]
  intro x y
  have hh :
      P (c (∑ i, q.toBasis.coord i x • q i) (∑ j, q.toBasis.coord j y • q j)) =
      c (P (∑ i, q.toBasis.coord i x • q i)) (P (∑ j, q.toBasis.coord j y • q j)) := by
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, Finset.smul_sum, hPq]
  change P (c (∑ i, q.toBasis.repr x i • q.toBasis i)
      (∑ j, q.toBasis.repr y j • q.toBasis j)) =
    c (P (∑ i, q.toBasis.repr x i • q.toBasis i))
      (P (∑ j, q.toBasis.repr y j • q.toBasis j)) at hh
  rwa [q.toBasis.sum_repr, q.toBasis.sum_repr] at hh

private theorem inner_diagonal_on_basis {ι : Type*} [Fintype ι]
    (q : OrthonormalBasis ι ℝ L) (P : Endomorphism L) (eig : ι → ℝ)
    (hP : ∀ i, P (q i) = eig i • q i) (i : ι) (x : L) :
    inner ℝ (q i) (P x) = eig i * inner ℝ (q i) x := by
  classical
  let l := innerSL ℝ (q i)
  have h : (l.comp P).toLinearMap = (eig i • l).toLinearMap := by
    apply q.toBasis.ext
    intro j
    change inner ℝ (q i) (P (q j)) = eig i * inner ℝ (q i) (q j)
    rw [hP, real_inner_smul_right, orthonormal_iff_ite.mp q.orthonormal]
    split <;> simp_all
  exact LinearMap.congr_fun h x

private theorem adjoint_preserves_bracket_of_stationary
    (c : BracketTensor L)
    (hdet : ∀ a : bracketAutomorphisms c, (LinearMap.det a.val.val.toLinearMap)^2 = 1)
    (hstat : ∀ {κ : Type} [Fintype κ] (q : OrthonormalBasis κ ℝ L)
      (ℓ : Endomorphism L →L[ℝ] ℝ),
      HasStrictFDerivAt (fun u => bracketEnergy q (bracketChangeMap c u (Ring.inverse u))) ℓ 1 →
      ∀ u : Endomorphism L, endomorphismTrace u = 0 → IsSelfAdjoint u → ℓ u = 0) :
    ∀ a : bracketAutomorphisms c, star a.val ∈ bracketAutomorphisms c := by
  classical
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  intro a
  let A : Endomorphism L := a.val.val
  let P := A.adjoint * A
  have hP : P.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.star_mul_self A)
  let n := Module.finrank ℝ L
  let q := hP.eigenvectorBasis (rfl : Module.finrank ℝ L = n)
  let eig := hP.eigenvalues (rfl : Module.finrank ℝ L = n)
  have hp (i : Fin n) : P (q i) = eig i • q i := hP.apply_eigenvectorBasis rfl i
  have hAinner (i : Fin n) (x : L) :
      inner ℝ (A (q i)) (A x) = eig i * inner ℝ (q i) x := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_diagonal_on_basis q P eig hp i x
  have hpos (i : Fin n) : 0 < eig i := by
    have hi : inner ℝ (q i) (q i) = 1 := by
      rw [real_inner_self_eq_norm_sq, q.orthonormal.norm_eq_one i, one_pow]
    have he := hAinner i (q i)
    rw [hi, mul_one, real_inner_self_eq_norm_sq] at he
    rw [← he]
    apply sq_pos_of_ne_zero
    apply norm_ne_zero_iff.mpr
    intro h
    have hAi : Function.Injective A := (ContinuousLinearEquiv.unitsEquiv ℝ L a.val).injective
    exact q.orthonormal.ne_zero i (hAi (h.trans A.map_zero.symm))
  have hprod : ∏ i, eig i = 1 := by
    have hpdet : LinearMap.det P.toLinearMap = ∏ i, eig i :=
      hP.det_eq_prod_eigenvalues (rfl : Module.finrank ℝ L = n)
    rw [← hpdet]
    change LinearMap.det (A.adjoint.toLinearMap * A.toLinearMap) = 1
    have ha : LinearMap.det A.adjoint.toLinearMap = LinearMap.det A.toLinearMap := by
      rw [← LinearMap.det_toMatrix q.toBasis, ← LinearMap.det_toMatrix q.toBasis A.toLinearMap,
        ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint,
        Matrix.det_conjTranspose, star_trivial]
    change LinearMap.det (A.adjoint.toLinearMap.comp A.toLinearMap) = 1
    rw [LinearMap.det_comp, ha, ← pow_two]
    exact hdet a
  let μ (i : Fin n) := Real.log (eig i)
  let H : Endomorphism L := (q.toBasis.constr ℝ (fun i => μ i • q i)).toContinuousLinearMap
  have hH (i : Fin n) : H (q i) = μ i • q i := q.toBasis.constr_basis ℝ _ i
  have hHi := inner_diagonal_on_basis q H μ hH
  have hHs : IsSelfAdjoint H := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change inner ℝ (H x) y = inner ℝ x (H y)
    rw [← q.sum_inner_mul_inner (H x) y, ← q.sum_inner_mul_inner x (H y)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (q i) (H x), real_inner_comm (q i) x, hHi, hHi]
    ring
  have hHt : endomorphismTrace H = 0 := by
    change LinearMap.trace ℝ L H.toLinearMap = 0
    rw [LinearMap.trace_eq_matrix_trace ℝ q.toBasis]
    change (∑ i, LinearMap.toMatrix q.toBasis q.toBasis H.toLinearMap i i) = 0
    have hdiag (i : Fin n) : LinearMap.toMatrix q.toBasis q.toBasis H.toLinearMap i i = μ i := by
      rw [LinearMap.toMatrix_apply]
      change q.toBasis.repr (H (q i)) i = μ i
      simp [hH, Finsupp.smul_apply, Module.Basis.repr_self]
    simp only [hdiag, μ]
    rw [← Real.log_prod (fun i _ => (hpos i).ne'), hprod, Real.log_one]
  let w (i j k : Fin n) := (inner ℝ (q k) (c (q i) (q j))) ^ 2
  let rat (i j k : Fin n) := eig k / (eig i * eig j)
  let s (i : Fin n) := Real.sqrt (eig i)
  have hs0 (i : Fin n) : s i ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
  have hsq (i : Fin n) : s i ^ 2 = eig i := Real.sq_sqrt (hpos i).le
  let v (i : Fin n) : L := (s i)⁻¹ • A (q i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, real_inner_smul_left, real_inner_smul_right, hAinner,
      orthonormal_iff_ite.mp q.orthonormal]
    split
    · subst j
      rw [← hsq]
      field_simp [hs0]
    · ring
  let p := OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hpv (i : Fin n) : p i = v i := congrFun (OrthonormalBasis.coe_mk _ _) i
  have hwq (i j : Fin n) : ‖c (q i) (q j)‖ ^ 2 = ∑ k, w i j k := by
    rw [← q.sum_sq_norm_inner_right (c (q i) (q j))]
    simp only [w, Real.norm_eq_abs, sq_abs]
    <;> rfl
  have hwp (i j : Fin n) : ‖c (p i) (p j)‖ ^ 2 = ∑ k, w i j k * rat i j k := by
    rw [← p.sum_sq_norm_inner_right (c (p i) (p j))]
    apply Finset.sum_congr rfl
    intro k _
    have ha (x y : L) : c (A x) (A y) = A (c x y) := (a.property x y).symm
    simp only [hpv, v, map_smul, ContinuousLinearMap.smul_apply, ha,
      real_inner_smul_left, real_inner_smul_right, hAinner, Real.norm_eq_abs, sq_abs, w, rat]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, hsq, hsq, hsq]
    field_simp [(hpos i).ne', (hpos j).ne', (hpos k).ne']
    <;> ring
  have hsum : (∑ i, ∑ j, ∑ k, w i j k * rat i j k) = ∑ i, ∑ j, ∑ k, w i j k := by
    have h := bracketEnergy_basis_independent p q c
    simpa only [bracketEnergy, hwp, hwq] using h
  obtain ⟨ℓ, hℓ, hℓx⟩ := bracketEnergy_firstVariation q c
  have hzero := hstat q ℓ hℓ H hHt hHs
  have hlog : (∑ i, ∑ j, ∑ k, w i j k * Real.log (rat i j k)) = 0 := by
    have he (i j k : Fin n) : Real.log (rat i j k) = μ k - (μ i + μ j) := by
      dsimp [rat, μ]
      rw [Real.log_div (hpos k).ne' (mul_ne_zero (hpos i).ne' (hpos j).ne'),
        Real.log_mul (hpos i).ne' (hpos j).ne']
    have hder (i j : Fin n) :
        2 * inner ℝ (c (q i) (q j))
          (c (H (q i)) (q j) + c (q i) (H (q j)) - H (c (q i) (q j))) =
          -2 * ∑ k, w i j k * Real.log (rat i j k) := by
      rw [← q.sum_inner_mul_inner]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hH, map_smul, ContinuousLinearMap.smul_apply, inner_add_right,
        inner_sub_right, real_inner_smul_right, hHi, he, w,
        real_inner_comm (c (q i) (q j)) (q k)]
      ring
    rw [hℓx] at hzero
    simp only [hder, ← Finset.mul_sum] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  let W (a : Fin n × Fin n × Fin n) := w a.1 a.2.1 a.2.2
  let R (a : Fin n × Fin n × Fin n) := rat a.1 a.2.1 a.2.2
  have hratio := positive_eigenvalues_eq_one_of_weighted_sum W R
    (fun _ => sq_nonneg _) (fun a => div_pos (hpos _) (mul_pos (hpos _) (hpos _)))
    (by simpa only [W, R, Fintype.sum_prod_type] using hsum)
    (by simpa only [W, R, Fintype.sum_prod_type] using hlog)
  have hpres := preserves_bracket_of_nonzero_coefficients q c P eig hp hP (fun i j k h => by
    have he : eig k / (eig i * eig j) = 1 :=
      hratio (i,j,k) (sq_pos_of_ne_zero h)
    exact (div_eq_one_iff_eq (mul_ne_zero (hpos i).ne' (hpos j).ne')).mp he)
  let b : bracketAutomorphisms c := ⟨star a.val * a.val, hpres⟩
  have hb : (b * a⁻¹).val = star a.val := by
    change star a.val * a.val * a.val⁻¹ = star a.val
    rw [mul_assoc, mul_inv_cancel, mul_one]
  exact hb ▸ (b * a⁻¹).property

end BracketEnergy

end CartanMetricHelpers



section BracketTransport

variable {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

private noncomputable def transportBracket (e : L ≃L[ℝ] M) (br : L →L[ℝ] L →L[ℝ] L) :
    M →L[ℝ] M →L[ℝ] M :=
  (e.arrowCongr e).toContinuousLinearMap.comp (br.comp e.symm.toContinuousLinearMap)

private noncomputable def transportUnit (e : L ≃L[ℝ] M) : (L →L[ℝ] L)ˣ ≃* (M →L[ℝ] M)ˣ :=
  Units.mapEquiv e.conjContinuousAlgEquiv.toMulEquiv

private theorem transportUnit_apply (e : L ≃L[ℝ] M) (u : (L →L[ℝ] L)ˣ) (x : M) :
    (transportUnit e u : M →L[ℝ] M) x = e ((u : L →L[ℝ] L) (e.symm x)) := rfl

private theorem continuous_transportUnit (e : L ≃L[ℝ] M) :
    Continuous (transportUnit e) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (e.arrowCongr e).continuous.comp Units.continuous_val
  · exact (e.arrowCongr e).continuous.comp (Units.continuous_val.comp continuous_inv)

private theorem transportUnit_symm (e : L ≃L[ℝ] M) :
    (transportUnit e).symm = transportUnit e.symm := by
  ext u x
  rfl

private theorem transportUnit_mem (e : L ≃L[ℝ] M) (br : L →L[ℝ] L →L[ℝ] L)
    (u : (L →L[ℝ] L)ˣ) :
    transportUnit e u ∈ bracketAutomorphisms (transportBracket e br) ↔
      u ∈ bracketAutomorphisms br := by
  change (∀ x y : M, (transportUnit e u : M →L[ℝ] M) (e (br (e.symm x) (e.symm y))) =
      e (br (e.symm ((transportUnit e u : M →L[ℝ] M) x))
        (e.symm ((transportUnit e u : M →L[ℝ] M) y)))) ↔
    (∀ x y : L, (u : L →L[ℝ] L) (br x y) = br ((u : L →L[ℝ] L) x) ((u : L →L[ℝ] L) y))
  simp only [transportUnit_apply, e.symm_apply_apply, e.injective.eq_iff]
  exact ⟨fun h x y => by simpa only [e.symm_apply_apply] using h (e x) (e y),
    fun h x y => h (e.symm x) (e.symm y)⟩

private noncomputable def transportAutomorphism (e : L ≃L[ℝ] M) (br : L →L[ℝ] L →L[ℝ] L) :
    bracketAutomorphisms br ≃* bracketAutomorphisms (transportBracket e br) where
  toFun u := ⟨transportUnit e u.val, (transportUnit_mem e br u.val).mpr u.property⟩
  invFun u := ⟨(transportUnit e).symm u.val,
    (transportUnit_mem e br ((transportUnit e).symm u.val)).mp
      (by rw [MulEquiv.apply_symm_apply]; exact u.property)⟩
  left_inv u := Subtype.ext ((transportUnit e).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((transportUnit e).apply_symm_apply u.val)
  map_mul' u v := Subtype.ext (map_mul (transportUnit e) u.val v.val)

private theorem continuous_transportAutomorphism (e : L ≃L[ℝ] M)
    (br : L →L[ℝ] L →L[ℝ] L) : Continuous (transportAutomorphism e br) :=
  ((continuous_transportUnit e).comp continuous_subtype_val).subtype_mk _

private theorem continuous_transportAutomorphism_symm (e : L ≃L[ℝ] M)
    (br : L →L[ℝ] L →L[ℝ] L) : Continuous (transportAutomorphism e br).symm := by
  have h : Continuous ((transportUnit e).symm :
      (M →L[ℝ] M)ˣ → (L →L[ℝ] L)ˣ) := by
    rw [transportUnit_symm]
    exact continuous_transportUnit e.symm
  exact (h.comp continuous_subtype_val).subtype_mk _

private theorem transportAutomorphism_mem_component (e : L ≃L[ℝ] M)
    (br : L →L[ℝ] L →L[ℝ] L) (u : bracketAutomorphisms br) :
    transportAutomorphism e br u ∈ Subgroup.connectedComponentOfOne _ ↔
      u ∈ Subgroup.connectedComponentOfOne _ := by
  constructor
  · intro h
    change u ∈ connectedComponent 1
    have hh := (continuous_transportAutomorphism_symm e br).image_connectedComponent_subset
      (a := (1 : bracketAutomorphisms (transportBracket e br)))
    simpa only [map_one, MulEquiv.symm_apply_apply] using hh ⟨_, h, rfl⟩
  · intro h
    change transportAutomorphism e br u ∈ connectedComponent 1
    have hh := (continuous_transportAutomorphism e br).image_connectedComponent_subset
      (a := (1 : bracketAutomorphisms br))
    simpa only [map_one] using hh ⟨_, h, rfl⟩

private noncomputable def transportAutomorphismComponent (e : L ≃L[ℝ] M)
    (br : L →L[ℝ] L →L[ℝ] L) :
    Subgroup.connectedComponentOfOne (bracketAutomorphisms br) ≃*
      Subgroup.connectedComponentOfOne (bracketAutomorphisms (transportBracket e br)) where
  toFun u := ⟨transportAutomorphism e br u.val,
    (transportAutomorphism_mem_component e br u.val).mpr u.property⟩
  invFun u := ⟨(transportAutomorphism e br).symm u.val,
    (transportAutomorphism_mem_component e br ((transportAutomorphism e br).symm u.val)).mp
      (by rw [MulEquiv.apply_symm_apply]; exact u.property)⟩
  left_inv u := Subtype.ext ((transportAutomorphism e br).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((transportAutomorphism e br).apply_symm_apply u.val)
  map_mul' u v := Subtype.ext (map_mul (transportAutomorphism e br) u.val v.val)

private theorem continuous_transportAutomorphismComponent (e : L ≃L[ℝ] M)
    (br : L →L[ℝ] L →L[ℝ] L) : Continuous (transportAutomorphismComponent e br) :=
  ((continuous_transportAutomorphism e br).comp continuous_subtype_val).subtype_mk _

private theorem continuous_transportAutomorphismComponent_symm (e : L ≃L[ℝ] M)
    (br : L →L[ℝ] L →L[ℝ] L) : Continuous (transportAutomorphismComponent e br).symm :=
  ((continuous_transportAutomorphism_symm e br).comp continuous_subtype_val).subtype_mk _

end BracketTransport


open scoped BigOperators in
private theorem exists_bracket_automorphism_realPowers
    {L ι : Type*} [Fintype ι] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (br : L →L[ℝ] (L →L[ℝ] L))
    (a : bracketAutomorphisms br) (b : Module.Basis ι ℝ L) (eigen : ι → ℝ)
    (hpos : ∀ i, 0 < eigen i) (heig : ∀ i, (a.val : L →L[ℝ] L) (b i) = eigen i • b i) :
    ∃ p : ℝ → bracketAutomorphisms br, Continuous p ∧
      p 0 = 1 ∧ p 1 = a ∧ (∀ t s, p (t + s) = p t * p s) ∧
      (∀ t u, Commute u a → Commute u (p t)) ∧
      (∀ t i, ((p t).val : L →L[ℝ] L) (b i) = eigen i ^ t • b i) := by
  classical
  let A (t : ℝ) : L →L[ℝ] L :=
    ∑ i, (eigen i ^ t) • ((b.coord i).toContinuousLinearMap.smulRight (b i))
  have hAc (t : ℝ) (x : L) (i : ι) :
      b.coord i (A t x) = eigen i ^ t * b.coord i x := by
    simp [A, ContinuousLinearMap.sum_apply, b.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, mul_comm, mul_left_comm]
  have hcoord (x y : L) (h : ∀ i, b.coord i x = b.coord i y) : x = y :=
    b.repr.injective (Finsupp.ext h)
  have hAb (t : ℝ) (i : ι) : A t (b i) = eigen i ^ t • b i := by
    apply hcoord
    intro j
    rw [hAc, map_smul, smul_eq_mul]
    by_cases h : i = j
    · subst j
      rfl
    · simp [b.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, h]
  have hA0 : A 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply hcoord
    intro i
    simp only [hAc, Real.rpow_zero, one_mul, ContinuousLinearMap.one_apply]
  have hA1 : A 1 = (a.val : L →L[ℝ] L) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change A 1 (b i) = (a.val : L →L[ℝ] L) (b i)
    rw [hAb, Real.rpow_one]
    exact (heig i).symm
  have hAm (t s : ℝ) : A (t + s) = A t * A s := by
    apply ContinuousLinearMap.ext
    intro x
    apply hcoord
    intro i
    change b.coord i (A (t + s) x) = b.coord i (A t (A s x))
    rw [hAc, hAc, hAc, Real.rpow_add (hpos i), mul_assoc]
  have hAfix (t : ℝ) (μ : ℝ) (x : L) (hx : (a.val : L →L[ℝ] L) x = μ • x) :
      A t x = μ ^ t • x := by
    apply hcoord
    intro i
    have h := congrArg (b.coord i) hx
    rw [← hA1, hAc, Real.rpow_one, map_smul, smul_eq_mul] at h
    rw [hAc, map_smul, smul_eq_mul]
    by_cases hz : b.coord i x = 0
    · simp [hz]
    · rw [mul_right_cancel₀ hz h]
  have hbrb (t : ℝ) (i j : ι) : A t (br (b i) (b j)) = br (A t (b i)) (A t (b j)) := by
    have hx : (a.val : L →L[ℝ] L) (br (b i) (b j)) =
        (eigen i * eigen j) • br (b i) (b j) := by
      calc
        _ = br ((a.val : L →L[ℝ] L) (b i)) ((a.val : L →L[ℝ] L) (b j)) :=
          a.property (b i) (b j)
        _ = _ := by simp only [heig, map_smul, smul_apply, smul_smul, mul_comm]
    rw [hAfix t _ _ hx, hAb, hAb, Real.mul_rpow (hpos i).le (hpos j).le]
    simp only [map_smul, smul_apply, smul_smul, mul_comm]
  have hbr (t : ℝ) (x y : L) : A t (br x y) = br (A t x) (A t y) := by
    have hsum :
        A t (br (∑ i, b.coord i x • b i) (∑ j, b.coord j y • b j)) =
          br (A t (∑ i, b.coord i x • b i)) (A t (∑ j, b.coord j y • b j)) := by
      simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
        smul_apply, Finset.smul_sum, hbrb]
    simpa only [Module.Basis.coord_apply, Module.Basis.sum_repr] using hsum
  let u (t : ℝ) : (L →L[ℝ] L)ˣ :=
    ⟨A t, A (-t), by rw [← hAm, add_neg_cancel, hA0], by rw [← hAm, neg_add_cancel, hA0]⟩
  let p (t : ℝ) : bracketAutomorphisms br := ⟨u t, hbr t⟩
  have hcont : Continuous A := by
    apply continuous_finset_sum
    intro i _
    exact (Real.continuous_const_rpow (hpos i).ne').smul continuous_const
  refine ⟨p, ?_, Subtype.ext (Units.ext hA0), Subtype.ext (Units.ext hA1), ?_, ?_, hAb⟩
  · apply Continuous.subtype_mk
    exact Units.continuous_iff.mpr ⟨hcont, hcont.comp continuous_neg⟩
  · intro t s
    exact Subtype.ext (Units.ext (hAm t s))
  · intro t u hu
    let U : L →L[ℝ] L := u.val
    have huu (i : ι) : (a.val : L →L[ℝ] L) (U (b i)) = eigen i • U (b i) := by
      have h := congrArg (fun z : bracketAutomorphisms br => (z.val : L →L[ℝ] L) (b i)) hu.eq.symm
      change (a.val : L →L[ℝ] L) (U (b i)) = U ((a.val : L →L[ℝ] L) (b i)) at h
      rw [h, heig, map_smul]
    show u * p t = p t * u
    apply Subtype.ext
    apply Units.ext
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change U (A t (b i)) = A t (U (b i))
    rw [hAb, map_smul, hAfix t _ _ (huu i)]

private theorem isCompact_unitary_endomorphisms (L : Type*) [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [FiniteDimensional ℝ L] :
    IsCompact (unitary (L →L[ℝ] L)ˣ : Set (L →L[ℝ] L)ˣ) := by
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  let V := L →L[ℝ] L
  have hv : IsCompact (unitary V : Set V) := by
    apply (isCompact_closedBall (0 : V) 1).of_isClosed_subset isClosed_unitary
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : Nontrivial L
    · letI := h
      exact (CStarRing.norm_of_mem_unitary ha).le
    · letI := not_nontrivial_iff_subsingleton.mp h
      rw [Subsingleton.elim a (0 : V), norm_zero]
      exact zero_le_one
  letI : CompactSpace (unitary V) := isCompact_iff_compactSpace.mp hv
  let f : unitary V → Vˣ := Unitary.toUnits
  have hf : Continuous f := Units.continuous_iff.mpr
    ⟨continuous_subtype_val, continuous_subtype_val.star⟩
  have he : (unitary Vˣ : Set Vˣ) = Set.range f := by
    ext u
    constructor
    · intro hu
      let v : unitarySubgroup Vˣ := ⟨u, hu⟩
      refine ⟨unitarySubgroupUnitsEquiv v, ?_⟩
      exact Units.ext rfl
    · rintro ⟨v, rfl⟩
      exact (unitarySubgroupUnitsEquiv.symm v : unitarySubgroup Vˣ).property
  rw [he]
  exact isCompact_range hf

section MatrixPolarDecomposition

open scoped Matrix.Norms.L2Operator MatrixOrder

private theorem continuous_matrix_realPower {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun p : ℝ × {a : Matrix ι ι ℝ // a.PosDef} =>
      cfc (fun x : ℝ => x ^ p.1) p.2.val) := by
  let l (p : ℝ × {a : Matrix ι ι ℝ // a.PosDef}) := CFC.log p.2.val
  have hl : Continuous l := CFC.continuousOn_log.comp_continuous
    (continuous_subtype_val.comp continuous_snd) (fun p => ⟨p.2.property.1, p.2.property.isUnit⟩)
  have hexp : Continuous (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    continuous_iff_continuousAt.mpr fun a => (NormedSpace.exp_analytic (𝕂 := ℝ) a).continuousAt
  have hc := hexp.comp (continuous_fst.smul hl)
  refine hc.congr ?_
  intro p
  let a := p.2.val
  let t := p.1
  have ha : IsSelfAdjoint a := p.2.property.1
  have hp : ∀ x ∈ spectrum ℝ a, 0 < x := by
    intro x hx
    obtain ⟨i, rfl⟩ := ha.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    exact p.2.property.eigenvalues_pos i
  have hlog : ContinuousOn Real.log (spectrum ℝ a) :=
    Real.continuousOn_log.mono (fun x hx => (hp x hx).ne')
  have hlog' : ContinuousOn (fun x : ℝ => t * Real.log x) (spectrum ℝ a) :=
    continuousOn_const.mul hlog
  change NormedSpace.exp (t • cfc Real.log a) = cfc (fun x : ℝ => x ^ t) a
  rw [← cfc_const_mul t Real.log a hlog, ← CFC.real_exp_eq_normedSpace_exp IsSelfAdjoint.cfc,
    ← cfc_comp' Real.exp _ a Real.continuous_exp.continuousOn hlog' ha]
  exact cfc_congr (fun x hx => by
    rw [Real.rpow_def_of_pos (hp x hx), mul_comm])

private theorem cfc_toEuclideanCLM_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι ℝ} (ha : a.IsHermitian) (f : ℝ → ℝ) (i : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (cfc f a) (ha.eigenvectorBasis i) =
      f (ha.eigenvalues i) • ha.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.ofLp_toEuclideanCLM, ha.cfc_eq f, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ha.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, mul_one]
  have hs : Pi.single i (f (ha.eigenvalues i)) =
      f (ha.eigenvalues i) • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hs, Matrix.mulVec_smul, ha.eigenvectorUnitary_mulVec]
  rfl

private theorem toEuclideanCLM_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι ℝ} (ha : a.IsHermitian) (i : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) a (ha.eigenvectorBasis i) =
      ha.eigenvalues i • ha.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  exact ha.mulVec_eigenvectorBasis i

private theorem exists_positive_automorphism_powers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (br : EuclideanSpace ℝ ι →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :
    let L := EuclideanSpace ℝ ι
    let A := bracketAutomorphisms br
    let M := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
    let P := {a : A // (M.symm (a.val : L →L[ℝ] L)).PosDef}
    ∃ p : ℝ × P → A, Continuous p ∧
      (∀ a, p (0, a) = 1) ∧ (∀ a, p (1, a) = a.val) ∧
      (∀ t s a, p (t + s, a) = p (t, a) * p (s, a)) ∧
      (∀ t a u, Commute u a.val → Commute u (p (t, a))) ∧
      (∀ t a, star (p (t, a)).val = (p (t, a)).val) ∧
      (∀ t a, a.val = 1 → p (t, a) = 1) := by
  let L := EuclideanSpace ℝ ι
  let A := bracketAutomorphisms br
  let M := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let P := {a : A // (M.symm (a.val : L →L[ℝ] L)).PosDef}
  have hex (a : P) :
      ∃ p : ℝ → A, p 0 = 1 ∧ p 1 = a.val ∧ (∀ t s, p (t + s) = p t * p s) ∧
      (∀ t u, Commute u a.val → Commute u (p t)) ∧
      (∀ t, ((p t).val : L →L[ℝ] L) =
        M (cfc (fun x : ℝ => x ^ t) (M.symm (a.val.val : L →L[ℝ] L)))) := by
    let B := M.symm (a.val.val : L →L[ℝ] L)
    have hB : B.PosDef := a.property
    have hi (i : ι) :
        (a.val.val : L →L[ℝ] L) (hB.1.eigenvectorBasis i) =
          hB.1.eigenvalues i • hB.1.eigenvectorBasis i := by
      simpa only [B, M, StarAlgEquiv.apply_symm_apply] using
        toEuclideanCLM_eigenvectorBasis hB.1 i
    obtain ⟨p, _, h0, h1, hadd, hcomm, heig⟩ :=
      exists_bracket_automorphism_realPowers br a.val hB.1.eigenvectorBasis.toBasis
        hB.1.eigenvalues hB.eigenvalues_pos hi
    refine ⟨p, h0, h1, hadd, hcomm, fun t => ?_⟩
    apply ContinuousLinearMap.coe_injective
    apply hB.1.eigenvectorBasis.toBasis.ext
    intro i
    exact (heig t i).trans (cfc_toEuclideanCLM_eigenvectorBasis hB.1
      (fun x : ℝ => x ^ t) i).symm
  choose p h0 h1 hadd hcomm hval using hex
  have hinv (t : ℝ) (a : P) : (p a t)⁻¹ = p a (-t) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hadd, add_neg_cancel, h0]
  let f (x : ℝ × P) : A := p x.2 x.1
  have hvalc : Continuous (fun x : ℝ × P => ((f x).val : L →L[ℝ] L)) := by
    let ma (a : P) : {B : Matrix ι ι ℝ // B.PosDef} :=
      ⟨M.symm (a.val.val : L →L[ℝ] L), a.property⟩
    have hma : Continuous ma :=
      (M.symm.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous.comp
        (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
    have hc := M.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous.comp
      (continuous_matrix_realPower.comp (continuous_fst.prodMk (hma.comp continuous_snd)))
    exact hc.congr (fun x => (hval x.2 x.1).symm)
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Units.continuous_iff.mpr
    refine ⟨hvalc, ?_⟩
    exact (hvalc.comp (continuous_fst.neg.prodMk continuous_snd)).congr
      (fun x => congrArg (fun a : A => (a.val : L →L[ℝ] L)) (hinv x.1 x.2).symm)
  refine ⟨f, hf, h0, h1, fun t s a => hadd a t s, fun t a u => hcomm a t u, ?_, ?_⟩
  · intro t a
    apply Units.ext
    change star ((p a t).val : L →L[ℝ] L) = ((p a t).val : L →L[ℝ] L)
    rw [hval, ← map_star]
    exact congrArg M IsSelfAdjoint.cfc.star_eq
  · intro t a ha
    apply Subtype.ext
    apply Units.ext
    change ((p a t).val : L →L[ℝ] L) = 1
    rw [hval, ha]
    simp

private theorem exists_bracket_automorphism_polarDeformation {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (br : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    (hstar : ∀ a : bracketAutomorphisms br, star a.val ∈ bracketAutomorphisms br) :
    let L := EuclideanSpace ℝ ι
    let A := bracketAutomorphisms br
    let B := Subgroup.connectedComponentOfOne A
    let K := (unitarySubgroup (L →L[ℝ] L)ˣ).comap (A.subtype.comp B.subtype)
    IsCompact (K : Set B) ∧
      ∃ F : C(unitInterval × B, B),
        (∀ g, F (0, g) = g) ∧ (∀ g, F (1, g) ∈ K) ∧
        (∀ t g, g ∈ K → F (t, g) = g) ∧
        (∀ t g d, d ∈ K → Commute d g → Commute d (F (t, g))) := by
  let L := EuclideanSpace ℝ ι
  let A := bracketAutomorphisms br
  let B := Subgroup.connectedComponentOfOne A
  let K := (unitarySubgroup (L →L[ℝ] L)ˣ).comap (A.subtype.comp B.subtype)
  let M := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let P := {a : A // (M.symm (a.val : L →L[ℝ] L)).PosDef}
  have hK : IsCompact (K : Set B) := by
    have hA := (isClosed_bracketAutomorphisms br).isClosedEmbedding_subtypeVal
    have hB : IsClosed (B : Set A) := isClosed_connectedComponent
    exact (hA.comp hB.isClosedEmbedding_subtypeVal).isCompact_preimage
      (isCompact_unitary_endomorphisms L)
  obtain ⟨p, hp, hp0, hp1, hpmul, hpcomm, hpstar, hpfix⟩ :=
    exists_positive_automorphism_powers br
  let S (g : B) : P :=
    ⟨⟨star g.val.val * g.val.val, A.mul_mem (hstar g.val) g.val.property⟩, by
      change (M.symm (star (g.val.val : L →L[ℝ] L) * (g.val.val : L →L[ℝ] L))).PosDef
      have hm : M.symm (star (g.val.val : L →L[ℝ] L) * (g.val.val : L →L[ℝ] L)) =
          star (M.symm (g.val.val : L →L[ℝ] L)) * M.symm (g.val.val : L →L[ℝ] L) := by
        exact (map_mul M.symm _ _).trans
          (congrArg (· * M.symm (g.val.val : L →L[ℝ] L)) (M.symm.map_star' _))
      rw [hm, Matrix.star_eq_conjTranspose]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr
        ((g.val.val.isUnit.map M.symm.toAlgEquiv).star.mul (g.val.val.isUnit.map M.symm.toAlgEquiv))⟩
  have hS : Continuous S := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (fun g : B => g.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact h.star.mul h
  have hpB (t : ℝ) (g : B) : p (t, S g) ∈ B := by
    have hc := isConnected_range (hp.comp (continuous_id.prodMk (continuous_const (y := S g))))
    have h1 : (1 : A) ∈ Set.range (fun s : ℝ => p (s, S g)) := ⟨0, hp0 _⟩
    exact hc.subset_connectedComponent h1 ⟨t, rfl⟩
  let f (x : unitInterval × B) : B :=
    x.2 * ⟨p (-(x.1 : ℝ) / 2, S x.2), hpB _ _⟩
  have hf : Continuous f := by
    apply continuous_snd.mul
    apply Continuous.subtype_mk
    exact hp.comp ((continuous_subtype_val.comp continuous_fst).neg.div_const _
      |>.prodMk (hS.comp continuous_snd))
  refine ⟨hK, ⟨f, hf⟩, ?_, ?_, ?_, ?_⟩
  · intro g
    apply Subtype.ext
    change g.val * p (-(0 : unitInterval).val / 2, S g) = g.val
    simp [hp0]
  · intro g
    change (g.val * p (-(1 : unitInterval).val / 2, S g)).val ∈ unitary (L →L[ℝ] L)ˣ
    rw [(Group.isUnit _).mem_unitary_iff_star_mul_self]
    let t : ℝ := -1 / 2
    change star (g.val.val * (p (t, S g)).val) * (g.val.val * (p (t, S g)).val) = 1
    rw [star_mul, hpstar, ← mul_assoc, mul_assoc (p (t, S g)).val, mul_assoc]
    have hs : star g.val.val * g.val.val = (p (1, S g)).val :=
      congrArg Subtype.val (hp1 (S g)).symm
    rw [hs]
    change (p (t, S g) * (p (1, S g) * p (t, S g))).val = 1
    rw [← hpmul, ← hpmul, show t + (1 + t) = 0 by norm_num [t], hp0]
    rfl
  · intro t g hg
    have hsg : (S g).val = 1 :=
      Subtype.ext (Unitary.star_mul_self_of_mem hg)
    apply Subtype.ext
    change g.val * p (-(t : ℝ) / 2, S g) = g.val
    rw [hpfix _ _ hsg, mul_one]
  · intro t g d hd hdg
    have hgd : Commute d.val.val g.val.val := hdg.map (A.subtype.comp B.subtype)
    have hdstar : star d.val.val = d.val.val⁻¹ :=
      eq_inv_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hd)
    have hgs : Commute d.val.val (star g.val.val) := by
      have h := hgd.star_star
      rw [hdstar] at h
      simpa only [inv_inv] using h.inv_left
    have hh : Commute d.val (S g).val := by
      apply Subtype.ext
      exact (hgs.mul_right hgd).eq
    apply Subtype.ext
    exact ((hdg.map B.subtype).mul_right (hpcomm _ _ _ hh)).eq

end MatrixPolarDecomposition

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def identityComponent (H : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne H).map H.subtype

private theorem identityComponent_le (H : Subgroup G) : identityComponent H ≤ H := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

private theorem isConnected_identityComponent (H : Subgroup G) :
    IsConnected (identityComponent H : Set G) :=
  isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

section Covering

variable [T2Space G]
variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable (π : G →* Q) (hπ : IsCoveringMap (π : G → Q))

include hπ in
private theorem lift_covering_deformation [ConnectedSpace G] {K : Subgroup Q}
    (F : C(unitInterval × Q, Q)) (hzero : ∀ q, F (0, q) = q)
    (hone : ∀ q, F (1, q) ∈ K) (hfix : ∀ t q, q ∈ K → F (t, q) = q) :
    let P := K.comap π
    IsConnected (P : Set G) ∧
      ∃ L : C(unitInterval × G, G),
        (∀ t g, π (L (t, g)) = F (t, π g)) ∧ (∀ g, L (0, g) = g) ∧
        (∀ g, L (1, g) ∈ P) ∧ (∀ t g, g ∈ P → L (t, g) = g) := by
  let P := K.comap π
  let H : C(unitInterval × G, Q) :=
    ⟨fun x => F (x.1, π x.2), F.continuous.comp
      (continuous_fst.prodMk (hπ.continuous.comp continuous_snd))⟩
  have hH (g : G) : H (0, g) = π ((ContinuousMap.id G) g) := hzero (π g)
  let L := hπ.liftHomotopy H (ContinuousMap.id G) hH
  have hL (t g) : π (L (t, g)) = F (t, π g) :=
    congrFun (hπ.liftHomotopy_lifts H (ContinuousMap.id G) hH) (t, g)
  have hLzero (g : G) : L (0, g) = g :=
    hπ.liftHomotopy_zero H (ContinuousMap.id G) hH g
  have hLone (g : G) : L (1, g) ∈ P := by
    change π (L (1, g)) ∈ K
    rw [hL]
    exact hone _
  have hLfix (t : unitInterval) (g : G) (hg : g ∈ P) : L (t, g) = g := by
    let γ : C(unitInterval, Q) := H.comp
      ((ContinuousMap.id unitInterval).prodMk (ContinuousMap.const unitInterval g))
    have hpath (s : unitInterval) : γ s = π g := hfix s (π g) hg
    have h₁ : (fun s : unitInterval => L (s, g)) = hπ.liftPath γ g (hpath 0) :=
      (hπ.eq_liftPath_iff (hpath 0)).mpr
        ⟨L.continuous.comp (continuous_id.prodMk continuous_const),
          funext fun s => hL s g, hLzero g⟩
    have h₂ : (fun _ : unitInterval => g) = hπ.liftPath γ g (hpath 0) :=
      (hπ.eq_liftPath_iff (hpath 0)).mpr
        ⟨continuous_const, funext fun s => (hpath s).symm, rfl⟩
    exact congrFun (h₁.trans h₂.symm) t
  have he : Set.range (fun g => L (1, g)) = (P : Set G) :=
    Set.Subset.antisymm (by rintro _ ⟨g, rfl⟩; exact hLone g)
      (fun g hg => ⟨g, hLfix 1 g hg⟩)
  have hc : IsConnected (P : Set G) := he ▸
    isConnected_range (L.continuous.comp (continuous_const.prodMk continuous_id))
  exact ⟨hc, L, hL, hLzero, hLone, hLfix⟩

include hπ in
private theorem centralizer_le_preimage_of_deformation {K : Subgroup Q} {D : Subgroup G}
    (hDK : D ≤ K.comap π)
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D)
    (F : C(unitInterval × Q, Q)) (hzero : ∀ q, F (0, q) = q)
    (hone : ∀ q, F (1, q) ∈ K)
    (hstable : ∀ t q, q ∈ Subgroup.centralizer (D.map π : Set Q) →
      F (t, q) ∈ Subgroup.centralizer (D.map π : Set Q)) :
    Subgroup.centralizer (D : Set G) ≤ K.comap π := by
  let C := Subgroup.centralizer (D : Set G)
  intro g hg
  let γ : Path (π g) (F (1, π g)) :=
    { toFun := fun t => F (t, π g)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := hzero (π g)
      target' := rfl }
  have hπg : π g ∈ Subgroup.centralizer (D.map π : Set Q) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨d, hd, rfl⟩
    simpa only [map_mul] using congrArg π (Subgroup.mem_centralizer_iff.mp hg d hd)
  let L := hπ.liftPath γ g γ.source
  have hL0 : L 0 = g := hπ.liftPath_zero γ g γ.source
  have hL (t : unitInterval) : π (L t) = γ t :=
    congrFun (hπ.liftPath_lifts γ g γ.source) t
  have hLC (t : unitInterval) : L t ∈ C := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro d hd
    have hcomm (s : unitInterval) : π d * γ s = γ s * π d :=
      Subgroup.mem_centralizer_iff.mp (hstable s (π g) hπg) (π d)
        (Subgroup.mem_map_of_mem π hd)
    have hs : (fun s : unitInterval => d * L s * d⁻¹) =
        hπ.liftPath γ g γ.source := by
      apply (hπ.eq_liftPath_iff γ.source).mpr
      refine ⟨by fun_prop, funext fun s => ?_, ?_⟩
      · change π (d * L s * d⁻¹) = γ s
        rw [map_mul, map_mul, hL s, map_inv, hcomm s, mul_inv_cancel_right]
      · rw [hL0, Subgroup.mem_centralizer_iff.mp hg d hd, mul_inv_cancel_right]
    exact (mul_inv_eq_iff_eq_mul).mp (congrFun hs t)
  let f : unitInterval → C := fun t => ⟨(L t)⁻¹ * g, C.mul_mem (C.inv_mem (hLC t)) hg⟩
  have hf : Continuous f := (L.continuous.inv.mul continuous_const).subtype_mk _
  have hf0 : f 0 = 1 := Subtype.ext (by change (L 0)⁻¹ * g = 1; rw [hL0, inv_mul_cancel])
  have hdiff : (L 1)⁻¹ * g ∈ D := by
    rw [← hcentral]
    exact ⟨f 1, (isConnected_range hf).subset_connectedComponent ⟨0, hf0⟩ ⟨1, rfl⟩, rfl⟩
  have hLK : L 1 ∈ K.comap π := by
    change π (L 1) ∈ K
    rw [hL, γ.target]
    exact hone _
  rw [← mul_inv_cancel_left (L 1) g]
  exact (K.comap π).mul_mem hLK (hDK hdiff)

private theorem compact_preimage_quotient {Z : Subgroup G} [Z.Normal] {K : Set (G ⧸ Z)}
    (hZ : IsCompact (Z : Set G)) (hK : IsCompact K) :
    IsCompact ((QuotientGroup.mk' Z) ⁻¹' K) := by
  let π := QuotientGroup.mk' Z
  have hp : IsProperMap π := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hZ, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    change IsCompact ((QuotientGroup.mk : G → G ⧸ Z) ⁻¹' {QuotientGroup.mk x})
    rw [← Set.image_singleton, QuotientGroup.preimage_image_mk_eq_mul]
    exact isCompact_singleton.mul hZ
  exact hp.isCompact_preimage hK

end Covering

open Filter Set in
private theorem exists_compact_surjective_subset {G Q : Type*}
    [TopologicalSpace G] [LocallyCompactSpace G] [TopologicalSpace Q] [CompactSpace Q]
    {f : G → Q} (hf : Function.Surjective f) (ho : IsOpenMap f) :
    ∃ A : Set G, IsCompact A ∧ f '' A = univ := by
  classical
  choose C hCc hC using fun x : G => exists_compact_mem_nhds x
  have hcover : univ ⊆ ⋃ x, f '' interior (C x) := by
    intro q _
    obtain ⟨x, rfl⟩ := hf q
    exact mem_iUnion.mpr ⟨x, mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr (hC x))⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => f '' interior (C x)) (fun _ => ho _ isOpen_interior) hcover
  refine ⟨⋃ x ∈ s, C x, s.finite_toSet.isCompact_biUnion (fun x _ => hCc x),
    Subset.antisymm (subset_univ _) ?_⟩
  intro q hq
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.mp (hs hq)
  exact mem_image_of_mem _ (mem_iUnion₂.mpr ⟨x, hx, interior_subset hy⟩)

open Filter Set in
private theorem fg_ker_of_compact_target {G Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [ConnectedSpace G]
    [Group Q] [TopologicalSpace Q] [T1Space Q] [CompactSpace Q]
    (π : G →* Q) (hπ : Continuous π) (hopen : IsOpenMap π)
    (hsurj : Function.Surjective π) (hdis : IsDiscrete (π.ker : Set G)) :
    π.ker.FG := by
  obtain ⟨A₀, hA₀, hπA₀⟩ := exists_compact_surjective_subset hsurj hopen
  let A := insert (1 : G) A₀
  have hA : IsCompact A := hA₀.insert 1
  have hA1 : (1 : G) ∈ A := mem_insert _ _
  have hπA : π '' A = univ :=
    Subset.antisymm (subset_univ _) (hπA₀ ▸ image_mono (subset_insert _ _))
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (1 : G)
  let T := W ∪ W⁻¹
  have hT : IsCompact T := hWc.union hWc.inv
  have hgen : Subgroup.closure T = ⊤ := by
    let H := Subgroup.closure T
    have hn : (H : Set G) ∈ 𝓝 1 :=
      mem_of_superset hW (fun x hx => Subgroup.subset_closure (Or.inl hx))
    have ho := H.isOpen_of_mem_nhds hn
    exact SetLike.coe_injective (IsClopen.eq_univ ⟨H.isClosed_of_isOpen ho, ho⟩ ⟨1, H.one_mem⟩)
  let S := (A⁻¹ * T * A) ∩ (π.ker : Set G)
  have hS : S.Finite := by
    have hc : IsCompact S :=
      ((hA.inv.mul hT).mul hA).inter_right (isClosed_singleton.preimage hπ)
    exact hc.finite (hdis.mono inter_subset_right)
  let H := Subgroup.closure S
  have hH : H ≤ π.ker := (Subgroup.closure_le π.ker).mpr inter_subset_right
  have hstep (x : G) (hx : x ∈ T) (y : G) (hy : y ∈ A * (H : Set G)) :
      x * y ∈ A * (H : Set G) := by
    obtain ⟨a, ha, z, hz, rfl⟩ := hy
    obtain ⟨b, hb, he⟩ : π (x * a) ∈ π '' A := by rw [hπA]; trivial
    have hu : b⁻¹ * (x * a) ∈ H := by
      apply Subgroup.subset_closure
      refine ⟨?_, ?_⟩
      · rw [← mul_assoc]
        exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hb) hx) ha
      · change π (b⁻¹ * (x * a)) = 1
        rw [map_mul, map_inv, he, inv_mul_cancel]
    exact ⟨b, hb, b⁻¹ * (x * a) * z, H.mul_mem hu hz, by
      change b * (b⁻¹ * (x * a) * z) = x * (a * z)
      group⟩
  have hdecomp (x : G) : x ∈ A * (H : Set G) := by
    apply Subgroup.closure_induction_left (p := fun x _ => x ∈ A * (H : Set G))
    · simpa only [mul_one] using Set.mul_mem_mul hA1 H.one_mem
    · exact fun x hx y _ hy => hstep x hx y hy
    · intro x hx y _ hy
      apply hstep x⁻¹ _ y hy
      rcases hx with hx | hx
      · exact Or.inr (Set.inv_mem_inv.mpr hx)
      · exact Or.inl hx
    · rw [hgen]
      exact Subgroup.mem_top _
  refine (π.ker.fg_iff).mpr ⟨S, le_antisymm hH ?_, hS⟩
  intro x hx
  obtain ⟨a, ha, z, hz, rfl⟩ := hdecomp x
  have hza : π z = 1 := hH hz
  have haa : π a = 1 := by
    have h := (show π (a * z) = 1 from hx)
    simpa only [map_mul, hza, mul_one] using h
  have haH : a ∈ H := by
    apply Subgroup.subset_closure
    have hT1 : (1 : G) ∈ T := Or.inl (mem_of_mem_nhds hW)
    exact ⟨by simpa only [inv_one, one_mul] using
      Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hA1) hT1) ha, haa⟩
  exact H.mul_mem haH hz

private theorem exists_nontrivial_character_of_infinite_fg_commGroup
    (Z : Type*) [CommGroup Z] [Group.FG Z] [Infinite Z] :
    ∃ χ : Z →* Multiplicative ℝ, ∃ z, χ z ≠ 1 := by
  classical
  obtain ⟨ι, j, _, _, p, hp, e, ⟨equiv⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod Z
  have hj : Nonempty j := by
    by_contra h
    let : IsEmpty j := not_nonempty_iff.mp h
    haveI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    let : Finite ((j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :=
      inferInstance
    let : Finite Z := Finite.of_injective equiv equiv.injective
    exact not_finite Z
  obtain ⟨i⟩ := hj
  let χ : Z →* Multiplicative ℝ :=
    Int.castAddHom ℝ |>.toMultiplicative |>.comp
      ((Pi.evalMonoidHom (fun _ : j => Multiplicative ℤ) i).comp
        ((MonoidHom.fst _ _).comp equiv.toMonoidHom))
  refine ⟨χ, equiv.symm (fun _ => Multiplicative.ofAdd 1, 1), ?_⟩
  intro h
  have he : (χ (equiv.symm (fun _ => Multiplicative.ofAdd 1, 1))).toAdd = (1 : ℝ) := by
    simp [χ]
  rw [h] at he
  exact zero_ne_one he

open Set Function in
private theorem exists_equivariant_function
    {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    (π : G →* Q) (hπ : IsLocalHomeomorph (π : G → Q))
    (hsurj : Surjective π) [DiscreteTopology π.ker]
    (χ : π.ker →* Multiplicative ℝ) :
    ∃ f : C(G, ℝ), ∀ (g : G) (z : π.ker), f (g * z) = f g + (χ z).toAdd := by
  classical
  obtain ⟨σ, hσ⟩ := hsurj.hasRightInverse
  choose e he heq using fun q => hπ (σ q)
  let U (q : Q) : Set Q := (e q).target
  have ho (q : Q) : IsOpen (U q) := (e q).open_target
  have hmem (q : Q) : q ∈ U q := by
    have h : e q (σ q) = q := (congrFun (heq q) (σ q)).symm.trans (hσ q)
    exact Eq.mp (congrArg (fun x => x ∈ U q) h) ((e q).map_source (he q))
  have hs (q x : Q) (hx : x ∈ U q) : π ((e q).symm x) = x := by
    rw [heq q]
    exact (e q).right_inv hx
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun q _ => mem_iUnion.mpr ⟨q, hmem q⟩)
  let v (q : Q) (g : G) : ℝ :=
    if h : π g ∈ U q then
      (χ ⟨((e q).symm (π g))⁻¹ * g, by
        change π (((e q).symm (π g))⁻¹ * g) = 1
        rw [map_mul, map_inv, hs q (π g) h, inv_mul_cancel]⟩).toAdd
    else 0
  have hvc (q : Q) : ContinuousOn (v q) (π ⁻¹' U q) := by
    let c (g : π ⁻¹' U q) : π.ker := ⟨((e q).symm (π g.val))⁻¹ * g.val, by
      change π (((e q).symm (π g.val))⁻¹ * g.val) = 1
      rw [map_mul, map_inv, hs q (π g.val) g.property, inv_mul_cancel]⟩
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun g => (χ (c g)).toAdd) :=
      (continuous_of_discreteTopology (f := fun z => (χ z).toAdd)).comp
        (by
          apply Continuous.subtype_mk
          apply Continuous.mul _ continuous_subtype_val
          apply Continuous.inv
          exact ((e q).continuousOn_symm.comp hπ.continuous.continuousOn
            (fun x hx => hx)).domRestrict)
    refine hc.congr (fun g => ?_)
    have hg : π g.val ∈ U q := g.property
    simp only [Set.domRestrict_apply, v, dif_pos hg, c]
  let w (q : Q) (g : G) : ℝ := ρ q (π g) * v q g
  have hw (q : Q) : Continuous (w q) := by
    apply continuous_of_tsupport
    intro g hg
    have ht : g ∈ tsupport (fun g => ρ q (π g)) :=
      tsupport_mul_subset_left hg
    have hu : π g ∈ U q :=
      hρ q (tsupport_comp_subset_preimage (ρ q) hπ.continuous ht)
    exact ((ρ q).continuous.comp hπ.continuous).continuousAt.mul
      ((hvc q).continuousAt
        ((ho q).preimage hπ.continuous |>.mem_nhds hu))
  have hwf : LocallyFinite (fun q => support (w q)) :=
    (ρ.locallyFinite.preimage_continuous hπ.continuous).subset fun q =>
      support_mul_subset_left _ _
  refine ⟨⟨fun g => ∑ᶠ q, w q g, continuous_finsum hw hwf⟩, ?_⟩
  intro g z
  have hz : π (g * (z : G)) = π g := by
    rw [map_mul, show π (z : G) = 1 from z.property, mul_one]
  have heqv (q : Q) (hq : π g ∈ U q) :
      v q (g * (z : G)) = v q g + (χ z).toAdd := by
    have hq' : π (g * (z : G)) ∈ U q := hz ▸ hq
    simp only [v, dif_pos hq', dif_pos hq]
    have hker (x : G) (hx : π x ∈ U q) :
        ((e q).symm (π x))⁻¹ * x ∈ π.ker := by
      change π (((e q).symm (π x))⁻¹ * x) = 1
      rw [map_mul, map_inv, hs q (π x) hx, inv_mul_cancel]
    have hrep : (⟨_, hker (g * (z : G)) hq'⟩ : π.ker) =
        (⟨_, hker g hq⟩ : π.ker) * z := by
      apply Subtype.ext
      change ((e q).symm (π (g * (z : G))))⁻¹ * (g * z) =
        (((e q).symm (π g))⁻¹ * g) * z
      rw [hz, mul_assoc]
    rw [hrep, map_mul]
    rfl
  let I := ρ.finsupport (π g)
  have hI (x : G) (hx : π x = π g) : support (fun q => w q x) ⊆ I := by
    intro q hq
    apply (ρ.mem_finsupport _).mpr
    exact hx ▸ (show ρ q (π x) ≠ 0 from fun h => hq (by simp [w, h]))
  change (∑ᶠ q, w q (g * z)) = (∑ᶠ q, w q g) + (χ z).toAdd
  rw [finsum_eq_sum_of_support_subset _ (hI _ hz),
    finsum_eq_sum_of_support_subset _ (hI _ rfl)]
  calc
    (∑ q ∈ I, w q (g * z)) = ∑ q ∈ I, (w q g + ρ q (π g) * (χ z).toAdd) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hn : ρ q (π g) ≠ 0 := (ρ.mem_finsupport _).mp hq
      have hu : π g ∈ U q := hρ q (subset_tsupport _ hn)
      simp only [w, hz, heqv q hu, mul_add]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ρ.sum_finsupport (mem_univ _), one_mul]

open MeasureTheory Set Function in
private theorem exists_continuous_character_extension
    {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    (π : G →* Q) (hπ : IsLocalHomeomorph (π : G → Q))
    (hsurj : Surjective π) [DiscreteTopology π.ker] (hZ : π.ker ≤ Subgroup.center G)
    (χ : π.ker →* Multiplicative ℝ) :
    ∃ L : G →* Multiplicative ℝ, Continuous (fun g => (L g).toAdd) ∧
      ∀ z : π.ker, L z = χ z := by
  obtain ⟨f, hf⟩ := exists_equivariant_function π hπ hsurj χ
  obtain ⟨σ, hσ⟩ := hsurj.hasRightInverse
  let d (g : G × Q) : ℝ := f (g.1 * σ g.2) - f (σ g.2)
  have hd (g x : G) : d (g, π x) = f (g * x) - f x := by
    let z : π.ker := ⟨(σ (π x))⁻¹ * x, by
      change π ((σ (π x))⁻¹ * x) = 1
      rw [map_mul, map_inv, hσ (π x), inv_mul_cancel]⟩
    have hz : σ (π x) * (z : G) = x := mul_inv_cancel_left _ _
    change f (g * σ (π x)) - f (σ (π x)) = f (g * x) - f x
    conv_rhs => rw [← hz, ← mul_assoc]
    rw [hf, hf, add_sub_add_right_eq_sub]
  have hc : Continuous d := by
    have hq : IsOpenQuotientMap (π : G → Q) :=
      ⟨hsurj, hπ.continuous, hπ.isOpenMap⟩
    apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
    exact (f.continuous.comp (continuous_fst.mul continuous_snd) |>.sub
      (f.continuous.comp continuous_snd)).congr (fun x => (hd x.1 x.2).symm)
  have hcocycle (g h : G) (q : Q) : d (g * h, q) = d (g, π h * q) + d (h, q) := by
    obtain ⟨x, rfl⟩ := hsurj q
    rw [← map_mul, hd, hd, hd, mul_assoc]
    ring
  have hdZ (z : π.ker) (q : Q) : d ((z : G), q) = (χ z).toAdd := by
    obtain ⟨x, rfl⟩ := hsurj q
    rw [hd, Subgroup.mem_center_iff.mp (hZ z.property) x |>.symm, hf]
    ring
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts Q := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ : Measure Q := Measure.haarMeasure K
  have hμ : μ univ = 1 := Measure.haarMeasure_self (K₀ := K)
  let : IsProbabilityMeasure μ := ⟨hμ⟩
  let H : C(G, C(Q, ℝ)) := (⟨d, hc⟩ : C(G × Q, ℝ)).curry
  let L : G →* Multiplicative ℝ :=
    { toFun := fun g => Multiplicative.ofAdd (∫ q, d (g, q) ∂μ)
      map_one' := by
        change (∫ q, d (1, q) ∂μ) = 0
        have hz (q : Q) : d (1, q) = 0 := by simp [d]
        simp only [hz, integral_zero]
      map_mul' := by
        intro g h
        change (∫ q, d (g * h, q) ∂μ) =
          (∫ q, d (g, q) ∂μ) + ∫ q, d (h, q) ∂μ
        simp only [hcocycle]
        rw [integral_add]
        · rw [integral_mul_left_eq_self (μ := μ) (fun q => d (g, q)) (π h)]
        · exact ((H g).continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact (H h).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _) }
  refine ⟨L, ?_, ?_⟩
  · have h := continuous_integral.comp
      ((ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous.comp H.continuous)
    exact h.congr (fun g => integral_congr_ae (ContinuousMap.coeFn_toLp μ (H g)))
  · intro z
    change (∫ q, d ((z : G), q) ∂μ) = (χ z).toAdd
    simp only [hdZ, integral_const, probReal_univ, one_smul]

open Set Filter in
private theorem finite_ker_of_open_compactPowers
    {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [ConnectedSpace G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    (π : G →* Q) (hπ : IsCoveringMap (π : G → Q))
    (hsurj : Function.Surjective π) (hZ : π.ker ≤ Subgroup.center G)
    {V : Set G} (hVo : IsOpen V) (hVn : V.Nonempty)
    (hVc : ∀ g ∈ V, ∃ B : Set G, IsCompact B ∧ ∀ n : ℤ, g ^ n ∈ B) :
    (π.ker : Set G).Finite := by
  have : DiscreteTopology π.ker := (hπ (1 : Q)).discreteTopology_fiber
  have : Group.FG π.ker := (Group.fg_iff_subgroup_fg π.ker).mpr
    (fg_ker_of_compact_target π hπ.continuous hπ.isOpenMap hsurj
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance))
  apply Set.finite_coe_iff.mp
  by_contra hi
  have : Infinite π.ker := not_finite_iff_infinite.mp hi
  let : CommGroup π.ker :=
    { (inferInstance : Group π.ker) with
      mul_comm := fun x y => Subtype.ext ((Subgroup.mem_center_iff.mp (hZ x.property)) y).symm }
  obtain ⟨χ, z, hz⟩ := exists_nontrivial_character_of_infinite_fg_commGroup π.ker
  obtain ⟨L, hL, hLZ⟩ := exists_continuous_character_extension π hπ.isLocalHomeomorph hsurj hZ χ
  have hVker (g : G) (hg : g ∈ V) : g ∈ L.ker := by
    obtain ⟨B, hB, hgB⟩ := hVc g hg
    obtain ⟨M, hM⟩ := (hB.image (continuous_abs.comp hL)).bddAbove
    by_contra h
    have hn : 0 < |(L g).toAdd| := abs_pos.mpr (fun he => h he)
    obtain ⟨n, hn'⟩ := exists_nat_gt (M / |(L g).toAdd|)
    have hb := hM (Set.mem_image_of_mem (fun y => |(L y).toAdd|) ((show g ^ n ∈ B by simpa only [zpow_natCast] using hgB (n : ℤ))))
    change |(L (g ^ n)).toAdd| ≤ M at hb
    rw [map_pow] at hb
    change |n • (L g).toAdd| ≤ M at hb
    rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hb
    exact (not_lt_of_ge hb) ((div_lt_iff₀ hn).mp hn')
  obtain ⟨g, hg⟩ := hVn
  have hn : (L.ker : Set G) ∈ 𝓝 g :=
    mem_of_superset (hVo.mem_nhds hg) (fun x hx => hVker x hx)
  have ho := L.ker.isOpen_of_mem_nhds hn
  have ht := IsClopen.eq_univ ⟨L.ker.isClosed_of_isOpen ho, ho⟩ ⟨1, L.ker.one_mem⟩
  apply hz
  rw [← hLZ z]
  exact (show (z : G) ∈ (L.ker : Set G) from ht.symm ▸ Set.mem_univ _)


open Set in
private theorem compact_preimage_of_open_elliptic {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [DiscreteTopology (Subgroup.center G)]
    {K : Subgroup (G ⧸ Subgroup.center G)} (hK : IsCompact (K : Set (G ⧸ Subgroup.center G)))
    (hP : IsConnected (K.comap (QuotientGroup.mk' (Subgroup.center G)) : Set G))
    {U : Set G} (hUo : IsOpen U)
    (hUn : (U ∩ (K.comap (QuotientGroup.mk' (Subgroup.center G)) : Set G)).Nonempty)
    (hU : ∀ g ∈ U, IsElliptic g) :
    IsCompact (K.comap (QuotientGroup.mk' (Subgroup.center G)) : Set G) := by
  let Z := Subgroup.center G
  let π := QuotientGroup.mk' Z
  let P := K.comap π
  let p : P →* K :=
    { toFun := (K : Set (G ⧸ Z)).restrictPreimage π
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π (x : G) (y : G)) }
  have hZ : IsClosed (Z : Set G) := by
    rw [show Z = Subgroup.centralizer (univ : Set G) from Subgroup.centralizer_univ.symm]
    exact Set.isClosed_centralizer _
  let : T1Space (G ⧸ Z) := QuotientGroup.t1Space_iff.mpr hZ
  have hc : IsClosed (P : Set G) := hK.isClosed.preimage QuotientGroup.continuous_mk
  let : LocallyCompactSpace P := hc.locallyCompactSpace
  let : ConnectedSpace P := isConnected_iff_connectedSpace.mp hP
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hp : IsCoveringMap (p : P → K) :=
    ((Z.isQuotientCoveringMap
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap).restrictPreimage _
  have hps : Function.Surjective p := by
    intro q
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q.val
    change π x = q.val at hx
    exact ⟨⟨x, show π x ∈ K by rw [hx]; exact q.property⟩, Subtype.ext hx⟩
  have hpZ (x : P) (hx : x ∈ p.ker) : (x : G) ∈ Z := by
    have h : (x : G) ∈ π.ker := congrArg Subtype.val (show p x = 1 from hx)
    rwa [QuotientGroup.ker_mk'] at h
  have hpcentral : p.ker ≤ Subgroup.center P := by
    intro x hx
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp (hpZ x hx) y.val)
  let V : Set P := Subtype.val ⁻¹' U
  have hVn : V.Nonempty := by
    obtain ⟨x, hxU, hxP⟩ := hUn
    exact ⟨⟨x, hxP⟩, hxU⟩
  have hVp (x : P) (hx : x ∈ V) : ∃ B : Set P, IsCompact B ∧ ∀ n : ℤ, x ^ n ∈ B := by
    obtain ⟨C, hC, hxC⟩ := hU x.val hx
    exact ⟨Subtype.val ⁻¹' (C : Set G), hc.isClosedEmbedding_subtypeVal.isCompact_preimage hC.1,
      fun n => show (x : G) ^ n ∈ C from C.zpow_mem hxC n⟩
  have hf := finite_ker_of_open_compactPowers p hp hps hpcentral
    (hUo.preimage continuous_subtype_val) hVn hVp
  have hZfin : (Z : Set G).Finite := by
    apply (hf.image Subtype.val).subset
    intro x hx
    have hxπ : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    refine ⟨⟨x, show π x ∈ K by rw [hxπ]; exact K.one_mem⟩, ?_, rfl⟩
    show p _ = 1
    exact Subtype.ext hxπ
  exact compact_preimage_quotient hZfin.isCompact hK


private theorem le_identityComponent {A H : Subgroup G} (hAH : A ≤ H)
    (hA : IsConnected (A : Set G)) : A ≤ identityComponent H := by
  let i : A → H := fun a => ⟨a, hAH a.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let _ : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA
  have hc : IsConnected (Set.range i) := isConnected_range hi
  have h1 : (1 : H) ∈ Set.range i := ⟨1, rfl⟩
  intro a ha
  exact ⟨i ⟨a, ha⟩, hc.subset_connectedComponent h1 ⟨⟨a, ha⟩, rfl⟩, rfl⟩

private theorem eq_of_relative_open_subset {A B : Subgroup G} (hAB : A ≤ B)
    (hB : IsConnected (B : Set G)) {V : Set G} (hV : IsOpen V)
    (hVB : (V ∩ (B : Set G)).Nonempty)
    (hVA : V ∩ (B : Set G) ⊆ (A : Set G)) : A = B := by
  let _ : ConnectedSpace B := isConnected_iff_connectedSpace.mp hB
  let S := A.subgroupOf B
  obtain ⟨x, hxV, hxB⟩ := hVB
  let xB : B := ⟨x, hxB⟩
  have hSn : (S : Set B) ∈ 𝓝 xB :=
    Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hxV)
      (fun y hy => hVA ⟨hy, y.property⟩)
  have hSo := S.isOpen_of_mem_nhds hSn
  have hS : (S : Set B) = Set.univ :=
    IsClopen.eq_univ ⟨S.isClosed_of_isOpen hSo, hSo⟩ ⟨1, S.one_mem⟩
  refine le_antisymm hAB fun y hy => ?_
  show (⟨y, hy⟩ : B) ∈ S
  rw [← SetLike.mem_coe, hS]
  exact Set.mem_univ _

private theorem isClosed_identityComponent {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsClosed (identityComponent H : Set G) :=
  hH.isClosedMap_subtype_val _ isClosed_connectedComponent

private theorem centralizer_le_of_targets_mem_nhds (C : Subgroup G) {S : Set G}
    (hS : S ∈ 𝓝 (1 : G)) :
    Subgroup.centralizer (S ∩ (C : Set G)) ≤
      Subgroup.centralizer (identityComponent C : Set G) := by
  intro g hg
  let A := identityComponent C ⊓ Subgroup.centralizer ({g} : Set G)
  obtain ⟨V, hVS, hVo, hV1⟩ := mem_nhds_iff.mp hS
  have heq : A = identityComponent C := eq_of_relative_open_subset inf_le_left
    (isConnected_identityComponent C) hVo ⟨1, hV1, (identityComponent C).one_mem⟩ (by
      intro x hx
      refine ⟨hx.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact (Subgroup.mem_centralizer_iff.mp hg x ⟨hVS hx.1, identityComponent_le C hx.2⟩).symm)
  apply Subgroup.mem_centralizer_iff.mpr
  intro x hx
  have hxA : x ∈ A := heq.symm ▸ hx
  exact (Subgroup.mem_centralizer_iff.mp hxA.2 g rfl).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem cartan_map {H : Subgroup G} (hH : IsCartanSubgroup H)
    (e : G ≃* G) : IsCartanSubgroup (H.map e.toMonoidHom) := by
  let f := e.toMonoidHom
  have hsurj : Function.Surjective f := e.surjective
  have hinj : Function.Injective f := e.injective
  refine ⟨(Group.isNilpotent_congr (e.subgroupMap H)).mp hH.1, ?_, ?_⟩
  · intro L hL hLn
    have hpre : H ≤ L.comap f := Subgroup.map_le_iff_le_comap.mp hL
    have hmap : (L.comap f).map f = L :=
      Subgroup.map_comap_eq_self_of_surjective hsurj L
    have hn : Group.IsNilpotent (L.comap f) := by
      apply (Group.isNilpotent_congr (e.subgroupMap (L.comap f))).mpr
      change Group.IsNilpotent ((L.comap f).map f)
      rwa [hmap]
    calc
      L = (L.comap f).map f := hmap.symm
      _ = H.map f := congrArg (Subgroup.map f) (hH.2.1 _ hpre hn)
  · intro N hN hNnormal hNfinite
    let P := N.comap f
    have hP : P ≤ H := by
      rw [← Subgroup.comap_map_eq_self_of_injective hinj H]
      exact Subgroup.comap_mono hN
    have hnormal : (P.subgroupOf H).Normal :=
      hNnormal.comap (e.subgroupMap H).toMonoidHom
    have hindex : P.IsFiniteRelIndex H := by
      rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at hNfinite ⊢
      rwa [Subgroup.relIndex_comap]
    have hPn := hH.2.2 P hP hnormal hindex
    have hmap : P.map f = N := Subgroup.map_comap_eq_self_of_surjective hsurj N
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at hPn ⊢
    rw [← hmap, ← Subgroup.map_equiv_normalizer_eq P e]
    rwa [Subgroup.relIndex_map_map_of_injective _ _ hinj]

private def IsTorus (T : Subgroup G) : Prop :=
  IsCompact (T : Set G) ∧ IsConnected (T : Set G) ∧
    ∀ x ∈ T, ∀ y ∈ T, Commute x y

private theorem torus_map {T : Subgroup G} (hT : IsTorus T) (g : G) :
    IsTorus (T.map (MulAut.conj g).toMonoidHom) := by
  have hg : Continuous (MulAut.conj g : G → G) :=
    IsTopologicalGroup.continuous_conj g
  refine ⟨hT.1.image hg, hT.2.1.image _ hg.continuousOn, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hT.2.2 x hx y hy).map (MulAut.conj g).toMonoidHom

private theorem cartan_closed [T2Space G] {H : Subgroup G} (hH : IsCartanSubgroup H) :
    IsClosed (H : Set G) := by
  have hcomm (A B : Subgroup G) :
      ⁅A.topologicalClosure, B.topologicalClosure⁆ ≤ (⁅A, B⁆).topologicalClosure := by
    let f : G × G → G := fun p => ⁅p.1, p.2⁆
    have hf : Continuous f := by
      simp only [f, commutatorElement_def]
      fun_prop
    have hsub : (A : Set G) ×ˢ (B : Set G) ⊆
        f ⁻¹' ((⁅A, B⁆ : Subgroup G).topologicalClosure : Set G) := by
      intro p hp
      exact (⁅A, B⁆ : Subgroup G).le_topologicalClosure
        (Subgroup.commutator_mem_commutator hp.1 hp.2)
    have hcl := closure_minimal hsub ((⁅A, B⁆ : Subgroup G).isClosed_topologicalClosure.preimage hf)
    rw [closure_prod_eq] at hcl
    exact Subgroup.commutator_le.mpr (fun a ha b hb => hcl (Set.mk_mem_prod ha hb))
  have hseries (n : ℕ) :
      H.topologicalClosure.lowerCentralSeries n ≤ (H.lowerCentralSeries n).topologicalClosure := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ]
      exact (Subgroup.commutator_mono ih le_rfl).trans (hcomm (H.lowerCentralSeries n) H)
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp hH.1
  have hvanish := hseries n
  rw [hn] at hvanish
  have hbot : (⊥ : Subgroup G).topologicalClosure ≤ ⊥ :=
    (⊥ : Subgroup G).topologicalClosure_minimal le_rfl (by simp)
  have hnil := (Subgroup.isNilpotent_iff_lowerCentralSeries H.topologicalClosure).mpr
    ⟨n, le_bot_iff.mp (hvanish.trans hbot)⟩
  rw [← hH.2.1 _ H.le_topologicalClosure hnil]
  exact H.isClosed_topologicalClosure

private theorem orbit_mem_span_image_of_mem_nhds [ConnectedSpace G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ρ : G →* Module.End ℝ F) (x : F) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (g : G) :
    ρ g x ∈ Submodule.span ℝ ((fun k => ρ k x) '' U) := by
  classical
  let Q (s : Set G) := Submodule.span ℝ ((fun k => ρ k x) '' s)
  have hmono : Monotone Q := fun _ _ h => Submodule.span_mono (Set.image_mono h)
  let p (d : ℕ) := ∃ V, V ∈ 𝓝 (1 : G) ∧ V ⊆ U ∧ Module.finrank ℝ (Q V) = d
  have hex : ∃ d, p d := ⟨_, U, hU, Set.Subset.rfl, rfl⟩
  obtain ⟨V, hV, hVU, hdim⟩ := Nat.find_spec hex
  obtain ⟨W, hW, hmul⟩ := exists_nhds_one_split hV
  have hWV := Filter.inter_mem hW hV
  have heq : Q (W ∩ V) = Q V := by
    apply Submodule.eq_of_le_of_finrank_le (hmono Set.inter_subset_right)
    rw [hdim]
    exact Nat.find_min' hex ⟨W ∩ V, hWV, Set.inter_subset_right.trans hVU, rfl⟩
  have hpres {k : G} (hk : k ∈ W) {y : F} (hy : y ∈ Q V) : ρ k y ∈ Q V := by
    rw [← heq] at hy
    refine (Submodule.span_mono ?_)
      (Submodule.apply_mem_span_image_of_mem_span (ρ k) hy)
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨k * v, hmul k hk v hv.1, ?_⟩
    change ρ (k * v) x = ρ k (ρ v x)
    rw [map_mul, Module.End.mul_apply]
  let L : Subgroup G :=
    { carrier := {k | (∀ y ∈ Q V, ρ k y ∈ Q V) ∧ (∀ y ∈ Q V, ρ k⁻¹ y ∈ Q V)}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change (∀ y ∈ Q V, ρ a y ∈ Q V) ∧ (∀ y ∈ Q V, ρ a⁻¹ y ∈ Q V) at ha
        change (∀ y ∈ Q V, ρ b y ∈ Q V) ∧ (∀ y ∈ Q V, ρ b⁻¹ y ∈ Q V) at hb
        change (∀ y ∈ Q V, ρ (a * b) y ∈ Q V) ∧ (∀ y ∈ Q V, ρ (a * b)⁻¹ y ∈ Q V)
        simp only [mul_inv_rev, map_mul, Module.End.mul_apply]
        exact ⟨fun y hy => ha.1 _ (hb.1 y hy), fun y hy => hb.2 _ (ha.2 y hy)⟩
      inv_mem' := by
        intro a ha
        change (∀ y ∈ Q V, ρ a y ∈ Q V) ∧ (∀ y ∈ Q V, ρ a⁻¹ y ∈ Q V) at ha
        change (∀ y ∈ Q V, ρ a⁻¹ y ∈ Q V) ∧ (∀ y ∈ Q V, ρ a⁻¹⁻¹ y ∈ Q V)
        simpa only [inv_inv] using ha.symm }
  have hWinv : (Inv.inv ⁻¹' W : Set G) ∈ 𝓝 (1 : G) :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa only [inv_one] using hW)
  have hL : (L : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [hW, hWinv] with a ha ha'
    exact ⟨fun y hy => hpres ha hy, fun y hy => hpres ha' hy⟩
  have hLo := L.isOpen_of_mem_nhds hL
  have hfull := (show IsClopen (L : Set G) from ⟨L.isClosed_of_isOpen hLo, hLo⟩).eq_univ
    ⟨(1 : G), L.one_mem⟩
  have hg : g ∈ L := by
    change g ∈ (L : Set G)
    rw [hfull]
    exact Set.mem_univ _
  have hx : x ∈ Q V := Submodule.subset_span ⟨1, mem_of_mem_nhds hV, by simp⟩
  exact hmono hVU (hg.1 _ hx)

private theorem dense_nonzero_coefficient [ConnectedSpace G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ρ : G →* Module.End ℝ F) (x : F) (ℓ : F →ₗ[ℝ] ℝ)
    (hnz : ∃ g : G, ℓ (ρ g x) ≠ 0) : Dense {g | ℓ (ρ g x) ≠ 0} := by
  obtain ⟨g, hg⟩ := hnz
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨u, hu⟩ := hne
  by_contra hdisj
  let V : Set G := (u * ·) ⁻¹' U
  have hV : V ∈ 𝓝 (1 : G) :=
    (Homeomorph.mulLeft u).continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (show u * 1 ∈ U by simpa using hu))
  let ℓ' := ℓ.comp (ρ u)
  have hs : Submodule.span ℝ ((fun k => ρ k x) '' V) ≤ ℓ'.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change ℓ (ρ u (ρ k x)) = 0
    rw [← Module.End.mul_apply, ← map_mul]
    by_contra h
    exact hdisj ⟨u * k, hk, h⟩
  have hz := hs (orbit_mem_span_image_of_mem_nhds ρ x hV (u⁻¹ * g))
  change ℓ (ρ u (ρ (u⁻¹ * g) x)) = 0 at hz
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hz
  exact hg hz

private def rightTranslation (g : G) : (G → ℝ) →ₐ[ℝ] (G → ℝ) :=
  AlgHom.pi fun h => Pi.evalAlgHom ℝ (fun _ : G => ℝ) (h * g)

private def continuousRepresentativeFunctions : Subalgebra ℝ (G → ℝ) where
  carrier := {f | Continuous f ∧ ∃ P : Submodule ℝ (G → ℝ),
    Module.Finite ℝ P ∧ f ∈ P ∧ ∀ g, Set.MapsTo (rightTranslation g) (P : Set (G → ℝ)) (P : Set (G → ℝ))}
  algebraMap_mem' c := by
    let k : ℝ →ₗ[ℝ] (G → ℝ) :=
      { toFun := fun x _ => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨continuous_const, k.range, inferInstance, ⟨c, rfl⟩, ?_⟩
    rintro g _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  zero_mem' := by
    refine ⟨continuous_const, ⊥, inferInstance, Submodule.zero_mem _, ?_⟩
    intro g f hf
    have h : f = 0 := (Submodule.mem_bot ℝ).mp hf
    rw [h, map_zero]
    exact Submodule.zero_mem _
  one_mem' := by
    let P : Submodule ℝ (G → ℝ) := ℝ ∙ (1 : G → ℝ)
    refine ⟨continuous_const, P, inferInstance, Submodule.mem_span_singleton_self _, ?_⟩
    intro g f hf
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [map_smul, map_one]
    exact P.smul_mem _ (Submodule.mem_span_singleton_self _)
  add_mem' := by
    rintro f h ⟨hf, P, hP, hfP, hstableP⟩ ⟨hh, Q, hQ, hhQ, hstableQ⟩
    refine ⟨hf.add hh, P ⊔ Q, inferInstance, Submodule.mem_sup.mpr ⟨f, hfP, h, hhQ, rfl⟩, ?_⟩
    intro g v hv
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
    exact Submodule.mem_sup.mpr ⟨_, hstableP g hp, _, hstableQ g hq, (map_add _ _ _).symm⟩
  mul_mem' := by
    rintro f h ⟨hf, P, hP, hfP, hstableP⟩ ⟨hh, Q, hQ, hhQ, hstableQ⟩
    have : Module.Finite ℝ ↥(P * Q) := by
      rw [← Submodule.mulMap_range]
      infer_instance
    refine ⟨hf.mul hh, P * Q, inferInstance, Submodule.mul_mem_mul hfP hhQ, ?_⟩
    intro g
    have hp : P.map (rightTranslation g).toLinearMap ≤ P :=
      Submodule.map_le_iff_le_comap.mpr (fun _ hv => hstableP g hv)
    have hq : Q.map (rightTranslation g).toLinearMap ≤ Q :=
      Submodule.map_le_iff_le_comap.mpr (fun _ hv => hstableQ g hv)
    have hmap : (P * Q).map (rightTranslation g).toLinearMap ≤ P * Q := by
      rw [Submodule.map_mul P Q (rightTranslation g)]
      exact mul_le_mul' hp hq
    exact fun _ hv => Submodule.map_le_iff_le_comap.mp hmap hv

private theorem coefficient_mem_continuousRepresentativeFunctions
    {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (ρ : G →* Module.End ℝ F) (v : F) (ℓ : F →ₗ[ℝ] ℝ)
    (hc : Continuous (fun g => ℓ (ρ g v))) :
    (fun g => ℓ (ρ g v)) ∈ continuousRepresentativeFunctions (G := G) := by
  let L : F →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun x g => ℓ (ρ g x)
      map_add' := fun x y => funext fun g => by simp
      map_smul' := fun c x => funext fun g => by simp }
  refine ⟨hc, L.range, inferInstance, ⟨v, rfl⟩, ?_⟩
  rintro g _ ⟨x, rfl⟩
  refine ⟨ρ g x, funext fun h => ?_⟩
  change ℓ (ρ h (ρ g x)) = ℓ (ρ (h * g) x)
  rw [map_mul, Module.End.mul_apply]

private theorem dense_nonzero_representativeFunction [ConnectedSpace G]
    (f : continuousRepresentativeFunctions (G := G)) (hnz : ∃ g, f.val g ≠ 0) :
    Dense {g | f.val g ≠ 0} := by
  obtain ⟨_, P, hP, hfP, hstable⟩ := f.property
  let ρ : G →* Module.End ℝ P :=
    { toFun := fun g => (rightTranslation g).toLinearMap.restrict (hstable g)
      map_one' := by
        ext p h
        change p.val (h * 1) = p.val h
        rw [mul_one]
      map_mul' := by
        intro g k
        ext p h
        change p.val (h * (g * k)) = p.val (h * g * k)
        rw [mul_assoc] }
  let ℓ := (Pi.evalAlgHom ℝ (fun _ : G => ℝ) (1 : G)).toLinearMap.comp P.subtype
  have heq (g : G) : ℓ (ρ g ⟨f.val, hfP⟩) = f.val g := by
    change f.val (1 * g) = f.val g
    rw [one_mul]
  obtain ⟨g, hg⟩ := hnz
  have h := dense_nonzero_coefficient ρ ⟨f.val, hfP⟩ ℓ ⟨g, by rwa [heq]⟩
  simpa only [heq] using h

private def HasCompactPowers (x : G) : Prop :=
  ∃ K : Set G, IsCompact K ∧ ∀ n : ℤ, x ^ n ∈ K

private theorem hasCompactPowers_inv {x : G} (hx : HasCompactPowers x) :
    HasCompactPowers x⁻¹ := by
  obtain ⟨K, hK, hx⟩ := hx
  exact ⟨K, hK, fun n => by simpa only [inv_zpow, zpow_neg] using hx (-n)⟩

private theorem hasCompactPowers_mul {x y : G} (hxy : Commute x y)
    (hx : HasCompactPowers x) (hy : HasCompactPowers y) :
    HasCompactPowers (x * y) := by
  obtain ⟨K, hK, hx⟩ := hx
  obtain ⟨L, hL, hy⟩ := hy
  refine ⟨K * L, hK.mul hL, fun n => ?_⟩
  rw [hxy.mul_zpow]
  exact Set.mul_mem_mul (hx n) (hy n)

private theorem compact_of_compactPowers [T2Space G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] (hcomm : ∀ x y : G, Commute x y)
    (hpow : ∀ x : G, HasCompactPowers x)
    (hroot : ∀ x : G, ∃ y : ℕ → G, Filter.Tendsto y Filter.atTop (𝓝 1) ∧
      ∀ n : ℕ, (y n) ^ (2 ^ n : ℕ) = x) : CompactSpace G := by
  let K := CompactExhaustion.choice G
  let S (n : ℕ) : Set G := ⋂ m : ℤ, (fun x : G => x ^ m) ⁻¹' K n
  have hSc (n : ℕ) : IsClosed (S n) :=
    isClosed_iInter fun m => (K.isCompact n).isClosed.preimage (continuous_zpow m)
  have hSu : ⋃ n, S n = Set.univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨L, hL, hx⟩ := hpow x
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
    exact ⟨n, Set.mem_iInter.mpr fun m => hn (hx m)⟩
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hSc hSu
  let L : Set G := (K n)⁻¹ * K n
  have hL : IsCompact L := (K.isCompact n).inv.mul (K.isCompact n)
  have hU : ∀ᶠ u : G in 𝓝 1, ∀ m : ℤ, u ^ m ∈ L := by
    have ht : ContinuousAt (fun u : G => a * u) 1 := (continuous_const.mul continuous_id).continuousAt
    have ht' : Filter.Tendsto (fun u : G => a * u) (𝓝 1) (𝓝 a) := by
      simpa only [mul_one] using ht.tendsto
    filter_upwards [ht'.eventually (isOpen_interior.mem_nhds ha)] with u hu m
    have ham : a ^ m ∈ K n := Set.mem_iInter.mp (interior_subset ha) m
    have haum : (a * u) ^ m ∈ K n := Set.mem_iInter.mp (interior_subset hu) m
    have heq : (a ^ m)⁻¹ * (a * u) ^ m = u ^ m := by
      rw [(hcomm a u).mul_zpow, inv_mul_cancel_left]
    exact heq ▸ Set.mul_mem_mul (Set.inv_mem_inv.mpr ham) haum
  have heq : L = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨y, hyt, hy⟩ := hroot x
    obtain ⟨m, hm⟩ := (hyt.eventually hU).exists
    simpa only [zpow_natCast, hy] using hm ((2 ^ m : ℕ) : ℤ)
  exact ⟨heq ▸ hL⟩

end TopologicalGroup

noncomputable section
open MeasureTheory

private theorem exists_euclidean_equiv_of_inner_core
    {L : Type*} [A : AddCommGroup L] [M : Module ℝ L] [FD : FiniteDimensional ℝ L]
    (C : InnerProductSpace.Core ℝ L) :
    ∃ e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ L)),
      ∀ x y, inner ℝ (e x) (e y) = C.inner x y := by
  let P : PreInnerProductSpace.Core ℝ L := { C with }
  letI : NormedAddCommGroup L := C.toNormedAddCommGroup
  letI : NormedSpace ℝ L := @InnerProductSpace.Core.toNormedSpace ℝ L _ A M P
  letI : InnerProductSpace ℝ L := @InnerProductSpace.ofCore ℝ L _ A M P
  let b := stdOrthonormalBasis ℝ L
  exact ⟨b.repr.toLinearEquiv, fun x y => b.repr.inner_map_map x y⟩

private theorem exists_invariant_euclidean_equiv
    {K L : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (r : K →* (L →L[ℝ] L)ˣ) (hr : Continuous fun k => (r k).val) :
    ∃ e : L ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ L)),
      ∀ k x y, inner ℝ (e ((r k).val x)) (e ((r k).val y)) = inner ℝ (e x) (e y) := by
  let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ L))
  let e₀ : L ≃L[ℝ] U :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [U])).toContinuousLinearEquiv
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let P : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure P
  let B (x y : L) (k : K) := inner ℝ (e₀ ((r k⁻¹).val x)) (e₀ ((r k⁻¹).val y))
  have hB (x y : L) : Continuous (B x y) := by
    have h (v : L) : Continuous fun k : K => e₀ ((r k⁻¹).val v) :=
      e₀.continuous.comp ((hr.comp continuous_inv).clm_apply continuous_const)
    exact (h x).inner (h y)
  let Q (x y : L) : ℝ := ∫ k, B x y k ∂μ
  have hQ (x y : L) : Integrable (B x y) μ :=
    (hB x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos (x : L) (hx : x ≠ 0) : 0 < Q x x := by
    apply (hB x x).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : K))
      (HasCompactSupport.of_compactSpace _)
    · intro k
      exact real_inner_self_nonneg
    · have he : e₀ x ≠ 0 := fun h => hx (e₀.injective (h.trans e₀.map_zero.symm))
      dsimp only [B]
      rw [inv_one, map_one]
      change inner ℝ (e₀ x) (e₀ x) ≠ 0
      exact inner_self_eq_zero.not.mpr he
  have hinv (k : K) (x y : L) : Q ((r k).val x) ((r k).val y) = Q x y := by
    have h (d : K) : (r d⁻¹).val ((r k).val x) = (r (k⁻¹ * d)⁻¹).val x := by
      rw [mul_inv_rev, inv_inv, map_mul]
      rfl
    have h' (d : K) : (r d⁻¹).val ((r k).val y) = (r (k⁻¹ * d)⁻¹).val y := by
      rw [mul_inv_rev, inv_inv, map_mul]
      rfl
    change (∫ d, B ((r k).val x) ((r k).val y) d ∂μ) = _
    calc
      (∫ d, B ((r k).val x) ((r k).val y) d ∂μ)
        = ∫ d, B x y (k⁻¹ * d) ∂μ := by simp only [B, h, h']
      _ = Q x y := integral_mul_left_eq_self (B x y) k⁻¹
  have hq (x y : L) : Q y x = Q x y := by
    change (∫ k, B y x k ∂μ) = ∫ k, B x y k ∂μ
    congr 1
    funext k
    exact real_inner_comm _ _
  have hqzero : Q 0 0 = 0 := by simp [Q, B]
  let C : InnerProductSpace.Core ℝ L :=
    { inner := Q
      conj_inner_symm := by intro x y; exact hq x y
      re_inner_nonneg := by
        intro x
        change 0 ≤ Q x x
        by_cases h : x = 0
        · subst x
          rw [hqzero]
        · exact (hpos x h).le
      add_left := by
        intro x y z
        change (∫ k, B (x + y) z k ∂μ) = Q x z + Q y z
        change _ = (∫ k, B x z k ∂μ) + (∫ k, B y z k ∂μ)
        rw [← integral_add (hQ x z) (hQ y z)]
        simp only [B, map_add, inner_add_left]
      smul_left := by
        intro x y c
        change (∫ k, B (c • x) y k ∂μ) = c * (∫ k, B x y k ∂μ)
        rw [← integral_const_mul]
        simp only [B, map_smul, real_inner_smul_left]
      definite := fun x hx => by
        by_contra hn
        exact (hpos x hn).ne' hx }
  obtain ⟨e, he⟩ := exists_euclidean_equiv_of_inner_core C
  refine ⟨e.toContinuousLinearEquiv, fun k x y => ?_⟩
  exact (he _ _).trans ((hinv k x y).trans (he _ _).symm)

end

section Lie

variable (G E : Type*) [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ConnectedSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G]

variable [IsTopologicalGroup G]

include E

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem contMDiff_conjugation (g : G) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (MulAut.conj g : G → G) := by
  change ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fun x => g * x * g⁻¹)
  exact (contMDiff_mul_right (a := g⁻¹)).comp (contMDiff_mul_left (a := g))

private noncomputable def adjoint : G →* Module.End ℝ E where
  toFun g := (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (MulAut.conj g : G → G) (1 : G)).toLinearMap
  map_one' := by
    have heq : (MulAut.conj (1 : G) : G → G) = id := by
      ext x
      simp
    change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (MulAut.conj (1 : G) : G → G) (1 : G)).toLinearMap = _
    rw [heq, mfderiv_id]
    rfl
  map_mul' g h := by
    let f : G → G := MulAut.conj h
    let k : G → G := MulAut.conj g
    have hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) f (1 : G) :=
      (contMDiff_conjugation G E h).mdifferentiableAt (by simp)
    have hk : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) k (f 1) :=
      (contMDiff_conjugation G E g).mdifferentiableAt (by simp)
    have heq : (MulAut.conj (g * h) : G → G) = k ∘ f := by
      ext x
      simp [f, k, MulAut.conj_apply, mul_assoc]
    have h1 : f 1 = 1 := map_one (MulAut.conj h)
    change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (MulAut.conj (g * h) : G → G) (1 : G)).toLinearMap = _
    rw [heq, mfderiv_comp (1 : G) hk hf, h1]
    rfl

private noncomputable def mfderivAtOne (f : G → G) : E →L[ℝ] E :=
  mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) f (1 : G)

private theorem contMDiff_adjoint :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun g : G => mfderivAtOne G E (MulAut.conj g)) := by
  let I := 𝓘(ℝ, E)
  let F (g x : G) := g * x * g⁻¹
  have hs : ContMDiff (I.prod I) I ∞ (Function.uncurry F) :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have hF : (fun g => F g (1 : G)) = (fun _ : G => (1 : G)) := by
    funext g
    simp [F]
  let D (g : G) : E →L[ℝ] E := mfderiv I I (F g) 1
  have heq (g : G) : inTangentCoordinates I I (fun _ : G => (1 : G))
      (fun h => F h (1 : G)) D g = D := by
    rw [hF]
    funext h
    have h1 : (1 : G) ∈ (chartAt E (1 : G)).source := mem_chart_source E 1
    rw [inTangentCoordinates_eq (I := I) (I' := I) (fun _ : G => (1 : G))
      (fun _ : G => (1 : G)) D (x₀ := g) (x := h) h1 h1]
    ext w
    change tangentCoordChange I (1 : G) 1 1 (D h (tangentCoordChange I (1 : G) 1 1 w)) = D h w
    have hsrc : (1 : G) ∈ (extChartAt I (1 : G)).source := by
      simpa only [extChartAt_source] using h1
    rw [tangentCoordChange_self (I := I) hsrc, tangentCoordChange_self (I := I) hsrc]
  have hD : ContMDiff I 𝓘(ℝ, E →L[ℝ] E) ∞ D := by
    intro g
    have hc : ContMDiffAt I I ∞ (fun _ : G => (1 : G)) g := contMDiffAt_const
    have hd := (hs.contMDiffAt (x := (g, (1 : G)))).mfderiv F
      (fun _ : G => (1 : G)) hc (by simp)
    exact heq g ▸ hd
  exact hD

private theorem continuous_adjoint :
    Continuous (fun g : G => mfderivAtOne G E (MulAut.conj g)) :=
  (contMDiff_adjoint G E).continuous

private theorem continuous_adjoint_apply (v : E) :
    Continuous (fun g => adjoint G E g v) :=
  (ContinuousLinearMap.apply ℝ E v).continuous.comp (continuous_adjoint G E)

private noncomputable def adjointDifference (x : G) : Module.End ℝ E := adjoint G E x - 1

private noncomputable def adjointDifferenceMatrix :
    Matrix (Module.Free.ChooseBasisIndex ℝ E) (Module.Free.ChooseBasisIndex ℝ E)
      (continuousRepresentativeFunctions (G := G)) := by
  classical
  let S := continuousRepresentativeFunctions (G := G)
  let b := Module.Free.chooseBasis ℝ E
  exact Matrix.of fun i j =>
    ⟨(fun x => b.coord i (adjoint G E x (b j))),
      coefficient_mem_continuousRepresentativeFunctions (adjoint G E) (b j) (b.coord i)
        ((b.coord i).continuous_of_finiteDimensional.comp (continuous_adjoint_apply G E (b j)))⟩
    - algebraMap ℝ S (b.coord i (b j))

private noncomputable def regularCoefficient (n : ℕ) :
    continuousRepresentativeFunctions (G := G) := by
  classical
  exact (adjointDifferenceMatrix G E).charpoly.coeff n

private theorem regularCoefficient_apply (n : ℕ) (x : G) :
    (regularCoefficient G E n).val x = (adjointDifference G E x).charpoly.coeff n := by
  classical
  let S := continuousRepresentativeFunctions (G := G)
  let ev : S →+* ℝ := ((Pi.evalAlgHom ℝ (fun _ : G => ℝ) x).comp S.val).toRingHom
  let b := Module.Free.chooseBasis ℝ E
  have hM : (adjointDifferenceMatrix G E).map ev =
      LinearMap.toMatrix b b (adjointDifference G E x) := by
    ext i j
    change b.coord i (adjoint G E x (b j)) - b.coord i (b j) =
      LinearMap.toMatrix b b (adjointDifference G E x) i j
    rw [LinearMap.toMatrix_apply]
    exact (map_sub (b.coord i) _ _).symm
  change ev ((adjointDifferenceMatrix G E).charpoly.coeff n) = _
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map (adjointDifferenceMatrix G E) ev, hM,
    LinearMap.charpoly_toMatrix]

private theorem dense_adjoint_fixed_by_positive_power :
    Dense {x : G | ∀ n : ℕ, 0 < n → ∀ v : E,
      adjointDifference G E (x ^ n) v = 0 → adjointDifference G E x v = 0} := by
  classical
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let S := continuousRepresentativeFunctions (G := G)
  let b := Module.Free.chooseBasis ℝ E
  let L := LinearMap.toMatrixAlgEquiv b
  let ev (x : G) : S →+* ℝ := ((Pi.evalAlgHom ℝ (fun _ : G => ℝ) x).comp S.val).toRingHom
  let M := adjointDifferenceMatrix G E + 1
  let F (n : ℕ) : S := Matrix.det (∑ i ∈ Finset.range (n + 1), M ^ i)
  let B (x : G) (n : ℕ) : Module.End ℝ E :=
    ∑ i ∈ Finset.range (n + 1), adjoint G E x ^ i
  have hM (x : G) : (ev x).mapMatrix M = L (adjoint G E x) := by
    have h : (ev x).mapMatrix (adjointDifferenceMatrix G E) =
        L (adjointDifference G E x) := by
      ext i j
      change b.coord i (adjoint G E x (b j)) - b.coord i (b j) =
        LinearMap.toMatrix b b (adjointDifference G E x) i j
      rw [LinearMap.toMatrix_apply]
      exact (map_sub (b.coord i) _ _).symm
    change (ev x).mapMatrix (adjointDifferenceMatrix G E + 1) = _
    rw [map_add, map_one, h, ← map_one L, ← map_add, adjointDifference, sub_add_cancel]
  have hF (x : G) (n : ℕ) : (F n).val x = LinearMap.det (B x n) := by
    change ev x (Matrix.det (∑ i ∈ Finset.range (n + 1), M ^ i)) = _
    rw [RingHom.map_det, map_sum, ← LinearMap.det_toMatrix b]
    congr 1
    change (∑ i ∈ Finset.range (n + 1), (ev x).mapMatrix (M ^ i)) =
      L (∑ i ∈ Finset.range (n + 1), adjoint G E x ^ i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow, hM]
  have hnz (n : ℕ) : (F n).val 1 ≠ 0 := by
    rw [hF]
    simp only [B, map_one, one_pow, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.det_smul, map_one, mul_one]
    positivity
  have hd : Dense (⋂ n : ℕ, {x : G | (F n).val x ≠ 0}) :=
    dense_iInter_of_isOpen (fun n => isOpen_ne_fun (F n).property.1 continuous_const)
      (fun n => dense_nonzero_representativeFunction (F n) ⟨1, hnz n⟩)
  apply hd.mono
  intro x hx n hn v hv
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hinv : IsUnit (LinearMap.det (B x n)) := by
    rw [← hF]
    exact isUnit_iff_ne_zero.mpr (Set.mem_iInter.mp hx n)
  have hprod : B x n * adjointDifference G E x = adjointDifference G E (x ^ (n + 1)) := by
    simp only [B, adjointDifference, map_pow, geom_sum_mul]
  apply (LinearMap.equivOfIsUnitDet hinv).injective
  simp only [LinearMap.equivOfIsUnitDet_apply, map_zero, ← Module.End.mul_apply, hprod]
  exact hv

private theorem regularSet :
    ∃ R : Set G, IsOpen R ∧ Dense R ∧
      ∀ x ∈ R, ∀ y : G,
        Module.finrank ℝ ((adjointDifference G E x).maxGenEigenspace 0) ≤
          Module.finrank ℝ ((adjointDifference G E y).maxGenEigenspace 0) := by
  classical
  let p (x : G) := (adjointDifference G E x).charpoly
  have hex : ∃ n, ∃ x, (p x).natTrailingDegree = n := ⟨_, 1, rfl⟩
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  let f := regularCoefficient G E (Nat.find hex)
  have hnz : f.val a ≠ 0 := by
    rw [regularCoefficient_apply, ← ha]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr
      (LinearMap.charpoly_monic _).ne_zero
  refine ⟨{x | f.val x ≠ 0}, isOpen_ne_fun f.property.1 continuous_const,
    dense_nonzero_representativeFunction f ⟨a, hnz⟩, ?_⟩
  intro x hx y
  change f.val x ≠ 0 at hx
  rw [regularCoefficient_apply] at hx
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq, LinearMap.finrank_maxGenEigenspace_zero_eq]
  exact (Polynomial.natTrailingDegree_le_of_ne_zero hx).trans (Nat.find_min' hex ⟨y, rfl⟩)

private theorem compact_adjointDifference_sq {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {a : G} (ha : a ∈ K) {v : E}
    (hv : (adjointDifference G E a ^ 2) v = 0) : adjointDifference G E a v = 0 := by
  let A := adjoint G E a
  let w := adjointDifference G E a v
  have hv' : A v = v + w := by
    change A v = v + (A v - v)
    abel
  have hw : A w = w := by
    rw [pow_two, Module.End.mul_apply] at hv
    exact sub_eq_zero.mp hv
  have hpow (n : ℕ) : (A ^ n) v = v + (n : ℝ) • w := by
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hv', hw,
        Nat.cast_succ, add_smul, one_smul]
      abel
  obtain ⟨M, hM⟩ :=
    (hK.image (continuous_adjoint_apply G E v)).isBounded.exists_norm_le
  by_contra h
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖v‖) / ‖w‖)
  have hn' : M + ‖v‖ < (n : ℝ) * ‖w‖ := (div_lt_iff₀ hpos).mp hn
  have hbound : ‖(A ^ n) v‖ ≤ M := by
    apply hM
    refine ⟨a ^ n, K.pow_mem ha n, ?_⟩
    change adjoint G E (a ^ n) v = (A ^ n) v
    rw [map_pow]
  have hnorm : ‖(n : ℝ) • w‖ ≤ M + ‖v‖ := by
    rw [show (n : ℝ) • w = (A ^ n) v - v by rw [hpow, add_sub_cancel_left]]
    exact (norm_sub_le _ _).trans (add_le_add_left hbound _)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hnorm
  exact (not_lt_of_ge hnorm) hn'

private theorem compact_adjoint_maxGenEigenspace {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {a : G} (ha : a ∈ K) :
    (adjointDifference G E a).maxGenEigenspace 0 =
      LinearMap.ker (adjointDifference G E a) := by
  let D := adjointDifference G E a
  ext v
  simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, LinearMap.mem_ker]
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero =>
      have hv : v = 0 := hn
      rw [hv, map_zero]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at hn
      exact compact_adjointDifference_sq G E hK ha (by
        rw [pow_two, Module.End.mul_apply]
        exact ih _ hn)
  · intro hv
    exact ⟨1, by simpa only [pow_one] using hv⟩

private theorem eventually_fixed_of_commute_regular {a : G} {U : Set G}
    (hU : U ∈ 𝓝 a) (hell : ∀ x ∈ U, IsElliptic x)
    (hreg : ∀ x : G, Module.finrank ℝ ((adjointDifference G E a).maxGenEigenspace 0) ≤
      Module.finrank ℝ ((adjointDifference G E x).maxGenEigenspace 0)) :
    ∀ᶠ b in 𝓝 (1 : G), Commute a b →
      ∀ v ∈ (adjointDifference G E a).ker, adjoint G E b v = v := by
  obtain ⟨K, hK, ha⟩ := hell a (mem_of_mem_nhds hU)
  let D := adjointDifference G E a
  let W := D.range
  let F (x : G) : E →L[ℝ] E := mfderivAtOne G E (MulAut.conj x) - 1
  have hF : Continuous F := (continuous_adjoint G E).sub continuous_const
  have hFW : LinearMap.ker (D.comp W.subtype) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    obtain ⟨v, hv⟩ := w.property
    apply Subtype.ext
    change (w : E) = 0
    rw [← hv]
    apply compact_adjointDifference_sq G E hK.1 ha
    rw [pow_two, Module.End.mul_apply, hv]
    exact hw
  obtain ⟨L, hL⟩ := (D.comp W.subtype).exists_leftInverse_of_injective hFW
  let F' (x : G) := L.toContinuousLinearMap.comp ((F x).comp W.subtypeL)
  have hF' : Continuous F' := continuous_const.clm_comp (hF.clm_comp continuous_const)
  have hFa : F' a = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    change L (D (w : E)) = w
    exact DFunLike.congr_fun hL w
  have hdetAt : (F' a).det ≠ 0 := by
    rw [hFa]
    change (LinearMap.id : W →ₗ[ℝ] W).det ≠ 0
    simp
  have hnear : ∀ᶠ x in 𝓝 a, (F' x).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.comp hF').continuousAt.eventually_ne hdetAt
  have ht : Filter.Tendsto (fun b : G => a * b) (𝓝 1) (𝓝 a) := by
    have hc : ContinuousAt (fun b : G => a * b) (1 : G) :=
      (continuous_const.mul continuous_id).continuousAt
    change Filter.Tendsto (fun b : G => a * b) (𝓝 1) (𝓝 (a * 1)) at hc
    rwa [mul_one] at hc
  filter_upwards [ht.eventually hU, ht.eventually hnear] with b hab hdet hcomm
  have hcomm' : Commute (a * b) a :=
    (Commute.refl a).mul_left hcomm.symm
  have hA := hcomm'.map (adjoint G E)
  have hB : Commute (adjointDifference G E (a * b)) D :=
    (hA.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  obtain ⟨J, hJ, hj⟩ := hell (a * b) hab
  have hker : (adjointDifference G E (a * b)).ker ≤ D.ker := by
    intro v hv
    change adjointDifference G E (a * b) v = 0 at hv
    let w : W := ⟨D v, ⟨v, rfl⟩⟩
    have hw : adjointDifference G E (a * b) (w : E) = 0 := by
      change (adjointDifference G E (a * b) * D) v = 0
      rw [hB.eq, Module.End.mul_apply, hv, map_zero]
    have hz : F' (a * b) w = 0 := by
      change L (adjointDifference G E (a * b) (w : E)) = 0
      rw [hw, map_zero]
    have hinj := LinearMap.ker_eq_bot'.mp
      (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hdet)) w hz
    exact congrArg Subtype.val hinj
  have heq := Submodule.eq_of_le_of_finrank_le hker (by
    have hdim := hreg (a * b)
    erw [compact_adjoint_maxGenEigenspace G E hK.1 ha,
      compact_adjoint_maxGenEigenspace G E hJ.1 hj] at hdim
    exact hdim)
  intro v hv
  have hv' : adjoint G E a v = v := sub_eq_zero.mp hv
  have hv'' : adjoint G E (a * b) v = v :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (heq ▸ hv))
  rw [hcomm.eq, map_mul, Module.End.mul_apply, hv'] at hv''
  exact hv''

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem mfderiv_mul_at_one {f g : G → G}
    (hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) f (1 : G))
    (hg : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) g (1 : G))
    (hf1 : f 1 = 1) (hg1 : g 1 = 1) :
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun x => f x * g x) (1 : G) : E →L[ℝ] E) =
      ((· + ·) : (E →L[ℝ] E) → (E →L[ℝ] E) → E →L[ℝ] E)
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) f (1 : G))
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) g (1 : G) : E →L[ℝ] E) := by
  let multiplication : G × G → G := fun z => z.1 * z.2
  let pair : G → G × G := fun x => (f x, g x)
  have hm : MDifferentiableAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E))
      multiplication ((1 : G), (1 : G)) :=
    (contMDiff_mul (𝓘(ℝ, E)) ∞).mdifferentiableAt (by simp)
  have hpoint : pair 1 = (1, 1) := Prod.ext hf1 hg1
  have hchain := mfderiv_comp_of_eq (f := pair) (y := ((1 : G), (1 : G)))
    hm (hf.prodMk hg) hpoint
  change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (multiplication ∘ pair) (1 : G) = _
  rw [hchain]
  ext v
  rw [ContinuousLinearMap.comp_apply, show pair = (fun x => (f x, g x)) from rfl,
    mfderiv_prodMk hf hg]
  change mfderiv ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) multiplication (pair 1) _ = _
  rw [hpoint]
  change mfderiv ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) multiplication
    ((1 : G), (1 : G))
    ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) f (1 : G) v,
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) g (1 : G) v) : E × E) = _
  erw [mfderiv_prod_eq_add_apply hm]
  change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun z : G => z * 1) (1 : G) _ +
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun z : G => 1 * z) (1 : G) _ = _
  rw [show (fun z : G => z * 1) = id from funext mul_one,
    show (fun z : G => 1 * z) = id from funext one_mul]
  simp only [mfderiv_id]
  rfl

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem differentiableAt_commutator_left (a : G) :
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y => ⁅a, y⁆) (1 : G) := by
  have hid : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (id : G → G) := contMDiff_id
  have h : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fun y => ⁅a, y⁆) :=
    (contMDiff_conjugation G E a).mul hid.inv
  exact h.mdifferentiableAt (by simp)

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem adjoint_sub_one_eq_derivative (a : G) :
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y => ⁅a, y⁆) (1 : G)).toLinearMap =
      adjoint G E a - (1 : Module.End ℝ E) := by
  let δ : G → G := fun y => ⁅a, y⁆
  have hδ1 : δ 1 = 1 := commutatorElement_one_right a
  have hδ : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) δ (1 : G) :=
    differentiableAt_commutator_left G E a
  have h := mfderiv_mul_at_one G E hδ mdifferentiableAt_id hδ1 rfl
  have he : (fun y => δ y * id y) = (MulAut.conj a : G → G) := by
    ext y
    simp [δ, commutatorElement_def, MulAut.conj_apply]
  rw [he, mfderiv_id] at h
  have hlin := congrArg (fun M : E →L[ℝ] E => M.toLinearMap) h
  change adjoint G E a = ((· + ·) : Module.End ℝ E → Module.End ℝ E → Module.End ℝ E)
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) δ (1 : G)).toLinearMap 1 at hlin
  exact eq_sub_of_add_eq hlin.symm

private theorem iterate_commutator_at_one (a : G) (n : ℕ) :
    let δ : G → G := fun y => ⁅a, y⁆
    (δ^[n]) 1 = 1 ∧ MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (δ^[n]) (1 : G) ∧
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (δ^[n]) (1 : G)).toLinearMap =
        (adjoint G E a - (1 : Module.End ℝ E))^n := by
  let δ : G → G := fun y => ⁅a, y⁆
  change (δ^[n]) 1 = 1 ∧ MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (δ^[n]) (1 : G) ∧ _
  induction n with
  | zero =>
    refine ⟨rfl, mdifferentiableAt_id, ?_⟩
    rw [Function.iterate_zero, mfderiv_id, pow_zero]
    rfl
  | succ n ih =>
    obtain ⟨h1, hd, hm⟩ := ih
    have hδ := differentiableAt_commutator_left G E a
    rw [Function.iterate_succ']
    refine ⟨?_, MDifferentiableAt.comp_of_eq (1 : G) hδ hd h1, ?_⟩
    · exact (congrArg δ h1).trans (commutatorElement_one_right a)
    · have hc := mfderiv_comp_of_eq (x := (1 : G)) (y := (1 : G)) hδ hd h1
      rw [hc]
      rw [h1]
      have he := adjoint_sub_one_eq_derivative G E a
      have heq := congrArg₂ (fun f g : Module.End ℝ E => f * g) he hm
      exact heq.trans (pow_succ' _ _).symm

omit E [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G] [IsTopologicalGroup G] in
private theorem iterate_commutator_mem_lowerCentralSeries
    {H : Subgroup G} {a y : G} (ha : a ∈ H) (hy : y ∈ H) (n : ℕ) :
    ((fun z => ⁅a, z⁆)^[n]) y ∈ H.lowerCentralSeries n := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator ha ih

private theorem adjoint_power_kills_tangent
    {H : Subgroup G} {a : G} (ha : a ∈ H) {n : ℕ} (hn : H.lowerCentralSeries n = ⊥)
    {f : ℝ → G} (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f 0)
    (hf0 : f 0 = 1) (hH : ∀ᶠ t in 𝓝 0, f t ∈ H) (v : ℝ) :
    ((adjoint G E a - 1)^n : Module.End ℝ E) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f 0 v) = 0 := by
  let δ : G → G := fun y => ⁅a, y⁆
  obtain ⟨_, hd, hm⟩ := iterate_commutator_at_one G E a n
  have he : (δ^[n]) ∘ f =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : G) := by
    filter_upwards [hH] with t ht
    have h := iterate_commutator_mem_lowerCentralSeries G ha ht n
    rw [hn, Subgroup.mem_bot] at h
    exact h
  have hz := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_const] at hz
  have heval := DFunLike.congr_fun hz v
  have hc := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (y := (1 : G)) hd hf hf0 v
  have hm' := congrArg (fun L : Module.End ℝ E => L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f 0 v)) hm
  exact hm'.symm.trans (hc.symm.trans heval)

private theorem mfderiv_conj_mulInvariantVectorField (a g : G) (v : E) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (MulAut.conj a : G → G) g
      (mulInvariantVectorField (I := 𝓘(ℝ, E)) v g) =
    mulInvariantVectorField (I := 𝓘(ℝ, E)) (adjoint G E a v) (MulAut.conj a g) := by
  let I := 𝓘(ℝ, E)
  let c : G ≃* G := MulAut.conj a
  have hc (x : G) : MDifferentiableAt I I (c : G → G) x :=
    (contMDiff_conjugation G E a).mdifferentiableAt (by simp)
  have hl (x : G) : MDifferentiableAt I I (g * ·) x :=
    (contMDiff_mul_left (a := g) (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have hl' : MDifferentiableAt I I (c g * ·) (1 : G) :=
    (contMDiff_mul_left (a := c g) (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have heq : (c : G → G) ∘ (g * ·) = (c g * ·) ∘ (c : G → G) :=
    funext fun y => map_mul c g y
  change mfderiv I I c g (mfderiv I I (g * ·) 1 v) = mfderiv I I (c g * ·) 1 (adjoint G E a v)
  rw [← mfderiv_comp_apply_of_eq (x := (1 : G)) (hc g) (hl 1) (mul_one g) v, heq,
    mfderiv_comp_apply_of_eq (x := (1 : G)) hl' (hc 1) (map_one c) v]
  rfl

private theorem inverse_mfderiv_conjugation (a g : G) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (MulAut.conj a : G → G) g).inverse =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (MulAut.conj a⁻¹ : G → G) (MulAut.conj a g) := by
  let I := 𝓘(ℝ, E)
  let c : G → G := MulAut.conj a
  let d : G → G := MulAut.conj a⁻¹
  have hc (x : G) : MDifferentiableAt I I c x :=
    (contMDiff_conjugation G E a).mdifferentiableAt (by simp)
  have hd (x : G) : MDifferentiableAt I I d x :=
    (contMDiff_conjugation G E a⁻¹).mdifferentiableAt (by simp)
  have hdc (x : G) : d (c x) = x := by simp [c, d, MulAut.conj_apply, mul_assoc]
  have hcd (x : G) : c (d x) = x := by simp [c, d, MulAut.conj_apply, mul_assoc]
  have h₁ := mfderiv_comp (I := I) (I' := I) (I'' := I) g (hd (c g)) (hc g)
  have h₂ := mfderiv_comp (I := I) (I' := I) (I'' := I) (c g) (hc (d (c g))) (hd (c g))
  have e₁ : d ∘ c = id := funext hdc
  have e₂ : c ∘ d = id := funext hcd
  rw [e₁, mfderiv_id] at h₁
  rw [e₂, mfderiv_id, hdc] at h₂
  exact ContinuousLinearMap.inverse_eq h₂.symm h₁.symm

private theorem adjoint_lie (a : G) (v w : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    adjoint G E a (@Bracket.bracket (GroupLieAlgebra (𝓘(ℝ, E)) G)
        (GroupLieAlgebra (𝓘(ℝ, E)) G) inferInstance v w) =
      @Bracket.bracket (GroupLieAlgebra (𝓘(ℝ, E)) G)
        (GroupLieAlgebra (𝓘(ℝ, E)) G) inferInstance
        (adjoint G E a v) (adjoint G E a w) := by
  let I := 𝓘(ℝ, E)
  let _ : LieGroup I (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : LieGroup I 3 G)
  let c : G → G := MulAut.conj a⁻¹
  have hp (z : GroupLieAlgebra I G) :
      VectorField.mpullback I I c (mulInvariantVectorField z) =
        mulInvariantVectorField (I := I) (G := G) (adjoint G E a z) := by
    funext g
    have he : MulAut.conj a (c g) = g := by simp [c, MulAut.conj_apply, mul_assoc]
    change (mfderiv I I (MulAut.conj a⁻¹ : G → G) g).inverse _ = _
    rw [inverse_mfderiv_conjugation G E, inv_inv]
    have hh := mfderiv_conj_mulInvariantVectorField G E a (c g) z
    rw [he] at hh
    exact hh
  have hv := (contMDiff_mulInvariantVectorField (I := I) (G := G) v).mdifferentiableAt
    (x := c 1) (by simp [minSmoothness_of_isRCLikeNormedField])
  have hw := (contMDiff_mulInvariantVectorField (I := I) (G := G) w).mdifferentiableAt
    (x := c 1) (by simp [minSmoothness_of_isRCLikeNormedField])
  have h := VectorField.mpullback_mlieBracket (x₀ := (1 : G)) hv hw
    (contMDiff_conjugation G E a⁻¹).contMDiffAt
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  rw [hp v, hp w] at h
  let V : GroupLieAlgebra I G := adjoint G E a v
  let W : GroupLieAlgebra I G := adjoint G E a w
  change adjoint G E a (⁅v, w⁆ : GroupLieAlgebra I G) = ⁅V, W⁆
  have hLeft : (⁅v, w⁆ : GroupLieAlgebra I G) =
      VectorField.mlieBracket I (mulInvariantVectorField v) (mulInvariantVectorField w) 1 := rfl
  have hRight : (⁅V, W⁆ : GroupLieAlgebra I G) =
      VectorField.mlieBracket I (mulInvariantVectorField V) (mulInvariantVectorField W) 1 := rfl
  rw [hLeft, hRight]
  change _ = VectorField.mlieBracket I
    (mulInvariantVectorField (adjoint G E a v))
    (mulInvariantVectorField (adjoint G E a w)) (1 : G)
  rw [← h]
  change _ = (mfderiv I I (MulAut.conj a⁻¹ : G → G) (1 : G)).inverse _
  rw [inverse_mfderiv_conjugation G E, inv_inv, map_one]
  have hc1 : c 1 = 1 := map_one (MulAut.conj a⁻¹)
  rw [hc1]
  rfl

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] [LieGroup (𝓘(ℝ, E)) ∞ G] in
private theorem lieBracket_eq_fderiv_of_mul_chart
    {m : E × E → E} {p v w : E} {V W : E → E} {A : E → E →L[ℝ] E}
    (hm : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) m (p, p))
    (hA : DifferentiableAt ℝ A p) (hAone : A p = 1)
    (hR : ∀ u : E, fderiv ℝ m (p, p) (u, 0) = u)
    (hV : V =ᶠ[𝓝 p] fun x => fderiv ℝ m (p, x) (A x v, 0))
    (hW : W =ᶠ[𝓝 p] fun x => fderiv ℝ m (x, p) (0, w))
    (hVv : V p = v) (hWw : W p = w) :
    VectorField.lieBracket ℝ V W p = -fderiv ℝ A p w v := by
  let F := fderiv ℝ m
  have hF : DifferentiableAt ℝ F (p, p) :=
    (hm.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hB := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).prodMk
    (hasFDerivAt_const (0 : E) p)
  have hV' := (hF.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) p p)).clm_apply hB
  have hW' := (hF.hasFDerivAt.comp (f := fun x : E => (x, p)) p
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p p)).clm_apply
    (hasFDerivAt_const ((0 : E), w) p)
  rw [VectorField.lieBracket, hVv, hWw, hV.fderiv_eq, hW.fderiv_eq]
  change fderiv ℝ (fun y => ((F ∘ fun x => (x, p)) y) (0, w)) p v -
    fderiv ℝ (fun y => ((F ∘ Prod.mk p) y) (A y v, 0)) p w = -fderiv ℝ A p w v
  rw [hV'.fderiv, hW'.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, add_zero,
    ContinuousLinearMap.apply_apply, Function.comp_apply, hAone, ContinuousLinearMap.one_apply]
  rw [hR]
  have hs := hm.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; rfl)
    (v, 0) (0, w)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, map_zero, zero_add]
  change ((fderiv ℝ (fderiv ℝ m) (p, p)) (v, 0)) (0, w) -
    (fderiv ℝ A p w v + ((fderiv ℝ (fderiv ℝ m) (p, p)) (0, w)) (v, 0)) =
    -fderiv ℝ A p w v
  rw [hs]
  abel

private theorem mulInvariantVectorField_eq_right (v : E) (g : G) :
    mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) v g =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) (1 : G) (adjoint G E g v) := by
  let I := 𝓘(ℝ, E)
  let c : G → G := MulAut.conj g
  have h : (g * ·) = (· * g) ∘ c := by
    funext x
    simp [c, MulAut.conj_apply, mul_assoc]
  have hc : MDifferentiableAt I I c (1 : G) :=
    (contMDiff_conjugation G E g).mdifferentiableAt (x := (1 : G)) (by simp)
  have hc1 : c 1 = 1 := map_one (MulAut.conj g)
  have hr := (contMDiff_mul_right (a := g) (I := I) (n := ∞)).mdifferentiableAt
    (x := (1 : G)) (by simp)
  change mfderiv I I (g * ·) 1 v = mfderiv I I (· * g) 1 (adjoint G E g v)
  rw [h]
  exact mfderiv_comp_apply_of_eq (x := (1 : G)) hr hc hc1 v

private theorem lieBracket_eq_neg_mfderiv_adjoint (v w : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    ⁅v, w⁆ = -(show E →L[ℝ] E from mfderiv (𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E)
      (fun g => mfderivAtOne G E (MulAut.conj g)) (1 : G) w) v := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I (1 : G)
  let p := c 1
  let m : E × E → E := fun z => c (c.symm z.1 * c.symm z.2)
  let Ad : G → E →L[ℝ] E := fun g => mfderivAtOne G E (MulAut.conj g)
  let A := Ad ∘ c.symm
  let M : G × G → G := fun z => z.1 * z.2
  let V : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm
    (mulInvariantVectorField v) (Set.range I)
  let W : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm
    (mulInvariantVectorField w) (Set.range I)
  have hs : c.symm p = 1 := c.left_inv (mem_extChartAt_source _)
  have ht : p ∈ c.target := c.map_source (mem_extChartAt_source _)
  have hn : c.target ∈ 𝓝 p := by
    simpa only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] using extChartAt_target_mem_nhdsWithin (I := I) (1 : G)
  have hp : mfderiv 𝓘(ℝ, E) I c.symm p = ContinuousLinearMap.id ℝ E := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using! mfderivWithin_range_extChartAt_symm (I := I) (x := (1 : G))
  have hmul : ContMDiffAt (I.prod I) I ((1 : ℕ∞ω) + 1) M ((1 : G), (1 : G)) :=
    (contMDiff_mul I ∞).contMDiffAt.of_le (by
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hm : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) m (p, p) := by
    have h := (contMDiffAt_iff.mp hmul).2
    have h1 : M (1, 1) = 1 := one_mul 1
    rw [h1] at h
    simpa only [writtenInExtChartAt, Function.comp_def, ModelWithCorners.range_eq_univ,
      extChartAt_prod, contDiffWithinAt_univ] using! h
  have hcs : MDifferentiableAt 𝓘(ℝ, E) I c.symm p := by
    simpa only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] using mdifferentiableWithinAt_extChartAt_symm (I := I) ht
  have hnear : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ m (p, x) ∧ DifferentiableAt ℝ m (x, p) := by
    have hd := (hm.eventually (by simp)).mono
      (fun _ h => h.differentiableAt (by simp))
    have hleft : ContinuousAt (fun x : E => (p, x)) p := continuousAt_const.prodMk continuousAt_id
    have hright : ContinuousAt (fun x : E => (x, p)) p := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hleft.eventually hd, hright.eventually hd] with x hx h'x
    exact ⟨hx, h'x⟩
  have hchart {x : E} (hx : x ∈ c.target) :
      (mfderivWithin 𝓘(ℝ, E) I c.symm (Set.range I) x).inverse =
      mfderiv I 𝓘(ℝ, E) c (c.symm x) := by
    exact ContinuousLinearMap.inverse_eq
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hx)
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx)
  have hAd : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) Ad (1 : G) :=
    (contMDiff_adjoint G E).mdifferentiableAt (by simp)
  have hA : DifferentiableAt ℝ A p :=
    mdifferentiableAt_iff_differentiableAt.mp (hAd.comp_of_eq _ hcs hs)
  have hAone : A p = 1 := by
    change Ad (c.symm p) = 1
    rw [hs]
    ext u
    change adjoint G E 1 u = u
    rw [map_one]
    rfl
  have hdA : fderiv ℝ A p = mfderiv I 𝓘(ℝ, E →L[ℝ] E) Ad (1 : G) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (Ad ∘ c.symm) p = _
    apply DFunLike.ext
    intro u
    have hu := mfderiv_comp_apply_of_eq (x := p) (y := (1 : G)) hAd hcs hs u
    rw [hp] at hu
    exact hu
  have hR (u : E) : fderiv ℝ m (p, p) (u, 0) = u := by
    have hid : m ∘ (fun x : E => (x, p)) =ᶠ[𝓝 p] id := by
      filter_upwards [hn] with x hx
      change c (c.symm x * c.symm p) = x
      rw [hs, mul_one, c.right_inv hx]
    have hd := (hm.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun x : E => (x, p)) p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p p)
    have hh := hd.fderiv
    rw [hid.fderiv_eq, fderiv_id] at hh
    exact (DFunLike.congr_fun hh u).symm
  have hV : V =ᶠ[𝓝 p] fun x => fderiv ℝ m (p, x) (A x v, 0) := by
    filter_upwards [hn, hnear] with x hx hmx
    have hc : MDifferentiableAt I 𝓘(ℝ, E) c (c.symm x) :=
      mdifferentiableAt_extChartAt (x := (1 : G)) (by
        rw [← extChartAt_source (I := I)]
        exact c.map_target hx)
    have hr := (contMDiff_mul_right (a := c.symm x) (I := I) (n := ∞)).mdifferentiableAt
      (x := (1 : G)) (by simp)
    have hslice : m ∘ (fun y : E => (y, x)) = c ∘ (· * c.symm x) ∘ c.symm := rfl
    have h₁ := hmx.1.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)
    have h₂ := mfderiv_comp_apply_of_eq (x := p) (y := (1 : G))
      (hc.comp_of_eq (x := (1 : G)) hr (one_mul _)) hcs hs (A x v)
    have h₃ := mfderiv_comp_apply_of_eq (x := (1 : G)) (y := c.symm x) hc hr (one_mul _) (A x v)
    have h₄ := h₁.fderiv
    rw [hslice, ← mfderiv_eq_fderiv] at h₄
    change (mfderivWithin 𝓘(ℝ, E) I c.symm (Set.range I) x).inverse
      (mulInvariantVectorField v (c.symm x)) = _
    rw [hchart hx, mulInvariantVectorField_eq_right G E v]
    rw [hp] at h₂
    have h₂' := h₂.trans h₃
    exact h₂'.symm.trans (DFunLike.congr_fun h₄ (A x v))
  have hW : W =ᶠ[𝓝 p] fun x => fderiv ℝ m (x, p) (0, w) := by
    filter_upwards [hn, hnear] with x hx hmx
    have hc : MDifferentiableAt I 𝓘(ℝ, E) c (c.symm x) :=
      mdifferentiableAt_extChartAt (x := (1 : G)) (by
        rw [← extChartAt_source (I := I)]
        exact c.map_target hx)
    have hl := (contMDiff_mul_left (a := c.symm x) (I := I) (n := ∞)).mdifferentiableAt
      (x := (1 : G)) (by simp)
    have hslice : m ∘ Prod.mk x = c ∘ (c.symm x * ·) ∘ c.symm := rfl
    have h₁ := hmx.2.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)
    have h₂ := mfderiv_comp_apply_of_eq (x := p) (y := (1 : G))
      (hc.comp_of_eq (x := (1 : G)) hl (mul_one _)) hcs hs w
    have h₃ := mfderiv_comp_apply_of_eq (x := (1 : G)) (y := c.symm x) hc hl (mul_one _) w
    have h₄ := h₁.fderiv
    rw [hslice, ← mfderiv_eq_fderiv] at h₄
    change (mfderivWithin 𝓘(ℝ, E) I c.symm (Set.range I) x).inverse
      (mulInvariantVectorField w (c.symm x)) = _
    rw [hchart hx]
    rw [hp] at h₂
    have h₂' := h₂.trans h₃
    change mfderiv I 𝓘(ℝ, E) c (c.symm x) (mfderiv I I (c.symm x * ·) 1 w) = _
    exact h₂'.symm.trans (DFunLike.congr_fun h₄ w)
  have hbase (u : GroupLieAlgebra I G) :
      VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm (mulInvariantVectorField u) (Set.range I) p = u := by
    rw [VectorField.mpullbackWithin_apply, hs, mfderivWithin_range_extChartAt_symm]
    change (ContinuousLinearMap.id ℝ E).inverse (mulInvariantVectorField (I := I) u (1 : G)) = u
    rw [ContinuousLinearMap.inverse_id]
    change mfderiv I I ((1 : G) * ·) 1 u = u
    rw [show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
    rfl
  have hb := lieBracket_eq_fderiv_of_mul_chart E hm hA hAone hR hV hW (hbase v) (hbase w)
  rw [hdA] at hb
  rw [GroupLieAlgebra.bracket_def, VectorField.mlieBracket, VectorField.mlieBracketWithin_apply,
    mfderiv_extChartAt_self]
  change (ContinuousLinearMap.id ℝ E).inverse
    (VectorField.lieBracketWithin ℝ V W (c.symm ⁻¹' Set.univ ∩ Set.range I) p) = _
  rw [ContinuousLinearMap.inverse_id]
  change VectorField.lieBracketWithin ℝ V W (c.symm ⁻¹' Set.univ ∩ Set.range I) p =
    -(show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E →L[ℝ] E) Ad (1 : G) w) v
  simpa only [Set.preimage_univ, Set.univ_inter, ModelWithCorners.range_eq_univ,
    VectorField.lieBracketWithin_univ] using! hb



private theorem lieBracket_eq_zero_of_adjoint_fixed (v w : GroupLieAlgebra (𝓘(ℝ, E)) G)
    (hv : ∀ g : G, adjoint G E g v = v) : ⁅v, w⁆ = 0 := by
  let I := 𝓘(ℝ, E)
  let A : G → E →L[ℝ] E := fun g => mfderivAtOne G E (MulAut.conj g)
  have hA : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) A (1 : G) :=
    (contMDiff_adjoint G E).mdifferentiableAt (by simp)
  let u : E := v
  let eval : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E u
  have hEval : MDifferentiableAt 𝓘(ℝ, E →L[ℝ] E) 𝓘(ℝ, E) eval (A 1) :=
    (eval.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero
  have hd := mfderiv_comp_apply (x := (1 : G)) hEval hA w
  have he : eval ∘ A = fun _ : G => u := funext hv
  have heval : (show (E →L[ℝ] E) →L[ℝ] E from
      mfderiv 𝓘(ℝ, E →L[ℝ] E) 𝓘(ℝ, E) eval (A 1)) = eval := by
    rw [mfderiv_eq_fderiv]
    exact eval.hasFDerivAt.fderiv
  have hzero : (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) (eval ∘ A) (1 : G)) = 0 := by
    rw [he]
    exact mfderiv_const
  let T : E →L[ℝ] (E →L[ℝ] E) := mfderiv I 𝓘(ℝ, E →L[ℝ] E) A (1 : G)
  have hpoint : (0 : E) = eval (T w) := calc
    _ = (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) (eval ∘ A) (1 : G)) w :=
      (DFunLike.congr_fun hzero (w : E)).symm
    _ = (show (E →L[ℝ] E) →L[ℝ] E from
        mfderiv 𝓘(ℝ, E →L[ℝ] E) 𝓘(ℝ, E) eval (A 1)) (T w) := hd
    _ = _ := DFunLike.congr_fun heval (T w)
  rw [lieBracket_eq_neg_mfderiv_adjoint G E v w]
  exact neg_eq_zero.mpr hpoint.symm

private theorem trivial_adjoint_fixed_of_semisimple (h : IsSemisimpleLieGroup G E)
    (v : E) (hv : ∀ g : G, adjoint G E g v = v) : v = 0 := by
  let I := 𝓘(ℝ, E)
  let _ : LieGroup I (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : LieGroup I 3 G)
  let _ : LieAlgebra.HasTrivialRadical ℝ (GroupLieAlgebra I G) := h
  let _ : Module.Finite ℝ (GroupLieAlgebra I G) := inferInstanceAs (Module.Finite ℝ E)
  let x : GroupLieAlgebra I G := v
  have hz : LieDerivation.ad ℝ (GroupLieAlgebra I G) x = 0 := by
    ext y
    change (↑(LieDerivation.ad ℝ (GroupLieAlgebra I G) x) :
      Module.End ℝ (GroupLieAlgebra I G)) y = 0
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply]
    exact lieBracket_eq_zero_of_adjoint_fixed G E x y hv
  exact (LieDerivation.IsKilling.ad_apply_eq_zero_iff ℝ (GroupLieAlgebra I G) x).mp hz

private theorem exists_curve_mem_centralizer_of_adjoint_fixed (S : Set G) (v : E)
    (hfixed : ∀ a ∈ S, adjoint G E a v = v) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1 = v ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ identityComponent (Subgroup.centralizer S) := by
  let I := 𝓘(ℝ, E)
  letI : LieGroup I (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : LieGroup I 3 G)
  let V (g : G) : TangentSpace I g := mulInvariantVectorField v g
  have hV := (contMDiff_mulInvariantVectorField (I := I) (G := G) v).of_le
    (m := 1) (by simp [minSmoothness_of_isRCLikeNormedField])
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0) (hV.contMDiffAt (x := (1 : G)))
  have hd := hγ.hasMFDerivAt
  refine ⟨γ, hγ0, hd.mdifferentiableAt, ?_, ?_⟩
  · rw [hd.mfderiv]
    change (1 : ℝ) • mulInvariantVectorField (I := I) (G := G) v (γ 0) = v
    rw [hγ0]
    have hl : (fun x : G => (1 : G) * x) = id := funext one_mul
    change (1 : ℝ) • mfderivAtOne G E (fun x : G => 1 * x) v = v
    rw [one_smul, hl]
    unfold mfderivAtOne
    erw [mfderiv_id]
    rfl
  obtain ⟨ε, hε, hγI⟩ := isMIntegralCurveAt_iff'.mp hγ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hγI
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hconj (a : G) (ha : a ∈ S) :
      Set.EqOn ((MulAut.conj a : G → G) ∘ γ) γ (Set.Ioo (-ε) ε) := by
    let c : G ≃* G := MulAut.conj a
    have hcurve : IsMIntegralCurveOn ((c : G → G) ∘ γ) V (Set.Ioo (-ε) ε) := by
      intro t ht
      have hc : MDifferentiableAt I I (c : G → G) (γ t) :=
        (contMDiff_conjugation G E a).mdifferentiableAt (by simp)
      have hcomp := hc.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγI t ht)
      have he : (mfderiv I I c (γ t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (V (c (γ t))) := by
        apply ContinuousLinearMap.ext
        intro r
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
        change r • mfderiv I I (MulAut.conj a : G → G) (γ t)
          (mulInvariantVectorField (I := I) v (γ t)) =
          r • mulInvariantVectorField (I := I) v (MulAut.conj a (γ t))
        rw [mfderiv_conj_mulInvariantVectorField G E a (γ t) v, hfixed a ha]
      erw [he] at hcomp
      exact hcomp
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hV hcurve hγI (by
      change c (γ 0) = γ 0
      rw [hγ0, map_one])
  let C := Subgroup.centralizer S
  have hmem (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : γ t ∈ C := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have h : a * γ t * a⁻¹ = γ t := hconj a ha ht
    exact mul_inv_eq_iff_eq_mul.mp h
  let i (t : Set.Ioo (-ε) ε) : C := ⟨γ t, hmem t t.property⟩
  have hi : Continuous i := by
    apply Continuous.subtype_mk
    apply continuousOn_iff_continuous_domRestrict.mp
    exact fun t ht => (hγI t ht).continuousWithinAt
  let _ : ConnectedSpace (Set.Ioo (-ε) ε) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (h0.1.trans h0.2))
  have hconn := isConnected_range hi
  have h1 : (1 : C) ∈ Set.range i := ⟨⟨0, h0⟩, Subtype.ext (by exact hγ0)⟩
  filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
  exact ⟨i ⟨t, ht⟩, hconn.subset_connectedComponent h1 ⟨⟨t, ht⟩, rfl⟩, rfl⟩

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem square_chart_at_one :
    let c := extChartAt (𝓘(ℝ, E)) (1 : G)
    let f : E → E := fun y => c (c.symm y * c.symm y)
    ContDiffAt ℝ ∞ f (c 1) ∧
      HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) (c 1) ∧
      ∀ᶠ x in 𝓝 (1 : G), (3 / 2 : ℝ) * ‖c x - c 1‖ ≤ ‖c (x * x) - c 1‖ := by
  let square : G → G := fun x => x * x
  let multiplication : G × G → G := fun x => x.1 * x.2
  let diagonal : G → G × G := fun x => (x, x)
  have hm : MDifferentiableAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E))
      multiplication ((1 : G), (1 : G)) :=
    ((contMDiff_mul (𝓘(ℝ, E)) ∞ : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E))
      ∞ multiplication).mdifferentiableAt (by simp))
  have hd : MDifferentiableAt (𝓘(ℝ, E)) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) diagonal
      (1 : G) := mdifferentiableAt_id.prodMk mdifferentiableAt_id
  have hss : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ square (1 : G) :=
    (contMDiff_mul (𝓘(ℝ, E)) ∞).contMDiffAt.comp (1 : G)
      (contMDiffAt_id.prodMk contMDiffAt_id)
  have hs := hss.mdifferentiableAt (by simp)
  have hs' : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) square (1 : G) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (multiplication ∘ diagonal) (1 : G) = _
    rw [mfderiv_comp (1 : G) (f := diagonal) hm hd]
    ext v
    rw [ContinuousLinearMap.comp_apply, show diagonal = (fun x : G => (id x, id x)) from rfl,
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id]
    change mfderiv ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) multiplication
      ((1 : G), (1 : G)) _ = _
    rw [mfderiv_prod_eq_add_apply hm]
    simp only [mfderiv_id]
    change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun z : G => z * 1) (1 : G) v +
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun z : G => 1 * z) (1 : G) v = (2 : ℝ) • v
    rw [show (fun z : G => z * 1) = id from funext mul_one,
      show (fun z : G => 1 * z) = id from funext one_mul]
    simp only [mfderiv_id, two_smul]
    rfl
  let c := extChartAt (𝓘(ℝ, E)) (1 : G)
  let f : E → E := fun y => c (square (c.symm y))
  have hc1 : (1 : G) ∈ c.source := mem_extChartAt_source _
  have hc : ContinuousAt c (1 : G) := continuousAt_extChartAt _
  have hf : HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) (c 1) := by
    have h := hs.hasMFDerivAt.2
    simp only [hs', square, writtenInExtChartAt, Function.comp_def,
      ModelWithCorners.range_eq_univ, mul_one] at h
    exact h.hasFDerivAt_of_univ
  have hf1 : f (c 1) = c 1 := by
    dsimp [f]
    rw [c.left_inv hc1]
    simp [square]
  have hbound := hf.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsource : c.source ∈ 𝓝 (1 : G) := extChartAt_source_mem_nhds _
  have hexpand : ∀ᶠ x in 𝓝 (1 : G),
      (3 / 2 : ℝ) * ‖c x - c 1‖ ≤ ‖c (square x) - c 1‖ := by
    filter_upwards [hc.eventually hbound, hsource] with x hx hxc
    change ‖f (c x) - f (c 1) -
      ((2 : ℝ) • ContinuousLinearMap.id ℝ E) (c x - c 1)‖ ≤ _ at hx
    have hfx : f (c x) = c (square x) := by
      dsimp [f]
      rw [c.left_inv hxc]
    rw [hf1, hfx, smul_apply, ContinuousLinearMap.id_apply] at hx
    have htriangle :
        ‖(2 : ℝ) • (c x - c 1)‖ ≤
          ‖(2 : ℝ) • (c x - c 1) - (c (square x) - c 1)‖ + ‖c (square x) - c 1‖ := by
      convert norm_add_le ((2 : ℝ) • (c x - c 1) - (c (square x) - c 1))
        (c (square x) - c 1) using 1
      rw [sub_add_cancel]
    rw [norm_sub_rev, norm_smul] at htriangle
    norm_num at htriangle
    linarith
  refine ⟨?_, hf, hexpand⟩
  simpa only [f, c, square, Function.comp_def, mul_one,
    ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hss).2

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem no_small_subgroups :
    ∃ U : Set G, U ∈ 𝓝 (1 : G) ∧
      ∀ K : Subgroup G, (K : Set G) ⊆ U → K = ⊥ := by
  let square : G → G := fun x => x * x
  let c := extChartAt (𝓘(ℝ, E)) (1 : G)
  have hc1 : (1 : G) ∈ c.source := mem_extChartAt_source _
  have hc : ContinuousAt c (1 : G) := continuousAt_extChartAt _
  have hsource : c.source ∈ 𝓝 (1 : G) := extChartAt_source_mem_nhds _
  have hexpand := (square_chart_at_one G E).2.2
  let U : Set G := c.source ∩ {x | ‖c x - c 1‖ < 1} ∩
    {x | (3 / 2 : ℝ) * ‖c x - c 1‖ ≤ ‖c (square x) - c 1‖}
  have hball : {x : G | ‖c x - c 1‖ < 1} ∈ 𝓝 (1 : G) := by
    rw [show {x : G | ‖c x - c 1‖ < 1} = c ⁻¹' Metric.ball (c 1) 1 by
      ext x; simp [Metric.mem_ball, dist_eq_norm]]
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  refine ⟨U, Filter.inter_mem (Filter.inter_mem hsource hball) hexpand, ?_⟩
  intro K hK
  apply (Subgroup.eq_bot_iff_forall K).mpr
  intro x hx
  have hxU := hK hx
  by_contra hne
  have hnpos : 0 < ‖c x - c 1‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hne ?_)
    exact c.injOn hxU.1.1 hc1 heq
  have hiter : ∀ n : ℕ, square^[n] x ∈ K := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact K.mul_mem ih ih
  have hgrowth : ∀ n : ℕ,
      (3 / 2 : ℝ) ^ n * ‖c x - c 1‖ ≤ ‖c (square^[n] x) - c 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hK (hiter n)).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖c x - c 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  exact (not_lt_of_ge ((div_lt_iff₀ hnpos).mp hn).le)
    ((hgrowth n).trans_lt (hK (hiter n)).1.2)

open Filter in
private theorem square_root_at_one :
    ∃ r : G → G, Tendsto r (𝓝 1) (𝓝 1) ∧
      (∀ᶠ x in 𝓝 (1 : G), r x * r x = x) ∧
      ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧ Set.InjOn (fun x => x * x) V := by
  let c := extChartAt (𝓘(ℝ, E)) (1 : G)
  let f : E → E := fun y => c (c.symm y * c.symm y)
  obtain ⟨hd, hf, _⟩ := square_chart_at_one G E
  change ContDiffAt ℝ ∞ f (c 1) at hd
  change HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) (c 1) at hf
  let L : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E (2 : ℝ) (by norm_num)).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] E) = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    ext v
    rfl
  have hfL : HasFDerivAt f (L : E →L[ℝ] E) (c 1) := hL.symm ▸ hf
  let e := hd.toOpenPartialHomeomorph f hfL (by simp)
  have he : (e : E → E) = f := rfl
  have hc1 : (1 : G) ∈ c.source := mem_extChartAt_source _
  have hf1 : f (c 1) = c 1 := by
    dsimp [f]
    rw [c.left_inv hc1, mul_one]
  have he1 : c 1 ∈ e.source := hd.mem_toOpenPartialHomeomorph_source hfL (by simp)
  have he2 : c 1 ∈ e.target := by
    rw [← hf1, ← he]
    exact e.map_source he1
  have hes : e.symm (c 1) = c 1 := by
    nth_rw 1 [← hf1, ← he]
    exact e.left_inv he1
  have hc : Tendsto c (𝓝 (1 : G)) (𝓝 (c 1)) :=
    (continuousAt_extChartAt (1 : G)).tendsto
  have hcs : c.source ∈ 𝓝 (1 : G) := extChartAt_source_mem_nhds _
  have ht : Tendsto (fun x => e.symm (c x)) (𝓝 (1 : G)) (𝓝 (c 1)) :=
    hes ▸ (e.continuousAt_symm he2).tendsto.comp hc
  let r (x : G) := c.symm (e.symm (c x))
  have hr : Tendsto r (𝓝 1) (𝓝 1) := by
    have hv : Tendsto c.symm (𝓝 (c 1)) (𝓝 (c.symm (c 1))) :=
      (continuousAt_extChartAt_symm (1 : G)).tendsto
    rw [c.left_inv hc1] at hv
    exact hv.comp ht
  refine ⟨r, hr, ?_, c.source ∩ c ⁻¹' e.source, Filter.inter_mem hcs
    (hc.eventually (e.open_source.mem_nhds he1)), ?_⟩
  · have hrr : Tendsto (fun x => r x * r x) (𝓝 1) (𝓝 1) := by
      simpa only [mul_one] using hr.mul hr
    filter_upwards [hcs, hc.eventually (e.open_target.mem_nhds he2),
      hrr.eventually hcs] with x hx hxe hxr
    apply c.injOn hxr hx
    change f (e.symm (c x)) = c x
    rw [← he]
    exact e.right_inv hxe
  · intro x hx y hy hxy
    apply c.injOn hx.1 hy.1
    apply e.injOn hx.2 hy.2
    rw [he]
    change c (c.symm (c x) * c.symm (c x)) = c (c.symm (c y) * c.symm (c y))
    change x * x = y * y at hxy
    rw [c.left_inv hx.1, c.left_inv hy.1, hxy]

omit E [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
  [IsTopologicalGroup G] in
private theorem commutator_zpow_left_of_commute {b y : G}
    (h : Commute b ⁅b, y⁆) (m : ℤ) : ⁅b ^ m, y⁆ = ⁅b, y⁆ ^ m := by
  have hpow (n : ℕ) : ⁅b ^ n, y⁆ = ⁅b, y⁆ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, commutatorElement_mul_left_eq_conj_mul, ih, (h.pow_left n).eq]
      simp [mul_assoc, pow_succ']
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, commutatorElement_inv_left, ← commutatorElement_inv, hpow,
      ((((h.pow_left (n + 1)).pow_right (n + 1)).inv_left).inv_right).eq]
    simp [mul_assoc]

omit E [T2Space G] [SecondCountableTopology G] [ConnectedSpace G] in
private theorem compact_commutes_with_connected
    {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (hsmall : ∀ K : Subgroup G, (K : Set G) ⊆ U → K = ⊥)
    {H S T : Subgroup G} (hH : Group.IsNilpotent H)
    (hS : IsCompact (S : Set G)) (hT : IsConnected (T : Set G))
    (hSH : S ≤ H) (hTH : T ≤ H) : ∀ b ∈ S, ∀ x ∈ T, Commute b x := by
  intro b hb
  let δ : G → G := fun y => ⁅b, y⁆
  have hδ : Continuous δ := by
    simp only [δ, commutatorElement_def]
    fun_prop
  have hδ1 : δ 1 = 1 := commutatorElement_one_right b
  have hW : ∀ᶠ y in 𝓝 (1 : G), ∀ c ∈ S, ⁅c, y⁆ ∈ U := by
    apply hS.eventually_forall_of_forall_eventually
    intro c _
    have hc : Continuous fun z : G × G => ⁅z.2, z.1⁆ := by
      simp only [commutatorElement_def]
      fun_prop
    apply hc.continuousAt (x := (1, c))
    simpa only [commutatorElement_one_right] using hU
  have hstep {y : G} (hy : ∀ c ∈ S, ⁅c, y⁆ ∈ U) (hy' : δ (δ y) = 1) : δ y = 1 := by
    have hcomm : Commute b ⁅b, y⁆ := commutatorElement_eq_one_iff_commute.mp hy'
    have heq : Subgroup.zpowers (δ y) = ⊥ := by
      apply hsmall
      rw [Subgroup.coe_zpowers]
      rintro _ ⟨m, rfl⟩
      change ⁅b, y⁆ ^ m ∈ U
      rw [← commutator_zpow_left_of_commute G hcomm m]
      exact hy _ (S.zpow_mem hb m)
    have hym : δ y ∈ Subgroup.zpowers (δ y) := Subgroup.mem_zpowers _
    simpa only [heq, Subgroup.mem_bot] using hym
  have hevent (n : ℕ) : ∀ᶠ y in 𝓝 (1 : G), (δ^[n]) y = 1 → δ y = 1 := by
    induction n with
    | zero => exact Filter.Eventually.of_forall fun y hy => by rw [show y = 1 from hy, hδ1]
    | succ n ih =>
      have hi : ∀ᶠ y in 𝓝 (1 : G), (δ^[n]) (δ y) = 1 → δ (δ y) = 1 := by
        have ht := hδ.continuousAt (x := (1 : G))
        change Filter.Tendsto δ (𝓝 (1 : G)) (𝓝 (δ 1)) at ht
        rw [hδ1] at ht
        exact ht.eventually ih
      filter_upwards [hW, hi] with y hy hy' hn
      rw [Function.iterate_succ_apply] at hn
      exact hstep hy (hy' hn)
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp hH
  let C := (Subgroup.centralizer ({b} : Set G)).subgroupOf T
  have hC : (C : Set T) ∈ 𝓝 (1 : T) := by
    have hf : Filter.Tendsto (Subtype.val : T → G) (𝓝 (1 : T)) (𝓝 (1 : G)) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hf.eventually (hevent n)] with x hx
    change (x : G) ∈ Subgroup.centralizer ({b} : Set G)
    apply Subgroup.mem_centralizer_iff_commutator_eq_one.mpr
    intro c hc
    rw [Set.mem_singleton_iff.mp hc]
    have ht := iterate_commutator_mem_lowerCentralSeries G (hSH hb) (hTH x.property) n
    rw [hn, Subgroup.mem_bot] at ht
    exact hx ht
  let _ : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT
  have ho : IsOpen (C : Set T) := C.isOpen_of_mem_nhds hC
  have hcl : IsClopen (C : Set T) := ⟨C.isClosed_of_isOpen ho, ho⟩
  have hfull := hcl.eq_univ ⟨(1 : T), C.one_mem⟩
  intro x hx
  have hxC : (⟨x, hx⟩ : T) ∈ C := by
    change (⟨x, hx⟩ : T) ∈ (C : Set T)
    rw [hfull]
    exact Set.mem_univ _
  exact Subgroup.mem_centralizer_iff.mp hxC b rfl

omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem centralizer_chart_linear_estimate (a : G) {ε : ℝ} (hε : 0 < ε) :
    let c := extChartAt (𝓘(ℝ, E)) (1 : G)
    ∀ᶠ x in 𝓝 (1 : G), Commute a x →
      ‖adjointDifference G E a (c x - c 1)‖ ≤ ε * ‖c x - c 1‖ := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I (1 : G)
  let δ : G → G := fun x => ⁅a, x⁆
  let f : E → E := fun y => c (δ (c.symm y))
  let D : E →L[ℝ] E := mfderiv I I δ (1 : G)
  have hδ1 : δ 1 = 1 := commutatorElement_one_right a
  have hf : HasFDerivAt f D (c 1) := by
    have h := (differentiableAt_commutator_left G E a).hasMFDerivAt.2
    simp only [commutatorElement_one_right, writtenInExtChartAt, Function.comp_def,
      ModelWithCorners.range_eq_univ] at h
    exact h.hasFDerivAt_of_univ
  have hf1 : f (c 1) = c 1 := by
    dsimp [f]
    rw [c.left_inv (mem_extChartAt_source _), hδ1]
  have hbound := hf.isLittleO.bound hε
  change ∀ᶠ x in 𝓝 (1 : G), Commute a x →
    ‖adjointDifference G E a (c x - c 1)‖ ≤ ε * ‖c x - c 1‖
  have hc : ContinuousAt c (1 : G) := continuousAt_extChartAt _
  have hsource : c.source ∈ 𝓝 (1 : G) := extChartAt_source_mem_nhds _
  filter_upwards [hc.eventually hbound, hsource] with x hx hxc hax
  have hfx : f (c x) = c 1 := by
    dsimp [f]
    rw [c.left_inv hxc]
    exact congrArg c (commutatorElement_eq_one_iff_mul_comm.mpr hax.eq)
  change ‖f (c x) - f (c 1) - D (c x - c 1)‖ ≤ ε * ‖c x - c 1‖ at hx
  have hD : D.toLinearMap = adjointDifference G E a := adjoint_sub_one_eq_derivative G E a
  rw [← hD]
  change ‖D (c x - c 1)‖ ≤ ε * ‖c x - c 1‖
  simpa only [hfx, hf1, sub_self, zero_sub, norm_neg] using hx

open Filter in
omit [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
private theorem mul_chart_linear_estimate {ε : ℝ} (hε : 0 < ε) :
    let c := extChartAt (𝓘(ℝ, E)) (1 : G)
    ∀ᶠ p in 𝓝 ((1 : G), (1 : G)),
      ‖(c (p.1 * p.2) - c 1) - ((c p.1 - c 1) + (c p.2 - c 1))‖ ≤
        ε * (‖c p.1 - c 1‖ + ‖c p.2 - c 1‖) := by
  let I := 𝓘(ℝ, E)
  let c := extChartAt I (1 : G)
  let m : G × G → G := fun p => p.1 * p.2
  let f : E × E → E := fun p => c (c.symm p.1 * c.symm p.2)
  let L : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
  have hm : MDifferentiableAt (I.prod I) I m ((1 : G), (1 : G)) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  have hm1 : m (1, 1) = 1 := one_mul 1
  have hL : mfderiv (I.prod I) I m (1, 1) = L := by
    ext p : 1
    rw [mfderiv_prod_eq_add_apply hm]
    change mfderiv I I (fun x : G => x * 1) 1 p.1 +
      mfderiv I I (fun x : G => 1 * x) 1 p.2 = p.1 + p.2
    rw [show (fun x : G => x * 1) = id from funext mul_one,
      show (fun x : G => 1 * x) = id from funext one_mul]
    simp only [mfderiv_id]
    rfl
  have hf : HasFDerivAt f L (c 1, c 1) := by
    have h := hm.hasMFDerivAt.2
    rw [hL] at h
    simp only [writtenInExtChartAt, Function.comp_def, ModelWithCorners.range_eq_univ,
      extChartAt_prod] at h
    rw [hm1] at h
    exact h.hasFDerivAt_of_univ
  have hsrc : c.source ∈ 𝓝 (1 : G) := extChartAt_source_mem_nhds _
  have hc : ContinuousAt c (1 : G) := continuousAt_extChartAt _
  have hpair : Tendsto (fun p : G × G => (c p.1, c p.2))
      (𝓝 ((1 : G), (1 : G))) (𝓝 (c 1, c 1)) :=
    (hc.tendsto.comp (continuousAt_fst (p := ((1 : G), (1 : G))))).prodMk_nhds
      (hc.tendsto.comp (continuousAt_snd (p := ((1 : G), (1 : G)))))
  have hf1 : f (c 1, c 1) = c 1 := by
    dsimp [f]
    rw [c.left_inv (mem_extChartAt_source _), one_mul]
  filter_upwards [hpair.eventually (hf.isLittleO.bound hε),
    continuousAt_fst.eventually hsrc, continuousAt_snd.eventually hsrc] with p hp hp₁ hp₂
  have hfp : f (c p.1, c p.2) = c (p.1 * p.2) := by
    dsimp [f]
    rw [c.left_inv hp₁, c.left_inv hp₂]
  change ‖f (c p.1, c p.2) - f (c 1, c 1) -
    ((c p.1 - c 1) + (c p.2 - c 1))‖ ≤
      ε * max ‖c p.1 - c 1‖ ‖c p.2 - c 1‖ at hp
  rw [hfp, hf1] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) hε.le)

open Filter in
omit [ConnectedSpace G] in
private theorem relative_nhds_of_common_centralizer_tangents (S : Set G) (A C : Subgroup G)
    (hAC : A ≤ C) (hA : IsClosed (A : Set G))
    (hC : C ≤ Subgroup.centralizer S)
    (htangent : ∀ v : E, (∀ a ∈ S, v ∈ (adjointDifference G E a).ker) →
      ∃ γ : ℝ → G, γ 0 = 1 ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1 = v ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ A) :
    (A.subgroupOf C : Set C) ∈ 𝓝 (1 : C) := by
  let c := extChartAt (𝓘(ℝ, E)) (1 : G)
  let d (x : G) := c x - c 1
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hc1 : (1 : G) ∈ c.source := mem_extChartAt_source _
  have hc : ContinuousAt c (1 : G) := continuousAt_extChartAt _
  obtain ⟨K, hKn, hKc, hK⟩ := local_compact_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))
  by_contra hn
  have hcl : (1 : G) ∈ closure (K ∩ ((C : Set G) \ A)) := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    by_contra hempty
    apply hn
    apply (mem_nhds_subtype (C : Set G) (1 : C) _).mpr
    refine ⟨V ∩ K, Filter.inter_mem hV hKn, ?_⟩
    intro x hx
    by_contra hxa
    apply hempty
    exact ⟨x, hx.1, hx.2, x.property, hxa⟩
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.mp hcl
  let F (n : ℕ) : Set G := K ∩ {y | (x n)⁻¹ * y ∈ A}
  have hxF (n : ℕ) : x n ∈ F n := ⟨(hx n).1, by simp⟩
  have hmin (n : ℕ) : ∃ y ∈ F n, IsMinOn (fun z => ‖d z‖) (F n) y := by
    have hclosed : IsClosed {y | (x n)⁻¹ * y ∈ A} :=
      hA.preimage (continuous_const.mul continuous_id)
    refine (hK.inter_right hclosed).exists_isMinOn ⟨x n, hxF n⟩ ?_
    exact ((continuousOn_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).mono
      (fun z hz => hKc hz.1)).sub continuousOn_const |>.norm
  choose y hy hmin using hmin
  have hyC (n : ℕ) : y n ∈ C := by
    have hm := C.mul_mem (hx n).2.1 (hAC (hy n).2)
    rwa [mul_inv_cancel_left] at hm
  have hyn (n : ℕ) : y n ∉ A := by
    intro ha
    have hm := A.mul_mem (hy n).2 (A.inv_mem ha)
    rw [mul_inv_cancel_right] at hm
    exact (hx n).2.2 (A.inv_mem_iff.mp hm)
  have hyc (n : ℕ) : y n ∈ c.source := hKc (hy n).1
  have hpos (n : ℕ) : 0 < ‖d (y n)‖ := by
    apply norm_pos_iff.mpr
    intro hh
    exact hyn n ((c.injOn (hyc n) hc1 (sub_eq_zero.mp hh)).symm ▸ A.one_mem)
  have hxc : Tendsto (fun n => c (x n)) atTop (𝓝 (c 1)) := hc.tendsto.comp hxt
  have hxr : Tendsto (fun n => ‖d (x n)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [d, sub_self, norm_zero] using (hxc.sub_const (c 1)).norm
  have hyr : Tendsto (fun n => ‖d (y n)‖) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => hmin n (hxF n)) hxr
  have hychart : Tendsto (fun n => c (y n)) atTop (𝓝 (c 1)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_eq_norm] using hyr)
  have hyt : Tendsto y atTop (𝓝 (1 : G)) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) (1 : G)).tendsto.comp hychart
    rw [c.left_inv hc1] at h
    exact h.congr (fun n => c.left_inv (hyc n))
  let w (n : ℕ) := ‖d (y n)‖⁻¹ • d (y n)
  have hw (n : ℕ) : w n ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖d (y n)‖⁻¹ • d (y n)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨v, hv, φ, hφ, hwt⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact hw
  let r (n : ℕ) := ‖d (y (φ n))‖
  have hr (n : ℕ) : 0 < r n := hpos _
  have heq (n : ℕ) : r n • w (φ n) = d (y (φ n)) := smul_inv_smul₀ (hr n).ne' _
  have hyt' : Tendsto (y ∘ φ) atTop (𝓝 (1 : G)) := hyt.comp hφ.tendsto_atTop
  have hrt : Tendsto r atTop (𝓝 0) := hyr.comp hφ.tendsto_atTop
  have hvK : ∀ a ∈ S, v ∈ (adjointDifference G E a).ker := by
    intro a ha
    let D := adjointDifference G E a
    rw [LinearMap.mem_ker]
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    simp only [zero_add]
    have hlim : Tendsto (fun n => ‖D (w (φ n))‖) atTop (𝓝 ‖D v‖) :=
      (D.continuous_of_finiteDimensional.continuousAt.tendsto.comp hwt).norm
    apply le_of_tendsto hlim
    filter_upwards [hyt'.eventually (centralizer_chart_linear_estimate G E a hε)] with n hn
    have h := hn (Subgroup.mem_centralizer_iff.mp (hC (hyC (φ n))) a ha)
    change ‖D (d (y (φ n)))‖ ≤ ε * r n at h
    rwa [← heq n, map_smul, norm_smul, Real.norm_of_nonneg (hr n).le,
      mul_comm ε, mul_le_mul_iff_right₀ (hr n)] at h
  obtain ⟨γ, hγ0, hγd, hγv, hγA⟩ := htangent v hvK
  let z (n : ℕ) := γ (-r n)
  have hnt : Tendsto (fun n => -r n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using hrt.neg
  have hzt : Tendsto z atTop (𝓝 (1 : G)) :=
    hγ0 ▸ hγd.continuousAt.tendsto.comp hnt
  have hγ : HasFDerivAt (c ∘ γ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0) 0 := by
    have h := hγd.hasMFDerivAt.2
    simp only [hγ0, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq,
      ModelWithCorners.range_eq_univ] at h
    exact h.hasFDerivAt_of_univ
  have hzerr : ∀ᶠ n in atTop, ‖d (z n) + r n • v‖ ≤ (1 / 8 : ℝ) * r n := by
    let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0
    filter_upwards [hnt.eventually (hγ.isLittleO.bound (show (0 : ℝ) < 1 / 8 by norm_num))] with n hn
    change ‖c (z n) - c (γ 0) - L (-r n - 0)‖ ≤ (1 / 8 : ℝ) * ‖-r n - 0‖ at hn
    have hm : L (-r n) = -(r n • v) := by
      rw [map_neg, ← show r n • (1 : ℝ) = r n by rw [smul_eq_mul, mul_one],
        map_smul, show L 1 = v from hγv]
      rw [smul_eq_mul, mul_one]
    simp only [hγ0, sub_zero, hm, sub_neg_eq_add, norm_neg,
      Real.norm_of_nonneg (hr n).le] at hn
    exact hn
  have hwerr : ∀ᶠ n in atTop, ‖w (φ n) - v‖ < 1 / 8 := by
    simpa only [Metric.mem_ball, dist_eq_norm, Function.comp_apply] using
      hwt.eventually (Metric.ball_mem_nhds v (show (0 : ℝ) < 1 / 8 by norm_num))
  have hpair : Tendsto (fun n => (y (φ n), z n)) atTop (𝓝 ((1 : G), (1 : G))) :=
    hyt'.prodMk_nhds hzt
  have hprod : Tendsto (fun n => y (φ n) * z n) atTop (𝓝 (1 : G)) := by
    simpa only [mul_one, Function.comp_apply] using hyt'.mul hzt
  have hbad : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [hnt.eventually hγA, hprod.eventually hKn, hzerr, hwerr,
      hpair.eventually (mul_chart_linear_estimate G E (show (0 : ℝ) < 1 / 8 by norm_num))] with n hz hKp hze hwe hpe
    have hmin' : r n ≤ ‖d (y (φ n) * z n)‖ := by
      apply hmin (φ n)
      refine ⟨hKp, ?_⟩
      change (x (φ n))⁻¹ * (y (φ n) * z n) ∈ A
      rw [← mul_assoc]
      exact A.mul_mem (hy (φ n)).2 hz
    have hvn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hrn : ‖r n • v‖ = r n := by
      rw [norm_smul, Real.norm_of_nonneg (hr n).le, hvn, mul_one]
    have hzle : ‖d (z n)‖ ≤ (1 + 1 / 8 : ℝ) * r n := by
      have h := norm_sub_le (d (z n) + r n • v) (r n • v)
      rw [add_sub_cancel_right, hrn] at h
      linarith
    have hyle : ‖d (y (φ n)) - r n • v‖ ≤ (1 / 8 : ℝ) * r n := by
      rw [← heq, ← smul_sub, norm_smul, Real.norm_of_nonneg (hr n).le, mul_comm]
      exact mul_le_mul_of_nonneg_right hwe.le (hr n).le
    change ‖d (y (φ n) * z n) - (d (y (φ n)) + d (z n))‖ ≤
      (1 / 8 : ℝ) * (r n + ‖d (z n)‖) at hpe
    have hsum : ‖d (y (φ n)) + d (z n)‖ ≤ (1 / 4 : ℝ) * r n := by
      have h := norm_add_le (d (y (φ n)) - r n • v) (d (z n) + r n • v)
      rw [show d (y (φ n)) - r n • v + (d (z n) + r n • v) =
        d (y (φ n)) + d (z n) by abel] at h
      linarith
    have hfinal := norm_sub_le (d (y (φ n) * z n) - (d (y (φ n)) + d (z n)))
      (-(d (y (φ n)) + d (z n)))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hfinal
    linarith [hr n]
  obtain ⟨_, hf⟩ := hbad.exists
  exact hf

open Filter in
omit [ConnectedSpace G] in
private theorem relative_nhds_of_centralizer_tangents (a : G) (A C : Subgroup G)
    (hAC : A ≤ C) (hA : IsClosed (A : Set G))
    (hC : C ≤ Subgroup.centralizer ({a} : Set G))
    (htangent : ∀ v ∈ (adjointDifference G E a).ker,
      ∃ γ : ℝ → G, γ 0 = 1 ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1 = v ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ A) :
    (A.subgroupOf C : Set C) ∈ 𝓝 (1 : C) := by
  apply relative_nhds_of_common_centralizer_tangents G E {a} A C hAC hA hC
  exact fun v hv => htangent v (hv a rfl)

private theorem regular_elliptic_centralizer_component_commutes {a : G} {U : Set G}
    (hU : U ∈ 𝓝 a) (hell : ∀ x ∈ U, IsElliptic x)
    (hreg : ∀ x : G, Module.finrank ℝ ((adjointDifference G E a).maxGenEigenspace 0) ≤
      Module.finrank ℝ ((adjointDifference G E x).maxGenEigenspace 0)) :
    ∀ x ∈ identityComponent (Subgroup.centralizer ({a} : Set G)),
      ∀ y ∈ identityComponent (Subgroup.centralizer ({a} : Set G)), Commute x y := by
  let C := Subgroup.centralizer ({a} : Set G)
  let D := identityComponent C
  let A := D ⊓ Subgroup.centralizer (D : Set G)
  let V : Set G := {b | Commute a b →
    ∀ v ∈ (adjointDifference G E a).ker, adjoint G E b v = v}
  have hV : V ∈ 𝓝 (1 : G) := eventually_fixed_of_commute_regular G E hU hell hreg
  let S : Set G := {a} ∪ (V ∩ (C : Set G))
  have hclosed : IsClosed (A : Set G) := (isClosed_identityComponent
    (Set.isClosed_centralizer ({a} : Set G))).inter (Set.isClosed_centralizer (D : Set G))
  have hcurve : ∀ v ∈ (adjointDifference G E a).ker,
      ∃ γ : ℝ → G, γ 0 = 1 ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1 = v ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ A := by
    intro v hv
    have hf : ∀ b ∈ S, adjoint G E b v = v := by
      rintro b (hb | ⟨hbV, hbC⟩)
      · rw [Set.mem_singleton_iff.mp hb]
        exact sub_eq_zero.mp hv
      · exact hbV (Subgroup.mem_centralizer_iff.mp hbC a rfl) v hv
    obtain ⟨γ, hγ0, hγd, hγv, hγC⟩ := exists_curve_mem_centralizer_of_adjoint_fixed G E S v hf
    refine ⟨γ, hγ0, hγd, hγv, ?_⟩
    have hSC : Subgroup.centralizer S ≤ C := Subgroup.centralizer_le
      (Set.subset_union_left : ({a} : Set G) ⊆ S)
    have hSD : identityComponent (Subgroup.centralizer S) ≤ D :=
      le_identityComponent ((identityComponent_le _).trans hSC) (isConnected_identityComponent _)
    have hSA : Subgroup.centralizer S ≤ Subgroup.centralizer (D : Set G) :=
      (Subgroup.centralizer_le (Set.subset_union_right : V ∩ (C : Set G) ⊆ S)).trans
        (centralizer_le_of_targets_mem_nhds C hV)
    filter_upwards [hγC] with t ht
    exact ⟨hSD ht, hSA (identityComponent_le _ ht)⟩
  have hrel := relative_nhds_of_centralizer_tangents G E a A D inf_le_left hclosed
    (identityComponent_le C) hcurve
  let _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp (isConnected_identityComponent C)
  let B := A.subgroupOf D
  have ho : IsOpen (B : Set D) := B.isOpen_of_mem_nhds hrel
  have hall := (show IsClopen (B : Set D) from ⟨B.isClosed_of_isOpen ho, ho⟩).eq_univ
    ⟨(1 : D), B.one_mem⟩
  intro x hx y hy
  have hxB : (⟨x, hx⟩ : D) ∈ B := by
    change (⟨x, hx⟩ : D) ∈ (B : Set D)
    rw [hall]
    exact Set.mem_univ _
  exact (Subgroup.mem_centralizer_iff.mp hxB.2 y hy).symm

private theorem identityComponent_centralizer_nhds (a : G) :
    let C := Subgroup.centralizer ({a} : Set G)
    ((identityComponent C).subgroupOf C : Set C) ∈ 𝓝 (1 : C) := by
  let C := Subgroup.centralizer ({a} : Set G)
  apply relative_nhds_of_centralizer_tangents G E a (identityComponent C) C
    (identityComponent_le C) (isClosed_identityComponent (Set.isClosed_centralizer _)) le_rfl
  intro v hv
  exact exists_curve_mem_centralizer_of_adjoint_fixed G E {a} v (by
    intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    exact sub_eq_zero.mp hv)

open Filter in
private theorem roots_in_centralizer_component (a : G) :
    let D := identityComponent (Subgroup.centralizer ({a} : Set G))
    ∀ᶠ x : D in 𝓝 1, ∃ y : ℕ → D, Tendsto y atTop (𝓝 1) ∧
      ∀ n : ℕ, (y n) ^ (2 ^ n : ℕ) = x := by
  let C := Subgroup.centralizer ({a} : Set G)
  let D := identityComponent C
  let c := extChartAt (𝓘(ℝ, E)) (1 : G)
  obtain ⟨r, hr, hrsq, V, hV, hVi⟩ := square_root_at_one G E
  obtain ⟨W, hW, hWD⟩ := (mem_nhds_subtype (C : Set G) (1 : C)
    (D.subgroupOf C : Set C)).mp (identityComponent_centralizer_nhds G E a)
  have hconj : Tendsto (fun x => MulAut.conj a (r x)) (𝓝 (1 : G)) (𝓝 1) := by
    have hc : Continuous (MulAut.conj a : G → G) := IsTopologicalGroup.continuous_conj a
    have hcc : Tendsto (MulAut.conj a : G → G) (𝓝 (1 : G)) (𝓝 1) := by
      simpa only [map_one] using (hc.continuousAt (x := (1 : G))).tendsto
    change Tendsto ((MulAut.conj a : G → G) ∘ r) (𝓝 1) (𝓝 1)
    exact hcc.comp hr
  have hDr : ∀ᶠ x in 𝓝 (1 : G), x ∈ D → r x ∈ D := by
    filter_upwards [hr.eventually hV, hconj.eventually hV, hr.eventually hW, hrsq] with x hx hcx hw hs hd
    have hax : Commute a x := Subgroup.mem_centralizer_iff.mp (identityComponent_le C hd) a rfl
    have hfix : MulAut.conj a x = x := by
      rw [MulAut.conj_apply, hax.eq, mul_inv_cancel_right]
    have heq : MulAut.conj a (r x) = r x := hVi hcx hx (by
      change MulAut.conj a (r x) * MulAut.conj a (r x) = r x * r x
      rw [← map_mul, hs, hfix])
    have hc : r x ∈ C := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro b hb
      rw [Set.mem_singleton_iff.mp hb]
      exact mul_inv_eq_iff_eq_mul.mp (show a * r x * a⁻¹ = r x from heq)
    exact hWD (show (⟨r x, hc⟩ : C) ∈ Subtype.val ⁻¹' W from hw)
  have hcs : c.source ∈ 𝓝 (1 : G) := extChartAt_source_mem_nhds _
  have hs : ∀ᶠ x in 𝓝 (1 : G), r x ∈ c.source ∧
      r x * r x = x ∧ (x ∈ D → r x ∈ D) ∧
      ‖c (r x) - c 1‖ ≤ (2 / 3 : ℝ) * ‖c x - c 1‖ := by
    filter_upwards [hr.eventually hcs, hrsq, hDr, hr.eventually (square_chart_at_one G E).2.2]
      with x hsrc hsq hd hex
    refine ⟨hsrc, hsq, hd, ?_⟩
    change (3 / 2 : ℝ) * ‖c (r x) - c 1‖ ≤ ‖c (r x * r x) - c 1‖ at hex
    rw [hsq] at hex
    linarith
  have h1c : (1 : G) ∈ c.source := mem_extChartAt_source _
  have hsymm : Tendsto c.symm (𝓝 (c 1)) (𝓝 (1 : G)) := by
    have h : Tendsto c.symm (𝓝 (c 1)) (𝓝 (c.symm (c 1))) :=
      (continuousAt_extChartAt_symm (1 : G)).tendsto
    rw [c.left_inv h1c] at h
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hsymm.eventually hs)
  have hs' (x : G) (hxc : x ∈ c.source) (hxε : ‖c x - c 1‖ < ε) :
      r x ∈ c.source ∧ r x * r x = x ∧ (x ∈ D → r x ∈ D) ∧
        ‖c (r x) - c 1‖ ≤ (2 / 3 : ℝ) * ‖c x - c 1‖ := by
    have h := hball (show c x ∈ Metric.ball (c 1) ε from by
      simpa only [Metric.mem_ball, dist_eq_norm] using hxε)
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, c.left_inv hxc] using h
  have hU : ∀ᶠ x : D in 𝓝 (1 : D), (x : G) ∈ c.source ∧ ‖c x - c 1‖ < ε := by
    have hcv : Tendsto ((↑) : D → G) (𝓝 (1 : D)) (𝓝 (1 : G)) :=
      continuous_subtype_val.continuousAt.tendsto
    have hb : Tendsto (fun x : D => c x) (𝓝 (1 : D)) (𝓝 (c 1)) :=
      (continuousAt_extChartAt (1 : G)).tendsto.comp hcv
    filter_upwards [hcv.eventually hcs, hb.eventually (Metric.ball_mem_nhds (c 1) hε)] with x hx hb
    exact ⟨hx, by simpa only [Metric.mem_ball, dist_eq_norm] using hb⟩
  filter_upwards [hU] with x hx
  let z (n : ℕ) := r^[n] (x : G)
  have hiter (n : ℕ) : z n ∈ c.source ∧ z n ∈ D ∧ ‖c (z n) - c 1‖ < ε ∧
      ‖c (z n) - c 1‖ ≤ (2 / 3 : ℝ) ^ n * ‖c x - c 1‖ ∧
      z n ^ (2 ^ n : ℕ) = (x : G) := by
    induction n with
    | zero => exact ⟨hx.1, x.property, hx.2, by simp [z], by simp [z]⟩
    | succ n ih =>
      rw [show z (n + 1) = r (z n) from Function.iterate_succ_apply' r n _]
      obtain ⟨hsrc, hsquare, hD, hc⟩ := hs' (z n) ih.1 ih.2.2.1
      change r (z n) ∈ c.source ∧ r (z n) ∈ D ∧ ‖c (r (z n)) - c 1‖ < ε ∧
        ‖c (r (z n)) - c 1‖ ≤ (2 / 3 : ℝ) ^ (n + 1) * ‖c x - c 1‖ ∧
        r (z n) ^ (2 ^ (n + 1) : ℕ) = (x : G)
      refine ⟨hsrc, hD ih.2.1, ?_, ?_, ?_⟩
      · have hnon := norm_nonneg (c (z n) - c 1)
        linarith [ih.2.2.1]
      · rw [pow_succ', mul_assoc]
        exact hc.trans (mul_le_mul_of_nonneg_left ih.2.2.2.1 (by norm_num))
      · rw [pow_succ', pow_mul, pow_two, hsquare]
        exact ih.2.2.2.2
  let y (n : ℕ) : D := ⟨z n, (hiter n).2.1⟩
  refine ⟨y, ?_, fun n => Subtype.ext (hiter n).2.2.2.2⟩
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (2 / 3 : ℝ) < 1 by norm_num)).mul_const ‖c x - c 1‖
  rw [zero_mul] at hpow
  have hzt : Tendsto (fun n => c (z n)) atTop (𝓝 (c 1)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hiter n).2.2.2.1) hpow)
  have hz : Tendsto z atTop (𝓝 1) := by
    have heq : (fun n => c.symm (c (z n))) = z :=
      funext fun n => c.left_inv (hiter n).1
    exact heq ▸ hsymm.comp hzt
  rw [show 𝓝 (1 : D) = Filter.comap ((↑) : D → G) (𝓝 (1 : G))
    from nhds_subtype (D : Set G) (1 : D)]
  exact tendsto_comap_iff.mpr hz

omit E in
private theorem subgroup_eq_top_of_nhds_one {D : Type*}
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [ConnectedSpace D]
    (A : Subgroup D) (hA : (A : Set D) ∈ 𝓝 1) : A = ⊤ := by
  have hOpen := A.isOpen_of_mem_nhds hA
  exact SetLike.coe_injective (IsClopen.eq_univ
    ⟨A.isClosed_of_isOpen hOpen, hOpen⟩ ⟨1, A.one_mem⟩)

open Filter in
private theorem regular_elliptic_centralizer_component_compact {a : G} {U : Set G}
    (hU : U ∈ 𝓝 a) (hell : ∀ x ∈ U, IsElliptic x)
    (hreg : ∀ x : G, Module.finrank ℝ ((adjointDifference G E a).maxGenEigenspace 0) ≤
      Module.finrank ℝ ((adjointDifference G E x).maxGenEigenspace 0)) :
    IsCompact (identityComponent (Subgroup.centralizer ({a} : Set G)) : Set G) := by
  let C := Subgroup.centralizer ({a} : Set G)
  let D := identityComponent C
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hDc : IsClosed (D : Set G) := isClosed_identityComponent (Set.isClosed_centralizer _)
  let _ : LocallyCompactSpace D := hDc.locallyCompactSpace
  let _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp (isConnected_identityComponent C)
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : SigmaCompactSpace D := hDc.sigmaCompactSpace
  have hcomm (x y : D) : Commute x y :=
    Subtype.ext (regular_elliptic_centralizer_component_commutes G E hU hell hreg
      x x.property y y.property).eq
  have hEll : ∀ g : G, IsElliptic g → HasCompactPowers g := by
    rintro g ⟨K, hK, hg⟩
    exact ⟨K, hK.1, fun n => K.zpow_mem hg n⟩
  have hA : HasCompactPowers a := hEll a (hell a (mem_of_mem_nhds hU))
  let P : Subgroup D :=
    { carrier := {x | HasCompactPowers x}
      one_mem' := ⟨{1}, isCompact_singleton, by simp⟩
      mul_mem' := fun {x y} hx hy => hasCompactPowers_mul (hcomm x y) hx hy
      inv_mem' := hasCompactPowers_inv }
  have hP : (P : Set D) ∈ 𝓝 1 := by
    have h : Tendsto (fun x : D => a * (x : G)) (𝓝 1) (𝓝 a) := by
      have hc : Continuous (fun x : D => a * (x : G)) :=
        continuous_const.mul continuous_subtype_val
      simpa only [Subgroup.coe_one, mul_one] using (hc.continuousAt (x := (1 : D))).tendsto
    filter_upwards [h.eventually hU] with x hx
    have hc : Commute a (x : G) :=
      Subgroup.mem_centralizer_iff.mp (identityComponent_le C x.property) a rfl
    have hcomm' : Commute a⁻¹ (a * (x : G)) := ((Commute.refl a).mul_right hc).inv_left
    obtain ⟨K, hK, hk⟩ := hasCompactPowers_mul hcomm'
      (hasCompactPowers_inv hA) (hEll (a * (x : G)) (hell _ hx))
    refine ⟨Subtype.val ⁻¹' K, hDc.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
    intro n
    change (((x : D) ^ n : D) : G) ∈ K
    rw [Subgroup.coe_zpow]
    simpa only [inv_mul_cancel_left] using hk n
  have hPtop := subgroup_eq_top_of_nhds_one P hP
  let R : Subgroup D :=
    { carrier := {x | ∃ y : ℕ → D, Tendsto y atTop (𝓝 1) ∧
        ∀ n : ℕ, y n ^ (2 ^ n : ℕ) = x}
      one_mem' := ⟨fun _ => 1, tendsto_const_nhds, by simp⟩
      mul_mem' := by
        rintro x z ⟨u, hut, hu⟩ ⟨v, hvt, hv⟩
        refine ⟨fun n => u n * v n, ?_, fun n => ?_⟩
        · simpa only [mul_one] using hut.mul hvt
        · rw [(hcomm (u n) (v n)).mul_pow, hu, hv]
      inv_mem' := by
        rintro x ⟨u, hut, hu⟩
        refine ⟨fun n => (u n)⁻¹, ?_, fun n => ?_⟩
        · simpa only [inv_one] using hut.inv
        · rw [inv_pow, hu] }
  have hRtop := subgroup_eq_top_of_nhds_one R (roots_in_centralizer_component G E a)
  let _ : CompactSpace D := compact_of_compactPowers hcomm
    (fun x => show x ∈ P by rw [hPtop]; exact Subgroup.mem_top _)
    (fun x => show x ∈ R by rw [hRtop]; exact Subgroup.mem_top _)
  exact isCompact_iff_compactSpace.mpr inferInstance

open Filter in
private theorem positive_power_mem_centralizer_component {a : G} (ha : IsElliptic a) :
    ∃ n : ℕ, 0 < n ∧ a ^ n ∈ identityComponent (Subgroup.centralizer ({a} : Set G)) := by
  let C := Subgroup.centralizer ({a} : Set G)
  let D := identityComponent C
  obtain ⟨W, hW, hWD⟩ := (mem_nhds_subtype (C : Set G) (1 : C)
    (D.subgroupOf C : Set C)).mp (identityComponent_centralizer_nhds G E a)
  obtain ⟨K, hK, haK⟩ := ha
  obtain ⟨z, _, φ, hφ, ht⟩ := hK.1.isSeqCompact (fun n : ℕ => K.pow_mem haK n)
  have ht₀ : Tendsto (fun k => a ^ φ k) atTop (𝓝 z) := ht
  have ht₁ : Tendsto (fun k => a ^ φ (k + 1)) atTop (𝓝 z) :=
    ht₀.comp (tendsto_add_atTop_nat 1)
  have ht' : Tendsto (fun k => (a ^ φ k)⁻¹ * a ^ φ (k + 1)) atTop (𝓝 1) := by
    simpa only [inv_mul_cancel] using ht₀.inv.mul ht₁
  obtain ⟨k, hk⟩ := (ht'.eventually hW).exists
  have hlt := hφ (Nat.lt_succ_self k)
  let n := φ (k + 1) - φ k
  have hsplit : φ k + n = φ (k + 1) := Nat.add_sub_of_le hlt.le
  have heq : (a ^ φ k)⁻¹ * a ^ φ (k + 1) = a ^ n := by
    rw [← hsplit, pow_add, inv_mul_cancel_left]
  have haC : a ∈ C := Subgroup.mem_centralizer_iff.mpr fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
  refine ⟨n, Nat.sub_pos_of_lt hlt, ?_⟩
  suffices h : (⟨a ^ n, C.pow_mem haC n⟩ : C) ∈ Subtype.val ⁻¹' W from hWD h
  change a ^ n ∈ W
  rw [← heq]
  exact hk

private theorem centralizer_power_component_eq {a : G} {n : ℕ}
    (hn : a ^ n ∈ identityComponent (Subgroup.centralizer ({a} : Set G)))
    (hfix : ∀ v : E, adjointDifference G E (a ^ n) v = 0 → adjointDifference G E a v = 0)
    (hc : ∀ x ∈ identityComponent (Subgroup.centralizer ({a} : Set G)),
      ∀ y ∈ identityComponent (Subgroup.centralizer ({a} : Set G)), Commute x y) :
    identityComponent (Subgroup.centralizer ({a ^ n} : Set G)) =
      identityComponent (Subgroup.centralizer ({a} : Set G)) := by
  let D := identityComponent (Subgroup.centralizer ({a} : Set G))
  let C := Subgroup.centralizer ({a ^ n} : Set G)
  have hDC : D ≤ C := by
    intro x hx
    exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
      (Set.mem_singleton_iff.mp hy).symm ▸ hc (a ^ n) hn x hx
  have hD0 : D ≤ identityComponent C := le_identityComponent hDC (isConnected_identityComponent _)
  have hrel := relative_nhds_of_centralizer_tangents G E (a ^ n) D C hDC
    (isClosed_identityComponent (Set.isClosed_centralizer _)) le_rfl (by
      intro v hv
      apply exists_curve_mem_centralizer_of_adjoint_fixed G E {a} v
      intro b hb
      rw [Set.mem_singleton_iff.mp hb]
      exact sub_eq_zero.mp (hfix v hv))
  obtain ⟨W, hW, hWD⟩ := (mem_nhds_subtype (C : Set G) (1 : C) (D.subgroupOf C : Set C)).mp hrel
  obtain ⟨V, hVW, hVo, hV1⟩ := mem_nhds_iff.mp hW
  exact (eq_of_relative_open_subset hD0 (isConnected_identityComponent C) hVo
    ⟨1, hV1, (identityComponent C).one_mem⟩ (by
      rintro x ⟨hxV, hxC⟩
      exact hWD (show (⟨x, identityComponent_le C hxC⟩ : C) ∈ Subtype.val ⁻¹' W from hVW hxV))).symm

omit E [T2Space G] [SecondCountableTopology G] [ConnectedSpace G] in
private theorem isCompact_of_finiteRelIndex {A H : Subgroup G} (hAH : A ≤ H)
    (hA : IsCompact (A : Set G)) [A.IsFiniteRelIndex H] : IsCompact (H : Set G) := by
  let B := A.subgroupOf H
  let F (q : H ⧸ B) : Set G := (fun z : G => (Quotient.out q : H) * z) '' A
  have hF : (H : Set G) = ⋃ q : H ⧸ B, F q := by
    ext x
    constructor
    · intro hx
      let y : H := ⟨x, hx⟩
      let q : H ⧸ B := y
      have hq : ((Quotient.out q : H) : H ⧸ B) = y := Quotient.out_eq' q
      have hxyB : (Quotient.out q : H)⁻¹ * y ∈ B := QuotientGroup.eq.mp hq
      have hxy : (↑(Quotient.out q : H) : G)⁻¹ * x ∈ A := hxyB
      exact Set.mem_iUnion.mpr ⟨q, _, hxy, mul_inv_cancel_left _ _⟩
    · intro hx
      obtain ⟨q, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
      exact H.mul_mem (Quotient.out q).property (hAH hz)
  rw [hF]
  exact isCompact_iUnion fun q => hA.image (continuous_const.mul continuous_id)

private theorem identityComponent_normalizer_mono {A : Subgroup G} :
    Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (identityComponent A : Set G) := by
  intro g hg
  have hp (g : G) (hg : g ∈ Subgroup.normalizer (A : Set G)) :
      (identityComponent A).map (MulAut.conj g).toMonoidHom ≤ identityComponent A := by
    apply le_identityComponent
    · rintro _ ⟨x, hx, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp hg x).mp (identityComponent_le A hx)
    · exact (isConnected_identityComponent A).image _
        (IsTopologicalGroup.continuous_conj g).continuousOn
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · intro hx
    exact hp g hg ⟨x, hx, rfl⟩
  · intro hx
    have h := hp g⁻¹ ((Subgroup.normalizer (A : Set G)).inv_mem hg)
      ⟨g * x * g⁻¹, hx, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using h

private theorem finiteIndex_normalizer_of_compact {D : Subgroup G} (hD : IsTorus D)
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D)
    (hDb : (D.subgroupOf (Subgroup.centralizer (D : Set G)) : Set (Subgroup.centralizer (D : Set G))) ∈
      𝓝 (1 : Subgroup.centralizer (D : Set G)))
    (hN : IsCompact (Subgroup.normalizer (D : Set G) : Set G)) :
    D.IsFiniteRelIndex (Subgroup.normalizer (D : Set G)) := by
  let N := Subgroup.normalizer (D : Set G)
  let C := Subgroup.centralizer (D : Set G)
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  obtain ⟨U, hU, hsmall⟩ := no_small_subgroups G E
  have hW : ∀ᶠ g in 𝓝 (1 : G), ∀ d ∈ D, ⁅g, d⁆ ∈ U := by
    apply hD.1.eventually_forall_of_forall_eventually
    intro d _
    have hf : Continuous fun p : G × G => ⁅p.1, p.2⁆ := by
      simp only [commutatorElement_def]
      fun_prop
    apply hf.continuousAt (x := (1, d))
    simpa only [commutatorElement_one_left] using hU
  have hCo : IsOpen (C.subgroupOf N : Set N) := by
    apply (C.subgroupOf N).isOpen_of_mem_nhds (g := (1 : N))
    have ht : Filter.Tendsto (Subtype.val : N → G) (𝓝 (1 : N)) (𝓝 (1 : G)) :=
      continuous_subtype_val.continuousAt
    filter_upwards [ht.eventually hW] with g hg
    have hconj (d : D) : (g : G) * (d : G) * (g : G)⁻¹ ∈ D :=
      (Subgroup.mem_normalizer_iff.mp g.property d).mp d.property
    let f : D →* G :=
      { toFun := fun d => ⁅(g : G), (d : G)⁆
        map_one' := commutatorElement_one_right _
        map_mul' := fun x y => by
          let k := (MulAut.conj (g : G)).toMonoidHom.comp D.subtype
          change k (x * y) * ((x : G) * (y : G))⁻¹ =
            (k x * (x : G)⁻¹) * (k y * (y : G)⁻¹)
          have h₁ : (x : G)⁻¹ * k y = k y * (x : G)⁻¹ :=
            (hD.2.2 _ x.property _ (hconj y)).inv_left.eq
          have h₂ := (hD.2.2 _ x.property _ y.property).inv_inv.eq
          rw [map_mul, mul_inv_rev, ← h₂]
          calc
            _ = k x * (k y * (x : G)⁻¹) * (y : G)⁻¹ := by simp only [mul_assoc]
            _ = _ := by rw [← h₁]; simp only [mul_assoc] }
    have hf : f.range = ⊥ := hsmall _ (by rintro x ⟨d, rfl⟩; exact hg d d.property)
    change (g : G) ∈ C
    apply Subgroup.mem_centralizer_iff_commutator_eq_one.mpr
    intro d hd
    have he : f (⟨d, hd⟩ : D) = 1 := by
      have hm : f (⟨d, hd⟩ : D) ∈ f.range := ⟨⟨d, hd⟩, rfl⟩
      rwa [hf, Subgroup.mem_bot] at hm
    exact commutatorElement_eq_one_iff_commute.mpr
      (commutatorElement_eq_one_iff_commute.mp he).symm
  let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let B := D.subgroupOf N
  have hCD : D ≤ C := hcentral ▸ identityComponent_le C
  have hBo : IsOpen (B : Set N) := by
    have ho := (D.subgroupOf C).isOpen_of_mem_nhds hDb
    obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp ho
    have he : (B : Set N) = Subtype.val ⁻¹' V ∩ (C.subgroupOf N : Set N) := by
      ext x
      constructor
      · intro hx
        have hm : (⟨x, hCD hx⟩ : C) ∈ (D.subgroupOf C : Set C) := hx
        rw [← hV] at hm
        exact ⟨hm, hCD hx⟩
      · rintro ⟨hxV, hxC⟩
        have hm : (⟨x, hxC⟩ : C) ∈ Subtype.val ⁻¹' V := hxV
        rwa [hV] at hm
    rw [he]
    exact (hVo.preimage continuous_subtype_val).inter hCo
  let _ : DiscreteTopology (N ⧸ B) := QuotientGroup.discreteTopology_iff.mpr hBo
  let _ : Finite (N ⧸ B) := finite_of_compact_of_discrete
  exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr (Subgroup.finiteIndex_of_finite_quotient (H := B))

private theorem compact_cartan_of_finiteIndex_normalizer {D : Subgroup G} (hD : IsTorus D)
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D)
    (hindex : D.IsFiniteRelIndex (Subgroup.normalizer (D : Set G))) :
    ∃ H : Subgroup G, IsCompact (H : Set G) ∧ IsCartanSubgroup H := by
  classical
  let M := Subgroup.normalizer (D : Set G)
  let P (n : ℕ) := ∃ H : Subgroup G, D ≤ H ∧ H ≤ M ∧ Group.IsNilpotent H ∧ H.relIndex M = n
  let base : Group D := inferInstance
  let _ : CommGroup D := { base with
    mul_comm := fun x y => Subtype.ext (hD.2.2 x x.property y y.property).eq }
  have hex : ∃ n, P n := ⟨D.relIndex M, D, le_rfl, D.le_normalizer, inferInstance, rfl⟩
  obtain ⟨H, hDH, hHM, hnil, hmin⟩ := Nat.find_spec hex
  have hfinH : H.relIndex M ≠ 0 :=
    fun heq => hindex.relIndex_ne_zero (Subgroup.relIndex_eq_zero_of_le_left hDH heq)
  let _ : D.IsFiniteRelIndex H := ⟨fun hz =>
    hindex.relIndex_ne_zero (Subgroup.relIndex_eq_zero_of_le_right hHM hz)⟩
  have hHc : IsCompact (H : Set G) := isCompact_of_finiteRelIndex G hDH hD.1
  refine ⟨H, hHc, hnil, ?_, ?_⟩
  · intro L hHL hLn
    have hDL := hDH.trans hHL
    obtain ⟨U, hU, hsmall⟩ := no_small_subgroups G E
    have hC : identityComponent L ≤ Subgroup.centralizer (D : Set G) := by
      intro x hx
      exact Subgroup.mem_centralizer_iff.mpr fun d hd =>
        compact_commutes_with_connected G hU hsmall hLn hD.1
          (isConnected_identityComponent L) hDL (identityComponent_le L) d hd x hx
    have hL0 : identityComponent L = D := le_antisymm
      (hcentral ▸ le_identityComponent hC (isConnected_identityComponent L))
      (le_identityComponent hDL hD.2.1)
    have hLM : L ≤ M := by
      have h := identityComponent_normalizer_mono G E (A := L)
      rw [hL0] at h
      exact L.le_normalizer.trans h
    have hm := Nat.find_min' hex (show P (L.relIndex M) from ⟨L, hDL, hLM, hLn, rfl⟩)
    rw [← hmin] at hm
    have he := Subgroup.relIndex_mul_relIndex H L M hHL hLM
    have hp : 0 < L.relIndex M := Nat.pos_of_ne_zero (fun h => hfinH (by simpa [h] using he.symm))
    have hq : H.relIndex L = 1 := by
      apply Nat.le_antisymm _ (Nat.pos_of_ne_zero (fun h => hfinH (by simpa [h] using he.symm)))
      by_contra! hh
      have := Nat.mul_lt_mul_of_pos_right hh hp
      change 1 * L.relIndex M < _ at this
      rw [one_mul, he] at this
      exact (not_lt_of_ge hm) this
    exact le_antisymm (Subgroup.relIndex_eq_one.mp hq) hHL
  · intro N hNH _ hfin
    let B := N.topologicalClosure
    have hBH : B ≤ H := N.topologicalClosure_minimal hNH hHc.isClosed
    let _ : B.IsFiniteRelIndex H := ⟨fun hz =>
      hfin.relIndex_ne_zero (Subgroup.relIndex_eq_zero_of_le_left N.le_topologicalClosure hz)⟩
    have ho := (B.subgroupOf H).isOpen_of_isClosed_of_finiteIndex
      (N.isClosed_topologicalClosure.preimage continuous_subtype_val)
    have hDB : D ≤ B := by
      let S := B ⊓ D
      have he : S = D := by
        obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp ho
        have h1 : (1 : H) ∈ (B.subgroupOf H : Set H) := (B.subgroupOf H).one_mem
        rw [← hV] at h1
        apply eq_of_relative_open_subset inf_le_right hD.2.1 hVo ⟨1, h1, D.one_mem⟩
        intro x hx
        refine ⟨?_, hx.2⟩
        have hm : (⟨x, hDH hx.2⟩ : H) ∈ Subtype.val ⁻¹' V := hx.1
        rwa [hV] at hm
      rw [← he]
      exact inf_le_left
    obtain ⟨U, hU, hsmall⟩ := no_small_subgroups G E
    have hBC : identityComponent B ≤ Subgroup.centralizer (D : Set G) := by
      intro x hx
      exact Subgroup.mem_centralizer_iff.mpr fun d hd =>
        compact_commutes_with_connected G hU hsmall hnil hD.1
          (isConnected_identityComponent B) hDH ((identityComponent_le B).trans hBH) d hd x hx
    have hB0 : identityComponent B = D := le_antisymm
      (hcentral ▸ le_identityComponent hBC (isConnected_identityComponent B))
      (le_identityComponent hDB hD.2.1)
    have hNM : Subgroup.normalizer (N : Set G) ≤ M := by
      have h := identityComponent_normalizer_mono G E (A := B)
      rw [hB0] at h
      have hcl : Subgroup.normalizer (N : Set G) ≤ Subgroup.normalizer (B : Set G) := by
        intro g hg
        have hc (g : G) (hg : g ∈ Subgroup.normalizer (N : Set G)) :
            Set.MapsTo (fun x : G => g * x * g⁻¹) (B : Set G) (B : Set G) :=
          Set.MapsTo.closure (fun x hx => (Subgroup.mem_normalizer_iff.mp hg x).mp hx)
            (IsTopologicalGroup.continuous_conj g)
        apply Subgroup.mem_normalizer_iff.mpr
        intro x
        refine ⟨fun hx => hc g hg hx, fun hx => ?_⟩
        have he := hc g⁻¹ ((Subgroup.normalizer (N : Set G)).inv_mem hg) hx
        simpa [mul_assoc] using he
      exact hcl.trans h
    exact ⟨fun h => (Subgroup.relIndex_ne_zero_trans hfin.relIndex_ne_zero hfinH)
      (Subgroup.relIndex_eq_zero_of_le_right hNM h)⟩

private noncomputable def continuousAdjoint : G →* (E →L[ℝ] E) where
  toFun g := mfderivAtOne G E (MulAut.conj g)
  map_one' := by
    ext w
    exact DFunLike.congr_fun (map_one (adjoint G E)) w
  map_mul' g h := by
    ext w
    exact DFunLike.congr_fun (map_mul (adjoint G E) g h) w

omit E in
private theorem eq_one_of_norm_pow_sub_one_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : A} (hx : ∀ n : ℕ, ‖x ^ n - 1‖ ≤ 1 / 2) : x = 1 := by
  have hstep (y : A) (hy : ‖y - 1‖ ≤ 1 / 2) :
      (3 / 2 : ℝ) * ‖y - 1‖ ≤ ‖y ^ 2 - 1‖ := by
    have hsq : ‖(y - 1) ^ 2‖ ≤ ‖y - 1‖ * (1 / 2) := by
      rw [pow_two]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    have hid : (2 : ℝ) • (y - 1) = (y ^ 2 - 1) - (y - 1) ^ 2 := by
      rw [two_smul]
      noncomm_ring
    have hh := norm_sub_le (y ^ 2 - 1) ((y - 1) ^ 2)
    rw [← hid, norm_smul] at hh
    norm_num at hh
    linarith
  have hiter (k : ℕ) : (3 / 2 : ℝ) ^ k * ‖x - 1‖ ≤ ‖x ^ (2 ^ k : ℕ) - 1‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (3 / 2 : ℝ), pow_succ (2 : ℕ), pow_mul, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right ih (by norm_num)).trans
        (by simpa only [mul_comm] using hstep (x ^ (2 ^ k : ℕ)) (hx _))
  by_contra hne
  have hp : 0 < ‖x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2 : ℝ) / ‖x - 1‖)
    (show 1 < (3 / 2 : ℝ) by norm_num)
  exact (not_lt_of_ge ((hiter n).trans (hx _))) ((div_lt_iff₀ hp).mp hn)

private theorem finite_range_normalizer_adjoint {D : Subgroup G} (hD : IsTorus D) :
    (Set.range (fun g : Subgroup.normalizer (D : Set G) => fun d : D =>
      continuousAdjoint G E ((g : G) * d * (g : G)⁻¹))).Finite := by
  classical
  let A := E →L[ℝ] E
  letI : NormedAddCommGroup A := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E))
  letI : NormedSpace ℝ A := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E))
  let ρ : G →* A := continuousAdjoint G E
  let N := Subgroup.normalizer (D : Set G)
  let K : Set A := ρ '' (D : Set G)
  let B : Submodule ℝ A := Submodule.span ℝ K
  letI : NormedAddCommGroup (B →L[ℝ] A) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (B →L[ℝ] A) := ContinuousLinearMap.toNormedSpace
  let e : (B →ₗ[ℝ] A) ≃ₗ[ℝ] (B →L[ℝ] A) := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ (B →L[ℝ] A) :=
    LinearMap.finiteDimensional_of_surjective e.toLinearMap (LinearMap.range_eq_top.mpr e.surjective)
  let b := Module.Free.chooseBasis ℝ B
  have hc : IsCompact K := hD.1.image (continuous_adjoint G E)
  obtain ⟨M₀, hM₀⟩ := hc.isBounded.exists_norm_le
  let M : ℝ := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  have hK : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx => (hM₀ x hx).trans (le_max_right _ _)
  let xD (d : D) : B := ⟨ρ d, Submodule.subset_span (Set.mem_image_of_mem ρ d.property)⟩
  let F (g : N) : B →L[ℝ] A := e
    { toFun := fun x => ρ g * (x : A) * ρ (g : G)⁻¹
      map_add' := fun x y => by
        change ρ g * ((x : A) + (y : A)) * ρ (g : G)⁻¹ = _
        rw [mul_add, add_mul]
      map_smul' := fun r x => by
        change ρ g * (r • (x : A)) * ρ (g : G)⁻¹ = _
        rw [mul_smul_comm, smul_mul_assoc]
        rfl }
  have hF (g : N) (d : D) : F g (xD d) = ρ ((g : G) * d * (g : G)⁻¹) := by
    change ρ g * ρ d * ρ (g : G)⁻¹ = _
    simp only [map_mul]
  have hFK (g : N) (z : B) (hz : (z : A) ∈ K) : F g z ∈ K := by
    obtain ⟨d, hd, he⟩ := hz
    have heq : xD ⟨d, hd⟩ = z := Subtype.ext he
    rw [← heq, hF]
    exact Set.mem_image_of_mem ρ ((Subgroup.mem_normalizer_iff.mp g.property d).mp hd)
  have hbound (z : B) : ∃ L : ℝ, ∀ g : N, ‖F g z‖ ≤ L := by
    obtain ⟨z, hz⟩ := z
    induction hz using Submodule.span_induction with
    | mem z hz => exact ⟨M, fun g => hK _ (hFK g ⟨z, Submodule.subset_span hz⟩ hz)⟩
    | zero => exact ⟨0, fun g => by change ‖F g 0‖ ≤ 0; simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨Lx, hLx⟩ := ihx
      obtain ⟨Ly, hLy⟩ := ihy
      refine ⟨Lx + Ly, fun g => ?_⟩
      change ‖F g (⟨x, hx⟩ + ⟨y, hy⟩)‖ ≤ _
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hLx g) (hLy g))
    | smul r x hx ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨‖r‖ * L, fun g => ?_⟩
      change ‖F g (r • ⟨x, hx⟩)‖ ≤ _
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hL g) (norm_nonneg _)
  choose L hL using fun i => hbound (b i)
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℝ B)
  have hboundF : ∃ R : ℝ, ∀ g : N, ‖F g‖ ≤ R := by
    refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℝ B) •
        ‖b.equivFunL.toContinuousLinearMap‖ * (∑ i, max (L i) 0), ?_⟩
    intro g
    apply b.opNorm_le (Finset.sum_nonneg fun i _ => le_max_right (L i) 0)
    intro i
    exact (hL i g).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_right (L j) 0) (Finset.mem_univ i)))
  let ε : ℝ := 1 / (2 * M * M)
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hε : 0 < ε := by positivity
  have hsep (g h : N) (hclose : dist (F g) (F h) < ε) (d : D) :
      ρ ((g : G) * d * (g : G)⁻¹) = ρ ((h : G) * d * (h : G)⁻¹) := by
    let u : G := (g : G) * d * (g : G)⁻¹
    let v : G := (h : G) * d * (h : G)⁻¹
    have hu : u ∈ D := (Subgroup.mem_normalizer_iff.mp g.property d).mp d.property
    have hv : v ∈ D := (Subgroup.mem_normalizer_iff.mp h.property d).mp d.property
    have hvu : Commute u v⁻¹ := hD.2.2 u hu _ (D.inv_mem hv)
    have h1 : ρ (u * v⁻¹) = 1 := by
      refine eq_one_of_norm_pow_sub_one_le (A := E →L[ℝ] E) (x := ρ (u * v⁻¹)) ?_
      intro n
      have hdiff : ρ (u * v⁻¹) ^ n - 1 =
          (F g (xD (d ^ n)) - F h (xD (d ^ n))) * ρ ((v⁻¹) ^ n) := by
        rw [hF, hF]
        have hg' : (g : G) * ↑(d ^ n) * (g : G)⁻¹ = u ^ n :=
          (map_pow (MulAut.conj (g : G)).toMonoidHom (d : G) n)
        have hh' : (h : G) * ↑(d ^ n) * (h : G)⁻¹ = v ^ n :=
          (map_pow (MulAut.conj (h : G)).toMonoidHom (d : G) n)
        have hprod : ρ (u ^ n) * ρ ((v⁻¹) ^ n) = ρ (u * v⁻¹) ^ n := by
          rw [← map_mul, ← hvu.mul_pow, map_pow]
        have hcancel : ρ (v ^ n) * ρ ((v⁻¹) ^ n) = 1 := by
          rw [← map_mul, inv_pow, mul_inv_cancel, map_one]
        rw [hg', hh', sub_mul, hprod, hcancel]
      rw [hdiff]
      have hleft : ‖(F g - F h) (xD (d ^ n))‖ ≤ ε * M := by
        refine ((F g - F h).le_opNorm _).trans ?_
        apply mul_le_mul (by simpa [dist_eq_norm] using hclose.le) _ (norm_nonneg _) hε.le
        exact hK _ (Set.mem_image_of_mem ρ (d ^ n).property)
      have hright := hK _ (Set.mem_image_of_mem ρ (D.pow_mem (D.inv_mem hv) n))
      calc
        _ ≤ ‖(F g - F h) (xD (d ^ n))‖ * ‖ρ ((v⁻¹) ^ n)‖ := norm_mul_le _ _
        _ ≤ (ε * M) * M := mul_le_mul hleft hright (norm_nonneg _) (mul_nonneg hε.le hMp.le)
        _ = 1 / 2 := by dsimp [ε]; field_simp
    change ρ u = ρ v
    have heq := congrArg (fun a : A => a * ρ v) h1
    simpa only [map_mul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, one_mul] using heq
  obtain ⟨R, hR⟩ := hboundF
  have hsub : Set.range F ⊆ Metric.closedBall (0 : B →L[ℝ] A) R := by
    rintro _ ⟨g, rfl⟩
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hR g)
  have ht := (Metric.totallyBounded_iff (s := Set.range F)).mp
    ((isCompact_closedBall (0 : B →L[ℝ] A) R).totallyBounded.subset hsub) (ε / 2) (by positivity)
  obtain ⟨s, hs, hcover⟩ := ht
  have hcovered (g : N) : ∃ y ∈ s, dist (F g) y < ε / 2 := by
    obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self g))
    exact ⟨y, hy, Metric.mem_ball.mp hdist⟩
  choose center hmem hcenter using hcovered
  let label (g : N) : s := ⟨center g, hmem g⟩
  change ∀ g, dist (F g) (label g).val < ε / 2 at hcenter
  let f (g : N) (d : D) := ρ ((g : G) * d * (g : G)⁻¹)
  let _ : Finite s := hs
  let reps : s → N := Function.invFun label
  have ht' : Set.range f ⊆ Set.range (f ∘ reps) := by
    rintro _ ⟨g, rfl⟩
    refine ⟨label g, funext fun d => ?_⟩
    have heq : label (reps (label g)) = label g := Function.invFun_eq ⟨g, rfl⟩
    apply hsep
    calc
      dist (F (reps (label g))) (F g) ≤
          dist (F (reps (label g))) (label g).val + dist (label g).val (F g) := dist_triangle ..
      _ < ε := by
        have h₁ := hcenter (reps (label g))
        rw [heq] at h₁
        have h₂ := hcenter g
        rw [dist_comm (label g).val]
        linarith
  exact (Set.finite_range (f ∘ reps)).subset ht'

private theorem adjoint_eq_one_iff_mem_center {x : G} :
    adjoint G E x = 1 ↔ x ∈ Subgroup.center G := by
  constructor
  · intro hx
    let A := Subgroup.centralizer ({x} : Set G)
    let C := (⊤ : Subgroup G)
    have hc : C ≤ Subgroup.centralizer ({(1 : G)} : Set G) := by
      intro y _
      apply Subgroup.mem_centralizer_iff.mpr
      rintro z (rfl : z = 1)
      simp
    have hrel := relative_nhds_of_centralizer_tangents G E 1 A C le_top
      (Set.isClosed_centralizer _) hc (by
        intro v _
        obtain ⟨γ, hγ0, hγd, hγv, hγA⟩ := exists_curve_mem_centralizer_of_adjoint_fixed G E
          ({x} : Set G) v (by
            rintro y (rfl : y = x)
            rw [hx]
            rfl)
        exact ⟨γ, hγ0, hγd, hγv, hγA.mono fun y hy => identityComponent_le A hy⟩)
    obtain ⟨W, hW, hWA⟩ := (mem_nhds_subtype (C : Set G) (1 : C) _).mp hrel
    obtain ⟨V, hVW, hVo, hV1⟩ := mem_nhds_iff.mp hW
    have hconn : IsConnected (C : Set G) := by simpa [C] using (isConnected_univ : IsConnected (Set.univ : Set G))
    have heq : A = C := eq_of_relative_open_subset le_top hconn hVo
      ⟨1, hV1, C.one_mem⟩ (fun y hy =>
        hWA (show (⟨y, hy.2⟩ : C) ∈ Subtype.val ⁻¹' W from hVW hy.1))
    exact Subgroup.mem_center_iff.mpr (fun y => by
      have hy : y ∈ A := heq.symm ▸ (show y ∈ C from Subgroup.mem_top y)
      exact ((Subgroup.mem_centralizer_iff.mp hy) x rfl).symm)
  · intro hx
    have heq : (MulAut.conj x : G → G) = id := by
      funext y
      change x * y * x⁻¹ = y
      rw [Subgroup.mem_center_iff.mp hx y |>.symm, mul_inv_cancel_right]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (MulAut.conj x : G → G) (1 : G)).toLinearMap = _
    rw [heq, mfderiv_id]
    rfl

private theorem finiteIndex_centralizer_in_normalizer {D : Subgroup G} (hD : IsTorus D)
    [DiscreteTopology (Subgroup.center G)] :
    (Subgroup.centralizer (D : Set G)).IsFiniteRelIndex (Subgroup.normalizer (D : Set G)) := by
  classical
  let C := Subgroup.centralizer (D : Set G)
  let N := Subgroup.normalizer (D : Set G)
  let B := C.subgroupOf N
  let ρ := continuousAdjoint G E
  let action (g : N) (d : D) := ρ ((g : G) * d * (g : G)⁻¹)
  have hf : (Set.range action).Finite := finite_range_normalizer_adjoint G E hD
  have hcoset (a b : N) (he : action a = action b) : (a : N ⧸ B) = b := by
    let comm (d : D) : G :=
      ((a : G) * d * (a : G)⁻¹) * ((b : G) * d * (b : G)⁻¹)⁻¹
    have hcomm (d : D) : comm d ∈ Subgroup.center G := by
      apply (adjoint_eq_one_iff_mem_center G E).mp
      have hh := congrFun he d
      change ρ ((a : G) * d * (a : G)⁻¹) = ρ ((b : G) * d * (b : G)⁻¹) at hh
      have hz : ρ (comm d) = 1 := by
        dsimp only [comm]
        rw [map_mul, hh, ← map_mul, mul_inv_cancel, map_one]
      exact DFunLike.ext _ _ (fun w => DFunLike.congr_fun hz w)
    let f (d : D) : Subgroup.center G := ⟨comm d, hcomm d⟩
    have hfc : Continuous f := by
      apply Continuous.subtype_mk
      dsimp [comm]
      fun_prop
    let _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp hD.2.1
    have hpre := (isConnected_range hfc).isPreconnected.subsingleton
    have hone : comm (1 : D) = 1 := by simp [comm]
    have hall (d : D) : comm d = 1 := by
      have heq : f d = f 1 := hpre ⟨d, rfl⟩ ⟨1, rfl⟩
      exact (congrArg Subtype.val heq).trans hone
    apply QuotientGroup.eq.mpr
    change (a : G)⁻¹ * b ∈ C
    apply Subgroup.mem_centralizer_iff.mpr
    intro d hd
    have h1 := mul_inv_eq_one.mp (hall ⟨d, hd⟩)
    change (a : G) * d * (a : G)⁻¹ = (b : G) * d * (b : G)⁻¹ at h1
    calc
      d * ((a : G)⁻¹ * b) = (a : G)⁻¹ * ((a : G) * d * (a : G)⁻¹) * b := by group
      _ = (a : G)⁻¹ * ((b : G) * d * (b : G)⁻¹) * b := by rw [h1]
      _ = ((a : G)⁻¹ * b) * d := by group
  let pick (y : Set.range action) : N := Classical.choose y.property
  have hpick (y : Set.range action) : action (pick y) = y.val := Classical.choose_spec y.property
  let q (y : Set.range action) : N ⧸ B := pick y
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨⟨action g, ⟨g, rfl⟩⟩, hcoset _ g (hpick _)⟩
  let _ : Finite (Set.range action) := hf
  let _ : Finite (N ⧸ B) := Finite.of_surjective q hsurj
  exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr (Subgroup.finiteIndex_of_finite_quotient (H := B))

private theorem discreteCenter_of_trivial_adjoint_fixed
    (hfixed : ∀ v : E, (∀ g : G, adjoint G E g v = v) → v = 0) :
    DiscreteTopology (Subgroup.center G) := by
  let Z := Subgroup.center G
  have hZ : Z = Subgroup.centralizer (Set.univ : Set G) := Subgroup.centralizer_univ.symm
  have hrel := relative_nhds_of_common_centralizer_tangents G E Set.univ (⊥ : Subgroup G)
    Z bot_le isClosed_singleton hZ.le (by
      intro v hv
      have hz := hfixed v (fun g => sub_eq_zero.mp (hv g (Set.mem_univ g)))
      subst v
      exact ⟨fun _ => 1, rfl, mdifferentiableAt_const, by rw [mfderiv_const]; rfl,
        Filter.Eventually.of_forall fun _ => Subgroup.one_mem _⟩)
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have hbot : ((⊥ : Subgroup G).subgroupOf Z : Set Z) = {1} := by
    ext z
    change ((z : G) ∈ (⊥ : Subgroup G)) ↔ z ∈ ({1} : Set Z)
    simp only [Subgroup.mem_bot, Set.mem_singleton_iff]
    exact ⟨fun hz => Subtype.ext hz, fun hz => congrArg Subtype.val hz⟩
  rw [← hbot]
  exact ((⊥ : Subgroup G).subgroupOf Z).isOpen_of_mem_nhds hrel

private theorem discreteCenter_of_semisimple (h : IsSemisimpleLieGroup G E) :
    DiscreteTopology (Subgroup.center G) :=
  discreteCenter_of_trivial_adjoint_fixed G E (trivial_adjoint_fixed_of_semisimple G E h)

private theorem normalizer_compact_of_centralizer_compact {D : Subgroup G} (hD : IsTorus D)
    [DiscreteTopology (Subgroup.center G)]
    (hc : IsCompact (Subgroup.centralizer (D : Set G) : Set G)) :
    IsCompact (Subgroup.normalizer (D : Set G) : Set G) := by
  let _ := finiteIndex_centralizer_in_normalizer G E hD
  exact isCompact_of_finiteRelIndex G (Subgroup.centralizer_le_normalizer _) hc

private theorem normalizer_compact_of_equivariant_product {D K : Subgroup G}
    (hD : IsCompact (D : Set G)) (hK : IsCompact (K : Set G)) (hDK : D ≤ K)
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (φ : P → G) (hφ : Continuous φ) (hφ0 : φ 0 = 1)
    (hprod : Function.Bijective (fun x : P × K => φ x.1 * (x.2 : G)))
    (hequiv : ∀ d ∈ D, ∃ L : P →ₗ[ℝ] P, ∀ p, d * φ p * d⁻¹ = φ (L p)) :
    IsCompact (Subgroup.normalizer (D : Set G) : Set G) := by
  let N := Subgroup.normalizer (D : Set G)
  let C := Subgroup.centralizer (D : Set G)
  have hNK : N ≤ K := by
    intro g hg
    obtain ⟨⟨p, k⟩, hk⟩ := hprod.2 g
    change φ p * (k : G) = g at hk
    have hcomm (t : ℝ) : φ (t • p) ∈ C := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro d hd
      obtain ⟨L, hL⟩ := hequiv d hd
      let e := g⁻¹ * d * g
      have he : e ∈ D := by
        simpa [e] using (Subgroup.mem_normalizer_iff.mp (N.inv_mem hg) d).mp hd
      have hmul : d * g = g * e := by
        dsimp [e]
        group
      have heq : φ (L p) * (d * (k : G)) = φ p * ((k : G) * e) := by
        rw [← hL p]
        calc
          _ = d * (φ p * (k : G)) := by group
          _ = g * e := by rw [hk, hmul]
          _ = _ := by rw [← hk, mul_assoc]
      have hpair := hprod.1 (a₁ := (L p, ⟨d * (k : G), K.mul_mem (hDK hd) k.property⟩))
        (a₂ := (p, ⟨(k : G) * e, K.mul_mem k.property (hDK he)⟩)) heq
      have hp : L p = p := congrArg Prod.fst hpair
      have ht := hL (t • p)
      rw [map_smul, hp] at ht
      calc
        d * φ (t • p) = (d * φ (t • p) * d⁻¹) * d := by group
        _ = φ (t • p) * d := by rw [ht]
    let i : ℝ → C := fun t => ⟨φ (t • p), hcomm t⟩
    have hi : Continuous i := (hφ.comp (continuous_id.smul continuous_const)).subtype_mk _
    have h1 : (1 : C) ∈ Set.range i := by
      refine ⟨0, Subtype.ext ?_⟩
      change φ ((0 : ℝ) • p) = 1
      rw [zero_smul, hφ0]
    have hpD : φ ((1 : ℝ) • p) ∈ D := by
      rw [← hcentral]
      exact ⟨i 1, (isConnected_range hi).subset_connectedComponent h1 ⟨1, rfl⟩, rfl⟩
    exact hk ▸ K.mul_mem (hDK (by simpa only [one_smul] using hpD)) k.property
  have hNclosed : IsClosed (N : Set G) := by
    apply isClosed_of_closure_subset
    intro g hg
    have htest (f : G → G) (hf : Continuous f) (hmap : Set.MapsTo f (N : Set G) N)
        (d : G) (hd : d ∈ D) : f g * d * (f g)⁻¹ ∈ D := by
      exact closure_minimal
        (fun x hx => (Subgroup.mem_normalizer_iff.mp (hmap hx) d).mp hd)
        (hD.isClosed.preimage (by fun_prop : Continuous (fun x => f x * d * (f x)⁻¹))) hg
    apply Subgroup.mem_normalizer_iff.mpr
    intro d
    refine ⟨htest id continuous_id (fun _ h => h) d, ?_⟩
    intro hd
    simpa [mul_assoc] using htest Inv.inv continuous_inv (fun _ h => N.inv_mem h) _ hd
  exact hK.of_isClosed_subset hNclosed hNK

private noncomputable def groupContinuousLieBracket : E →L[ℝ] (E →L[ℝ] E) := by
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  letI : LieGroup I (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : LieGroup I 3 G)
  exact (show E →ₗ[ℝ] (E →L[ℝ] E) from
    { toFun := fun x => (show E →ₗ[ℝ] E from
        { toFun := fun y => @Bracket.bracket L L inferInstance x y
          map_add' := fun y z => lie_add (L := L) (M := L) (x : L) (y : L) (z : L)
          map_smul' := fun r y => lie_smul (R := ℝ) (L := L) (M := L) r (x : L) (y : L) }).toContinuousLinearMap
      map_add' := fun x y => DFunLike.ext _ _ fun z => add_lie (L := L) (M := L) (x : L) (y : L) (z : L)
      map_smul' := fun r x => DFunLike.ext _ _ fun y => smul_lie (R := ℝ) (L := L) (M := L) r (x : L) (y : L) }).toContinuousLinearMap

set_option maxHeartbeats 900000 in
open Filter in
private theorem adjoint_image_mem_nhds_bracket_locus (h : IsSemisimpleLieGroup G E)
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    (continuousAdjoint G E) '' U ∈
      𝓝[bracketLocus (groupContinuousLieBracket G E)] (1 : E →L[ℝ] E) := by
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let V := E →L[ℝ] E
  letI : LieGroup I (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : LieGroup I 3 G)
  letI : LieAlgebra.HasTrivialRadical ℝ L := h
  letI : Module.Finite ℝ L := inferInstanceAs (Module.Finite ℝ E)
  let br : E →L[ℝ] (E →L[ℝ] E) := groupContinuousLieBracket G E
  obtain ⟨c, B, hc, hzero, hder⟩ := exists_bracket_residual E br
  let e := extChartAt I (1 : G)
  let f : E → V := fun x => continuousAdjoint G E (e.symm x)
  let A : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) (continuousAdjoint G E) (1 : G)
  have hs : e.symm (e 1) = 1 := e.left_inv (mem_extChartAt_source _)
  have he : ContinuousAt e.symm (e 1) := by
    apply (continuousOn_extChartAt_symm (I := I) (1 : G)).continuousAt
    simpa only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] using
      extChartAt_target_mem_nhdsWithin (I := I) (1 : G)
  have hf1 : f (e 1) = 1 := by simp only [f, hs, map_one]
  have hmd : ContMDiffAt I 𝓘(ℝ, V) ∞ (continuousAdjoint G E) (1 : G) :=
    (contMDiff_adjoint G E).contMDiffAt
  have hf : HasStrictFDerivAt f A (e 1) := by
    have hd := (hmd.mdifferentiableAt (by simp)).hasMFDerivAt.2
    have hd' : HasFDerivAt f A (e 1) := by
      apply hasFDerivWithinAt_univ.mp
      simpa only [A, f, writtenInExtChartAt, Function.comp_def, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id, ModelWithCorners.range_eq_univ] using! hd
    have hsmooth : ContDiffAt ℝ ∞ f (e 1) := by
      simpa only [f, writtenInExtChartAt, Function.comp_def, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
        using (contMDiffAt_iff.mp hmd).2
    exact hsmooth.hasStrictFDerivAt' hd' (by simp)
  have hA (x y : E) : A x y = -(br y x) := by
    have hh := lieBracket_eq_neg_mfderiv_adjoint G E (y : L) (x : L)
    change br y x = -(A x y) at hh
    rw [hh, neg_neg]
  have hA' (x y : E) : A x y = br x y := by
    rw [hA]
    exact lie_skew (L := L) (x : L) (y : L)
  have hai : Function.Injective A := by
    change Function.Injective A.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : A x = 0 := hx
    let xL : L := x
    change xL = 0
    apply (LieDerivation.IsKilling.ad_apply_eq_zero_iff ℝ L xL).mp
    ext y
    change (↑(LieDerivation.ad ℝ L xL) : Module.End ℝ L) y = 0
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply]
    have hh : br x y = 0 := (hA' x y).symm.trans (by rw [hx0]; rfl)
    exact hh
  have hrange : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      apply (hder (A x)).mpr
      intro y z
      simp only [hA']
      exact leibniz_lie (L₁ := L) (L₂ := L) (M := L) (x : L) (y : L) (z : L)
    · intro hu
      have hd := (hder u).mp hu
      let d : LieDerivation ℝ L L :=
        { toLinearMap := (show L →ₗ[ℝ] L from u.toLinearMap)
          leibniz' := fun y z => by
            change u (br y z) = br y (u z) - br z (u y)
            rw [hd y z]
            have hskew : -(br z (u y)) = br (u y) z := lie_skew (L := L) (u y : L) (z : L)
            rw [sub_eq_add_neg, hskew, add_comm] }
      obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad d
      let xE : E := x
      refine ⟨xE, ContinuousLinearMap.ext fun y => ?_⟩
      change A xE y = u y
      rw [hA']
      let yL : L := y
      have hh := DFunLike.congr_fun hx yL
      change (↑(LieDerivation.ad ℝ L x) : Module.End ℝ L) yL = d yL at hh
      rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply] at hh
      exact hh
  let W := e.symm ⁻¹' U
  have hW : W ∈ 𝓝 (e 1) := he.preimage_mem_nhds (by rwa [hs])
  have hz : ∀ᶠ x in 𝓝 (e 1), c (f x) = 0 := Filter.Eventually.of_forall fun x =>
    (hzero (f x)).mpr fun y z => by
      exact adjoint_lie G E (e.symm x) y z
  have hc' : HasStrictFDerivAt c B (f (e 1)) := by rw [hf1]; exact hc
  have hloc := local_image_of_eq_tangent_ker
    (E := E) (V := V) (W := E →L[ℝ] (E →L[ℝ] E))
    (f := f) (c := c) (A := A) (B := B) hf hc' hai hrange hz W hW
  rw [hf1] at hloc
  have hset : {y | c y = 0} = (bracketLocus br : Set V) := by
    ext a
    exact hzero a
  rw [hset] at hloc
  exact Filter.mem_of_superset hloc (by rintro _ ⟨x, hx, rfl⟩; exact ⟨e.symm x, hx, rfl⟩)

private noncomputable def adjointToBracketAutomorphisms :
    G →* bracketAutomorphisms (groupContinuousLieBracket G E) :=
  (continuousAdjoint G E).toHomUnits.codRestrict _ fun g x y =>
    adjoint_lie G E g x y

open Filter in
private theorem isOpenMap_adjointToBracketAutomorphisms (h : IsSemisimpleLieGroup G E) :
    IsOpenMap (adjointToBracketAutomorphisms G E) := by
  let A := bracketAutomorphisms (groupContinuousLieBracket G E)
  let f := adjointToBracketAutomorphisms G E
  let S : Set (E →L[ℝ] E) := bracketLocus (groupContinuousLieBracket G E)
  let v : A → (E →L[ℝ] E) := fun a => (a.val : E →L[ℝ] E)
  have hv : Continuous v := Units.continuous_val.comp continuous_subtype_val
  have h1 : v 1 = 1 := rfl
  have hvS : Set.range v ⊆ S := by rintro _ ⟨a, rfl⟩; exact a.property
  have ht : Tendsto v (𝓝 (1 : A)) (𝓝[S] (1 : E →L[ℝ] E)) := by
    rw [← h1]
    exact tendsto_nhdsWithin_mono_right hvS
      (tendsto_nhdsWithin_range.mpr hv.continuousAt)
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  intro W hW
  have himg : f '' (f ⁻¹' W) ∈ 𝓝 (1 : A) := by
    have hU : f ⁻¹' W ∈ 𝓝 (1 : G) := hW
    have hp := ht (adjoint_image_mem_nhds_bracket_locus G E h _ hU)
    refine Filter.mem_of_superset hp ?_
    rintro a ⟨g, hg, heq⟩
    exact ⟨g, hg, Subtype.ext (Units.ext heq)⟩
  exact Filter.mem_of_superset himg (Set.image_preimage_subset _ _)

private theorem continuous_adjointToBracketAutomorphisms :
    Continuous (adjointToBracketAutomorphisms G E) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  refine ⟨continuous_adjoint G E, ?_⟩
  change Continuous (fun g : G => (↑((continuousAdjoint G E).toHomUnits g)⁻¹ : E →L[ℝ] E))
  rw [show (fun g : G => (↑((continuousAdjoint G E).toHomUnits g)⁻¹ : E →L[ℝ] E)) =
      ((continuousAdjoint G E) ∘ Inv.inv) by
    funext g
    rw [← map_inv]
    rfl]
  exact (continuous_adjoint G E).comp continuous_inv

private theorem ker_adjointToBracketAutomorphisms :
    (adjointToBracketAutomorphisms G E).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, ← adjoint_eq_one_iff_mem_center G E]
  constructor
  · intro h
    exact DFunLike.ext _ _ fun x =>
      congrArg (fun a : bracketAutomorphisms (groupContinuousLieBracket G E) =>
        (a.val : E →L[ℝ] E) x) h
  · intro h
    apply Subtype.ext
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun h x

private theorem range_adjointToBracketAutomorphisms (h : IsSemisimpleLieGroup G E) :
    (adjointToBracketAutomorphisms G E).range =
      Subgroup.connectedComponentOfOne (bracketAutomorphisms (groupContinuousLieBracket G E)) := by
  let f := adjointToBracketAutomorphisms G E
  have hopen : IsOpen (f.range : Set (bracketAutomorphisms (groupContinuousLieBracket G E))) := (isOpenMap_adjointToBracketAutomorphisms G E h).isOpen_range
  have hclopen : IsClopen (f.range : Set (bracketAutomorphisms (groupContinuousLieBracket G E))) := ⟨f.range.isClosed_of_isOpen hopen, hopen⟩
  have hconn : IsConnected (f.range : Set (bracketAutomorphisms (groupContinuousLieBracket G E))) :=
    isConnected_range (continuous_adjointToBracketAutomorphisms G E)
  exact le_antisymm (hconn.subset_connectedComponent f.range.one_mem)
    (hclopen.connectedComponent_subset f.range.one_mem)

private noncomputable def adjointCentralQuotient :
    G ⧸ Subgroup.center G ≃* (adjointToBracketAutomorphisms G E).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_adjointToBracketAutomorphisms G E).symm).trans
    (QuotientGroup.quotientKerEquivRange (adjointToBracketAutomorphisms G E))

private theorem adjointCentralQuotient_mk (g : G) :
    adjointCentralQuotient G E (g : G ⧸ Subgroup.center G) =
      (adjointToBracketAutomorphisms G E).rangeRestrict g := by
  unfold adjointCentralQuotient
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

private theorem continuous_adjointCentralQuotient :
    Continuous (adjointCentralQuotient G E) := by
  apply (QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous_iff.mpr
  have heq : (adjointCentralQuotient G E) ∘ QuotientGroup.mk =
      ⇑(adjointToBracketAutomorphisms G E).rangeRestrict :=
    funext (adjointCentralQuotient_mk G E)
  rw [heq]
  exact (continuous_adjointToBracketAutomorphisms G E).subtype_mk _

private theorem isOpenMap_adjointCentralQuotient (h : IsSemisimpleLieGroup G E) :
    IsOpenMap (adjointCentralQuotient G E) := by
  let q : G → G ⧸ Subgroup.center G := QuotientGroup.mk
  let f := adjointToBracketAutomorphisms G E
  let e := adjointCentralQuotient G E
  have hfr : IsOpenMap f.rangeRestrict :=
    (isOpenMap_adjointToBracketAutomorphisms G E h).subtype_mk fun g => ⟨g, rfl⟩
  intro U hU
  have he : e '' U = f.rangeRestrict '' (q ⁻¹' U) := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨g, hx, (adjointCentralQuotient_mk G E g).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨q g, hg, adjointCentralQuotient_mk G E g⟩
  rw [show adjointCentralQuotient G E '' U = e '' U from rfl, he]
  exact hfr _ (hU.preimage QuotientGroup.continuous_mk)

private noncomputable def adjointCentralQuotientHomeomorph (h : IsSemisimpleLieGroup G E) :
    G ⧸ Subgroup.center G ≃ₜ (adjointToBracketAutomorphisms G E).range :=
  (adjointCentralQuotient G E).toEquiv.toHomeomorphOfContinuousOpen
    (continuous_adjointCentralQuotient G E) (isOpenMap_adjointCentralQuotient G E h)

private theorem isClosed_range_adjointUnits (h : IsSemisimpleLieGroup G E) :
    IsClosed (Set.range ((continuousAdjoint G E).toHomUnits : G → (E →L[ℝ] E)ˣ)) := by
  let f := adjointToBracketAutomorphisms G E
  let v : bracketAutomorphisms (groupContinuousLieBracket G E) → (E →L[ℝ] E)ˣ := Subtype.val
  let A := bracketAutomorphisms (groupContinuousLieBracket G E)
  have hc : IsClosed ((adjointToBracketAutomorphisms G E).range : Set A) := by
    rw [range_adjointToBracketAutomorphisms G E h]
    exact isClosed_connectedComponent
  have hv := (isClosed_bracketAutomorphisms (groupContinuousLieBracket G E)).isClosedEmbedding_subtypeVal
  have himage : IsClosed (v '' (f.range : Set A)) := hv.isClosedMap _ hc
  have he : (v '' (f.range : Set A)) =
      Set.range ((continuousAdjoint G E).toHomUnits : G → (E →L[ℝ] E)ˣ) := by
    ext a
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨f g, ⟨g, rfl⟩, rfl⟩
  rwa [he] at himage

private theorem centralizer_le_connected_preimage_of_quotient_deformation
    (h : IsSemisimpleLieGroup G E) {D : Subgroup G}
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D)
    {K : Subgroup (G ⧸ Subgroup.center G)}
    (F : C(unitInterval × (G ⧸ Subgroup.center G), G ⧸ Subgroup.center G))
    (hzero : ∀ q, F (0, q) = q) (hone : ∀ q, F (1, q) ∈ K)
    (hfix : ∀ t q, q ∈ K → F (t, q) = q)
    (hDK : D ≤ K.comap (QuotientGroup.mk' (Subgroup.center G)))
    (hstable : let π := QuotientGroup.mk' (Subgroup.center G)
      ∀ t q, q ∈ Subgroup.centralizer (D.map π : Set (G ⧸ Subgroup.center G)) →
        F (t, q) ∈ Subgroup.centralizer (D.map π : Set (G ⧸ Subgroup.center G))) :
    let P := K.comap (QuotientGroup.mk' (Subgroup.center G))
    IsConnected (P : Set G) ∧ Subgroup.centralizer (D : Set G) ≤ P := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  letI : DiscreteTopology (Subgroup.center G) := discreteCenter_of_semisimple G E h
  have hπ : IsCoveringMap (π : G → G ⧸ Subgroup.center G) :=
    ((Subgroup.center G).isQuotientCoveringMap
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap
  exact ⟨(lift_covering_deformation π hπ F hzero hone hfix).1,
    centralizer_le_preimage_of_deformation π hπ hDK hcentral F hzero hone hstable⟩



private theorem normalizer_compact_of_quotient_deformation
    (h : IsSemisimpleLieGroup G E) {D : Subgroup G} (hD : IsTorus D)
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D)
    {U : Set G} (hUo : IsOpen U) (hU : ∀ g ∈ U, IsElliptic g)
    (hUn : (U ∩ (Subgroup.centralizer (D : Set G) : Set G)).Nonempty)
    {K : Subgroup (G ⧸ Subgroup.center G)} (hK : IsCompact (K : Set (G ⧸ Subgroup.center G)))
    (F : C(unitInterval × (G ⧸ Subgroup.center G), G ⧸ Subgroup.center G))
    (hzero : ∀ q, F (0, q) = q) (hone : ∀ q, F (1, q) ∈ K)
    (hfix : ∀ t q, q ∈ K → F (t, q) = q)
    (hDK : D ≤ K.comap (QuotientGroup.mk' (Subgroup.center G)))
    (hstable : let π := QuotientGroup.mk' (Subgroup.center G)
      ∀ t q, q ∈ Subgroup.centralizer (D.map π : Set (G ⧸ Subgroup.center G)) →
        F (t, q) ∈ Subgroup.centralizer (D.map π : Set (G ⧸ Subgroup.center G))) :
    IsCompact (Subgroup.normalizer (D : Set G) : Set G) := by
  let _ : DiscreteTopology (Subgroup.center G) := discreteCenter_of_semisimple G E h
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  obtain ⟨hconn, hsub⟩ :=
    centralizer_le_connected_preimage_of_quotient_deformation G E h hcentral
      F hzero hone hfix hDK hstable
  have hc := compact_preimage_of_open_elliptic hK hconn hUo
    (hUn.mono (Set.inter_subset_inter_right U hsub)) hU
  exact normalizer_compact_of_centralizer_compact G E hD
    (hc.of_isClosed_subset (Set.isClosed_centralizer _) hsub)


private theorem normalizer_compact_of_cartan_metric
    (h : IsSemisimpleLieGroup G E) {D : Subgroup G} (hD : IsTorus D)
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D)
    {U : Set G} (hUo : IsOpen U) (hU : ∀ g ∈ U, IsElliptic g)
    (hUn : (U ∩ (Subgroup.centralizer (D : Set G) : Set G)).Nonempty)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hstar : ∀ a : bracketAutomorphisms (transportBracket e (groupContinuousLieBracket G E)),
      star a.val ∈ bracketAutomorphisms (transportBracket e (groupContinuousLieBracket G E)))
    (hunit : ∀ d ∈ D, transportUnit e ((continuousAdjoint G E).toHomUnits d) ∈ unitarySubgroup _) :
    IsCompact (Subgroup.normalizer (D : Set G) : Set G) := by
  let L := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Q := G ⧸ Subgroup.center G
  let π := QuotientGroup.mk' (Subgroup.center G)
  let br := groupContinuousLieBracket G E
  let A := bracketAutomorphisms (transportBracket e br)
  let B := Subgroup.connectedComponentOfOne A
  let j := MulEquiv.subgroupCongr (range_adjointToBracketAutomorphisms G E h)
  let f : Q ≃* B :=
    ((adjointCentralQuotient G E).trans j).trans (transportAutomorphismComponent e br)
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjs : Continuous j.symm := continuous_subtype_val.subtype_mk _
  have hf : Continuous f := (continuous_transportAutomorphismComponent e br).comp
    (hj.comp (adjointCentralQuotientHomeomorph G E h).continuous)
  have hfs : Continuous f.symm := (adjointCentralQuotientHomeomorph G E h).symm.continuous.comp
    (hjs.comp (continuous_transportAutomorphismComponent_symm e br))
  have hfMk (g : G) : (f (π g)).val.val = transportUnit e ((continuousAdjoint G E).toHomUnits g) := by
    change (transportAutomorphismComponent e br
      (j (adjointCentralQuotient G E (QuotientGroup.mk g)))).val.val = _
    rw [adjointCentralQuotient_mk]
    rfl
  let K := (unitarySubgroup (L →L[ℝ] L)ˣ).comap (A.subtype.comp B.subtype)
  obtain ⟨hK, F, hF0, hF1, hFfix, hFcomm⟩ :=
    exists_bracket_automorphism_polarDeformation (transportBracket e br) hstar
  let H := K.comap f.toMonoidHom
  have hH : IsCompact (H : Set Q) := by
    have hh : (H : Set Q) = f.symm '' (K : Set B) := by
      ext q
      constructor
      · intro hq
        exact ⟨f q, hq, f.symm_apply_apply q⟩
      · rintro ⟨b, hb, rfl⟩
        change f (f.symm b) ∈ K
        rwa [f.apply_symm_apply]
    rw [hh]
    exact hK.image hfs
  let F' : C(unitInterval × Q, Q) :=
    ⟨fun p => f.symm (F (p.1, f p.2)), hfs.comp (F.continuous.comp
      (continuous_fst.prodMk (hf.comp continuous_snd)))⟩
  have hDK : D ≤ H.comap π := by
    intro d hd
    change (f (π d)).val.val ∈ unitarySubgroup _
    rw [hfMk]
    exact hunit d hd
  apply normalizer_compact_of_quotient_deformation G E h hD hcentral hUo hU hUn hH F'
    (fun q => by change f.symm (F (0, f q)) = q; rw [hF0, f.symm_apply_apply])
    (fun q => by change f (f.symm (F (1, f q))) ∈ K; rw [f.apply_symm_apply]; exact hF1 _)
    (fun t q hq => by
      change f q ∈ K at hq
      change f.symm (F (t, f q)) = q
      rw [hFfix t _ hq, f.symm_apply_apply])
    hDK
  change ∀ (t : unitInterval) (q : Q), q ∈ Subgroup.centralizer (D.map π : Set Q) →
    F' (t, q) ∈ Subgroup.centralizer (D.map π : Set Q)
  intro t q hq
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨d, hd, rfl⟩
  have hcomm : Commute (π d) q :=
    Subgroup.mem_centralizer_iff.mp hq (π d) (Subgroup.mem_map_of_mem π hd)
  have h' := hFcomm t (f q) (f (π d)) (hDK hd) (hcomm.map f)
  simpa only [F', ContinuousMap.coe_mk, f.symm_apply_apply] using (h'.map f.symm).eq


set_option maxHeartbeats 900000 in
private theorem exists_torus_invariant_cartan_metric
    (h : IsSemisimpleLieGroup G E) {D : Subgroup G} (hD : IsTorus D)
    (hcentral : identityComponent (Subgroup.centralizer (D : Set G)) = D) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (∀ a : bracketAutomorphisms (transportBracket e (groupContinuousLieBracket G E)),
        star a.val ∈ bracketAutomorphisms (transportBracket e (groupContinuousLieBracket G E))) ∧
      (∀ d ∈ D, transportUnit e ((continuousAdjoint G E).toHomUnits d) ∈ unitarySubgroup _) := by
  classical
  let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD.1
  let ρ : D →* (E →L[ℝ] E)ˣ := ((continuousAdjoint G E).toHomUnits).comp D.subtype
  have hρ : Continuous (fun d : D => (ρ d).val) :=
    (contMDiff_adjoint G E).continuous.comp continuous_subtype_val
  obtain ⟨e₀, he₀⟩ := exists_invariant_euclidean_equiv ρ hρ
  let σ : D →* (U →L[ℝ] U)ˣ := (transportUnit e₀).toMonoidHom.comp ρ
  let r (d : D) := ContinuousLinearEquiv.unitsEquiv ℝ U (σ d)
  have hr_inner (d : D) (x y : U) : inner ℝ (r d x) (r d y) = inner ℝ x y := by
    change inner ℝ (e₀ ((ρ d).val (e₀.symm x))) (e₀ ((ρ d).val (e₀.symm y))) = inner ℝ x y
    rw [he₀, e₀.apply_symm_apply, e₀.apply_symm_apply]
  let b₀ := groupContinuousLieBracket G E
  let b := transportBracket e₀ b₀
  have hbr (x y : U) : b x y = e₀ (b₀ (e₀.symm x) (e₀.symm y)) := rfl
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  letI : LieGroup I (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : LieGroup I 3 G)
  letI : LieAlgebra.HasTrivialRadical ℝ L := h
  letI : Module.Finite ℝ L := inferInstanceAs (Module.Finite ℝ E)
  have hb : b ∈ lieTensors r := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [hbr, hbr, ← map_neg]
      exact congrArg e₀ (lie_skew (L := L) (e₀.symm x : L) (e₀.symm y : L)).symm
    · intro x y z
      simp only [jacobiBilinear_apply, hbr, e₀.symm_apply_apply, ← map_sub]
      rw [← e₀.map_zero]
      apply congrArg e₀
      apply sub_eq_zero.mpr
      exact sub_eq_of_eq_add (leibniz_lie (L₁ := L) (L₂ := L) (M := L)
        (e₀.symm x : L) (e₀.symm y : L) (e₀.symm z : L))
    · intro d x y
      exact (transportUnit_mem e₀ b₀ (ρ d)).mpr ((adjointToBracketAutomorphisms G E d.val).property) x y
  let el : L ≃ₗ[ℝ] U := e₀.toLinearEquiv
  have htrace (x y : U) : tracePairing b b x y = killingForm ℝ L (el.symm x) (el.symm y) := by
    have hx (z : U) : (b z).toLinearMap =
        el.conjAlgEquiv ℝ (LieAlgebra.ad ℝ L (el.symm z)) := by
      ext t
      rfl
    rw [tracePairing_apply, hx, hx, ← map_mul]
    exact (LinearMap.trace_conj' _ el).trans (killingForm_apply_apply ℝ L (el.symm x) (el.symm y)).symm
  have hB : (tracePairing b b).Nondegenerate := by
    have hL := LieAlgebra.IsKilling.killingForm_nondegenerate ℝ L
    constructor
    · intro x hx
      apply e₀.symm.injective
      rw [e₀.symm.map_zero]
      apply hL.1
      intro y
      obtain ⟨z, rfl⟩ := e₀.symm.surjective y
      exact (htrace x z).symm.trans (hx z)
    · intro y hy
      apply e₀.symm.injective
      rw [e₀.symm.map_zero]
      apply hL.2
      intro x
      obtain ⟨z, rfl⟩ := e₀.symm.surjective x
      exact (htrace z y).symm.trans (hy z)
  let q := stdOrthonormalBasis ℝ U
  obtain ⟨c, hc, hmin⟩ := exists_minimum_bracketEnergy q r b hb hB
  have hc' := hc
  obtain ⟨a, ha, hadet, hac⟩ := hc'
  have hclie : c ∈ lieTensors r := by
    rw [hac]
    exact transfer_lieTensor r hb a ha
  have hcd : killDet c = killDet b := by
    rw [hac, killDet_bracketChange, hadet, mul_one]
  have hcd_ne : killDet c ≠ 0 := hcd ▸ (killDet_ne_zero b).mpr hB
  have hdet (v : bracketAutomorphisms c) : (LinearMap.det v.val.val.toLinearMap)^2 = 1 := by
    let w := ContinuousLinearEquiv.unitsEquiv ℝ U v.val
    have hw : bracketChangeMap c w w.symm = c := by
      apply ContinuousLinearMap.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      rw [bracketChangeMap_apply]
      change w.symm (c (w x) (w y)) = c x y
      rw [← show w (c x y) = c (w x) (w y) from v.property x y, w.symm_apply_apply]
    have h := killDet_bracketChange c w
    rw [hw] at h
    apply mul_left_cancel₀ hcd_ne
    exact h.symm.trans (mul_one _).symm
  have hσ : Continuous (fun k : D => (σ k).val) :=
    (e₀.arrowCongr e₀).continuous.comp hρ
  have hσstar (k : D) : star (σ k).val = (σ k⁻¹).val := by
    have h : star (σ k).val * (σ k).val = 1 := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_left ℝ
      intro y
      change inner ℝ y ((σ k).val.adjoint ((σ k).val x)) = inner ℝ y x
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hr_inner k y x
    have hi : (σ k).val * (σ k⁻¹).val = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    calc
      star (σ k).val = (star (σ k).val * (σ k).val) * (σ k⁻¹).val := by
        rw [mul_assoc, hi, mul_one]
      _ = _ := by rw [h, one_mul]
  have hr_inv (k : D) : (r k).symm.toContinuousLinearMap = (σ k⁻¹).val := by
    change (↑(σ k)⁻¹ : Endomorphism U) = (σ k⁻¹).val
    rw [map_inv]
  let e := e₀.trans a.symm
  have he : transportBracket e b₀ = c := by
    rw [hac]
    ext x y
    rfl
  refine ⟨e, ?_, ?_⟩
  · rw [he]
    apply adjoint_preserves_bracket_of_stationary c hdet
    intro κ _ p ℓ hℓ u ht hu
    refine invariant_functional_zero_of_commuting σ hσ ℓ ?_ hσstar ?_ u ht hu
    · intro k v
      have hh := bracketEnergy_firstVariation_invariant p c (r k)
        (hclie.2.2 k) (hr_inner k) ℓ hℓ v
      rw [hr_inv] at hh
      exact hh
    · intro v ht' hs' hv
      refine bracketEnergy_firstVariation_zero p r hc (fun d hd => ?_) hℓ (u := v) ?_ ?_ ht'
      · rw [bracketEnergy_basis_independent p q c, bracketEnergy_basis_independent p q d]
        exact hmin d hd
      · intro k x
        exact (DFunLike.congr_fun (hv k).eq x).symm
      · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs'

  · intro d hd
    let k : D := ⟨d, hd⟩
    let v := transportUnit e ((continuousAdjoint G E).toHomUnits d)
    have hv (x : U) : v.val x = r k x := by
      change a.symm (r k (a x)) = r k x
      rw [← show a (r k x) = r k (a x) from ha k x, a.symm_apply_apply]
    have hs : star v.val * v.val = 1 := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_left ℝ
      intro y
      change inner ℝ y (v.val.adjoint (v.val x)) = inner ℝ y x
      rw [ContinuousLinearMap.adjoint_inner_right, hv, hv, hr_inner]
    have hvs : star v = v⁻¹ := by
      apply Units.ext
      calc
        star v.val = (star v.val * v.val) * (↑v⁻¹ : U →L[ℝ] U) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [hs, one_mul]
    exact Unitary.mem_iff.mpr ⟨by rw [hvs, inv_mul_cancel], by rw [hvs, mul_inv_cancel]⟩

private theorem conclusion (hsemi : IsSemisimpleLieGroup G E)
    (hU : ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ g ∈ U, IsElliptic g) :
    ∃ H : Subgroup G, IsCompact (H : Set G) ∧ IsCartanSubgroup H := by
  obtain ⟨U, hUopen, hUne, hUell⟩ := hU
  obtain ⟨R, hRo, hRd, hR⟩ := regularSet G E
  have hd := hRd.inter_of_isOpen_left (dense_adjoint_fixed_by_positive_power G E) hRo
  obtain ⟨a, haU, haR, haP⟩ := hd.inter_open_nonempty U hUopen hUne
  let D := identityComponent (Subgroup.centralizer ({a} : Set G))
  have ha := hUell a haU
  have haU' := hUopen.mem_nhds haU
  have haR' := hR a haR
  have hcomm := regular_elliptic_centralizer_component_commutes G E haU' hUell haR'
  have hDc := regular_elliptic_centralizer_component_compact G E haU' hUell haR'
  have hT : IsTorus D := ⟨hDc, isConnected_identityComponent _, hcomm⟩
  obtain ⟨n, hn, hna⟩ := positive_power_mem_centralizer_component G E ha
  let C := Subgroup.centralizer ({a ^ n} : Set G)
  have hC : identityComponent C = D := centralizer_power_component_eq G E hna (haP n hn) hcomm
  let C₀ := Subgroup.centralizer (D : Set G)
  have hC₀ : C₀ ≤ C := by
    intro x hx
    exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
      (Set.mem_singleton_iff.mp hy).symm ▸ Subgroup.mem_centralizer_iff.mp hx (a ^ n) hna
  have hDC₀ : D ≤ C₀ := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy => hcomm y hy x hx
  have heq : identityComponent C₀ = D := le_antisymm
    (hC ▸ le_identityComponent ((identityComponent_le C₀).trans hC₀)
      (isConnected_identityComponent C₀)) (le_identityComponent hDC₀ hT.2.1)
  have hnear : (D.subgroupOf C₀ : Set C₀) ∈ 𝓝 (1 : C₀) := by
    let i : C₀ → C := fun x => ⟨x, hC₀ x.property⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have h := identityComponent_centralizer_nhds G E (a ^ n)
    change ((identityComponent C).subgroupOf C : Set C) ∈ 𝓝 (1 : C) at h
    rw [hC] at h
    exact hi.continuousAt.preimage_mem_nhds (x := (1 : C₀)) h
  have haC₀ : a ∈ C₀ := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro d hd
    have hd' := identityComponent_le (Subgroup.centralizer ({a} : Set G)) hd
    exact (Subgroup.mem_centralizer_iff.mp hd' a rfl).symm
  obtain ⟨e, hstar, hunit⟩ := exists_torus_invariant_cartan_metric G E hsemi hT heq
  have hN := normalizer_compact_of_cartan_metric G E hsemi hT heq hUopen hUell
    ⟨a, haU, haC₀⟩ e hstar hunit
  exact compact_cartan_of_finiteIndex_normalizer G E hT heq
    (finiteIndex_normalizer_of_compact G E hT heq hnear
      hN)

end Lie
end OMA.Mo435922

theorem OMA.solution : type_of% @OMA.S_mo_435922.main := by
  intro G E _ _ _ _ _ _ _ _ _ _ hsemi hU
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  exact OMA.Mo435922.conclusion G E hsemi hU
