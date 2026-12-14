import OMAStatements.S_mo_372424

/- Crux. For every finite-dimensional Hausdorff second-countable smooth real principal
bundle proj : P → M with smooth right action act of a finite-dimensional real Lie group G,
there is a smooth section H of End(TP). For every p : P and v : T_p P,
Dproj_p (H p v) = Dproj_p v, and Dproj_p v = 0 implies H p v = 0.
For every p : P, g : G and v : T_p P, the equivariance identity
H (act p g) (D(act · g)_p v) = D(act · g)_p (H p v) holds. -/

open scoped Manifold ContDiff Topology Bundle BigOperators
open Filter Set Bundle ContinuousLinearMap
open OMA.S_mo_372424

namespace OMA
noncomputable section

variable {EM EP EG M P G : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace M] [ChartedSpace EM M]
  [TopologicalSpace P] [ChartedSpace EP P]
  [Group G] [TopologicalSpace G] [ChartedSpace EG G]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [IsManifold 𝓘(ℝ, EP) ∞ P]
  [LieGroup 𝓘(ℝ, EG) ∞ G]

private abbrev projD (proj : P → M) (p : P) : EP →L[ℝ] EM :=
  mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EM) proj p

private abbrev rightD (act : P → G → P) (g : G) (p : P) : EP →L[ℝ] EP :=
  mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) (fun q ↦ act q g) p

variable {proj : P → M} {act : P → G → P}

private theorem smoothRight (b : IsSmoothPrincipalBundle (EM := EM) (EP := EP) (EG := EG) proj act)
    (g : G) : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EP) ∞ (fun q ↦ act q g) :=
  b.smooth_action.comp (contMDiff_id.prodMk contMDiff_const)

private theorem projD_rightD (b : IsSmoothPrincipalBundle (EM := EM) (EP := EP) (EG := EG) proj act)
    (p : P) (g : G) (v : EP) :
    projD (EP := EP) (EM := EM) proj (act p g) (rightD (EP := EP) act g p v) = projD (EP := EP) (EM := EM) proj p v := by
  have heq : proj ∘ (fun q ↦ act q g) = proj := funext fun q ↦ b.proj_action q g
  have h : (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EM) (proj ∘ fun q ↦ act q g) p v : EM) =
      projD (EP := EP) (EM := EM) proj (act p g) (rightD (EP := EP) act g p v) :=
    mfderiv_comp_apply p (b.smooth_proj.mdifferentiableAt (by simp))
      ((smoothRight b g).mdifferentiableAt (by simp)) v
  exact h.symm.trans (congrArg (fun f : P → M ↦ (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EM) f p v : EM)) heq)

private structure LocalMaps (proj : P → M) (act : P → G → P) (U : Set M) where
  H : P → EP →L[ℝ] EP
  V : P → EP →L[ℝ] EG
  smoothH : ∀ p ∈ proj ⁻¹' U, ContMDiffAt 𝓘(ℝ, EP) 𝓘(ℝ, EP →L[ℝ] EP) ∞
    (inTangentCoordinates 𝓘(ℝ, EP) 𝓘(ℝ, EP) (@id P) id H p) p
  smoothV : ∀ p ∈ proj ⁻¹' U, ContMDiffAt 𝓘(ℝ, EP) 𝓘(ℝ, EP →L[ℝ] EG) ∞
    (inTangentCoordinates 𝓘(ℝ, EP) 𝓘(ℝ, EG) (@id P) (fun _ ↦ (1 : G)) V p) p
  onto : ∀ p ∈ proj ⁻¹' U, Function.Surjective (projD (EP := EP) (EM := EM) proj p)
  projH : ∀ p ∈ proj ⁻¹' U, ∀ v, projD (EP := EP) (EM := EM) proj p (H p v) = projD (EP := EP) (EM := EM) proj p v
  kerH : ∀ p ∈ proj ⁻¹' U, ∀ v, projD (EP := EP) (EM := EM) proj p v = 0 → H p v = 0
  kerV : ∀ p ∈ proj ⁻¹' U, ∀ v, projD (EP := EP) (EM := EM) proj p v = 0 → V p v = 0 → v = 0
  equivH : ∀ p ∈ proj ⁻¹' U, ∀ g v, H (act p g) (rightD (EP := EP) act g p v) = rightD (EP := EP) act g p (H p v)
  equivV : ∀ p ∈ proj ⁻¹' U, ∀ g v, V (act p g) (rightD (EP := EP) act g p v) = V p v

private theorem localMaps
    (b : IsSmoothPrincipalBundle (EM := EM) (EP := EP) (EG := EG) proj act)
    {U : Set M} (e : OpenPartialHomeomorph P (M × G))
    (es : e.source = proj ⁻¹' U) (et : e.target = U ×ˢ univ)
    (he : ContMDiffOn 𝓘(ℝ, EP) (𝓘(ℝ, EM).prod 𝓘(ℝ, EG)) ∞ e e.source)
    (hei : ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, EG)) 𝓘(ℝ, EP) ∞ e.symm e.target)
    (efst : ∀ p ∈ e.source, (e p).1 = proj p)
    (esnd : ∀ p ∈ e.source, ∀ g, (e (act p g)).2 = (e p).2 * g) :
    Nonempty (LocalMaps (EM := EM) (EP := EP) (EG := EG) proj act U) := by
  -- Fixing the chart fibre coordinate gives the horizontal projection after differentiation.
  -- Right translation of the fibre coordinate to the identity gives the vertical measurement.
  let c (p : P) : G := (e p).2
  let a (p q : P) : P := e.symm (proj q, c p)
  let f (p q : P) : G := c q * (c p)⁻¹
  have hpU : ∀ {p : P}, p ∈ e.source → proj p ∈ U := by
    intro p hp
    rwa [es] at hp
  have ht : ∀ {x : M} {g : G}, x ∈ U → (x, g) ∈ e.target := by
    intro x g hx
    rw [et]
    exact ⟨hx, mem_univ _⟩
  have ha_src (p : P) {q : P} (hq : q ∈ e.source) : a p q ∈ e.source :=
    e.map_target (ht (hpU hq))
  have ha_e (p : P) {q : P} (hq : q ∈ e.source) : e (a p q) = (proj q, c p) :=
    e.right_inv (ht (hpU hq))
  have ha_self {p : P} (hp : p ∈ e.source) : a p p = p := by
    change e.symm (proj p, (e p).2) = p
    rw [← efst p hp, Prod.eta, e.left_inv hp]
  have hf_self (p : P) : f p p = 1 := mul_inv_cancel _
  have hact {p : P} (hp : p ∈ e.source) (g : G) : act p g ∈ e.source := by
    rw [es, mem_preimage, b.proj_action]
    exact hpU hp
  have hc_eq {p : P} (hp : p ∈ e.source) (g : G) : c (act p g) = c p * g :=
    esnd p hp g
  have hc {p : P} (hp : p ∈ e.source) : ContMDiffAt 𝓘(ℝ, EP) 𝓘(ℝ, EG) ∞ c p :=
    contMDiff_snd.contMDiffAt.comp p (he.contMDiffAt (e.open_source.mem_nhds hp))
  have hsec (p : P) {x : M} (hx : x ∈ U) :
      ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EP) ∞ (fun y : M ↦ e.symm (y, c p)) x :=
    (hei.contMDiffAt (e.open_target.mem_nhds (ht hx))).comp x
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
  have ha {p q : P} (hp : p ∈ e.source) (hq : q ∈ e.source) :
      ContMDiffAt (𝓘(ℝ, EP).prod 𝓘(ℝ, EP)) 𝓘(ℝ, EP) ∞
        (Function.uncurry a) (p, q) := by
    have hc' : ContMDiffAt (𝓘(ℝ, EP).prod 𝓘(ℝ, EP)) 𝓘(ℝ, EG) ∞
        (fun z : P × P ↦ c z.1) (p, q) :=
      ContMDiffAt.comp (g := c) (f := Prod.fst) (p, q) (hc hp) contMDiff_fst.contMDiffAt
    have hπ' : ContMDiffAt (𝓘(ℝ, EP).prod 𝓘(ℝ, EP)) 𝓘(ℝ, EM) ∞
        (fun z : P × P ↦ proj z.2) (p, q) :=
      b.smooth_proj.contMDiffAt.comp (p, q) contMDiff_snd.contMDiffAt
    exact (hei.contMDiffAt (e.open_target.mem_nhds (ht (hpU hq)))).comp (p, q)
      (hπ'.prodMk hc')
  have hf {p q : P} (hp : p ∈ e.source) (hq : q ∈ e.source) :
      ContMDiffAt (𝓘(ℝ, EP).prod 𝓘(ℝ, EP)) 𝓘(ℝ, EG) ∞
        (Function.uncurry f) (p, q) :=
    (ContMDiffAt.comp (g := c) (f := Prod.snd) (p, q) (hc hq)
      contMDiff_snd.contMDiffAt).mul
      ((ContMDiffAt.comp (g := c) (f := Prod.fst) (p, q) (hc hp)
        contMDiff_fst.contMDiffAt).inv)
  have ha_q (p : P) {q : P} (hq : q ∈ e.source) :
      ContMDiffAt 𝓘(ℝ, EP) 𝓘(ℝ, EP) ∞ (a p) q :=
    (hsec p (hpU hq)).comp q b.smooth_proj.contMDiffAt
  have hf_q {p q : P} (hq : q ∈ e.source) :
      ContMDiffAt 𝓘(ℝ, EP) 𝓘(ℝ, EG) ∞ (f p) q :=
    (hc hq).mul contMDiffAt_const
  let H (p : P) : EP →L[ℝ] EP := mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) (a p) p
  let V (p : P) : EP →L[ℝ] EG := mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EG) (f p) p
  refine ⟨⟨H, V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    rw [← es] at hp
    have hh := (ha hp hp).mfderiv a id contMDiffAt_id (m := ∞) (by simp)
    apply hh.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    change inCoordinates EP (TangentSpace 𝓘(ℝ, EP)) EP (TangentSpace 𝓘(ℝ, EP))
      p q p q (H q) = inCoordinates EP (TangentSpace 𝓘(ℝ, EP)) EP (TangentSpace 𝓘(ℝ, EP))
      p q (a p p) (a q q) (H q)
    rw [ha_self hp]
    exact congrArg (fun y : P ↦ inCoordinates EP (TangentSpace 𝓘(ℝ, EP))
      EP (TangentSpace 𝓘(ℝ, EP)) p q p y (H q)) (ha_self hq).symm
  · intro p hp
    rw [← es] at hp
    simpa only [inTangentCoordinates, id_eq, hf_self, V] using
      (hf hp hp).mfderiv f id contMDiffAt_id (m := ∞) (by simp)
  · intro p hp
    rw [← es] at hp
    let s (x : M) := e.symm (x, c p)
    have hs : s (proj p) = p := ha_self hp
    have hU : U ∈ 𝓝 (proj p) := by
      have ht' := e.open_target.mem_nhds (ht (g := c p) (hpU hp))
      have hm : Continuous (fun x : M ↦ (x, c p)) := continuous_id.prodMk continuous_const
      filter_upwards [hm.continuousAt.preimage_mem_nhds ht'] with x hx
      rw [et] at hx
      exact hx.1
    have heq : proj ∘ s =ᶠ[𝓝 (proj p)] id := by
      filter_upwards [hU] with x hx
      exact ((efst _ (e.map_target (ht hx))).symm.trans
        (congrArg Prod.fst (e.right_inv (ht hx))))
    intro v
    refine ⟨mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EP) s (proj p) v, ?_⟩
    have hh := mfderiv_comp_apply_of_eq (proj p)
      (b.smooth_proj.mdifferentiableAt (by simp))
      ((hsec p (hpU hp)).mdifferentiableAt (by simp)) hs v
    rw [heq.mfderiv_eq, mfderiv_id] at hh
    exact hh.symm
  · intro p hp v
    rw [← es] at hp
    have heq : proj ∘ a p =ᶠ[𝓝 p] proj := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      exact ((efst _ (ha_src p hq)).symm.trans (congrArg Prod.fst (ha_e p hq)))
    change projD (EP := EP) (EM := EM) proj p (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) (a p) p v) = _
    have hh := mfderiv_comp_apply_of_eq p (b.smooth_proj.mdifferentiableAt (by simp))
      ((ha_q p hp).mdifferentiableAt (by simp)) (ha_self hp) v
    rw [heq.mfderiv_eq] at hh
    exact hh.symm
  · intro p hp v hv
    rw [← es] at hp
    change mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) ((fun y : M ↦ e.symm (y, c p)) ∘ proj) p v = 0
    have hh := mfderiv_comp_apply p ((hsec p (hpU hp)).mdifferentiableAt (by simp))
      (b.smooth_proj.mdifferentiableAt (by simp)) v
    change _ = (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EP) (fun y : M ↦ e.symm (y, c p)) (proj p))
      (projD (EP := EP) (EM := EM) proj p v) at hh
    rw [hv] at hh
    exact hh.trans (map_zero _)
  · intro p hp v hd hv
    rw [← es] at hp
    let k : P → M × G := fun q ↦ (proj q, f p q)
    let r : M × G → P := fun z ↦ e.symm (z.1, z.2 * c p)
    have hks : k p = (proj p, (1 : G)) := by simp [k, hf_self]
    have hr : ContMDiffAt (𝓘(ℝ, EM).prod 𝓘(ℝ, EG)) 𝓘(ℝ, EP) ∞ r (k p) := by
      have hh : ContMDiff (𝓘(ℝ, EM).prod 𝓘(ℝ, EG))
          (𝓘(ℝ, EM).prod 𝓘(ℝ, EG)) ∞
          (fun z : M × G ↦ (z.1, z.2 * c p)) :=
        contMDiff_fst.prodMk (contMDiff_snd.mul contMDiff_const)
      apply (hei.contMDiffAt (e.open_target.mem_nhds ?_)).comp (k p) hh.contMDiffAt
      rw [hks]
      exact ht (hpU hp)
    have hk := b.smooth_proj.contMDiffAt.prodMk (hf_q (p := p) hp)
    have hkv : mfderiv 𝓘(ℝ, EP) (𝓘(ℝ, EM).prod 𝓘(ℝ, EG)) k p v = 0 := by
      change V p v = 0 at hv
      rw [mfderiv_prodMk (b.smooth_proj.mdifferentiableAt (by simp))
        ((hf_q (p := p) hp).mdifferentiableAt (by simp))]
      change (projD (EP := EP) (EM := EM) proj p v, V p v) = (0, 0)
      rw [hd, hv]
    have heq : r ∘ k =ᶠ[𝓝 p] id := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      change e.symm (proj q, (c q * (c p)⁻¹) * c p) = q
      rw [inv_mul_cancel_right, ← efst q hq]
      exact e.left_inv hq
    have hh := mfderiv_comp_apply p (hr.mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp)) v
    rw [heq.mfderiv_eq, mfderiv_id, hkv, map_zero] at hh
    exact hh
  · intro p hp g v
    rw [← es] at hp
    let R : P → P := fun q ↦ act q g
    have hR : MDifferentiableAt 𝓘(ℝ, EP) 𝓘(ℝ, EP) R p :=
      (smoothRight b g).mdifferentiableAt (by simp)
    have heq : a (R p) ∘ R =ᶠ[𝓝 p] R ∘ a p := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      apply e.injOn (ha_src _ (hact hq g)) (hact (ha_src p hq) g)
      apply Prod.ext
      · rw [efst _ (ha_src _ (hact hq g)), efst _ (hact (ha_src p hq) g)]
        have hproj (x : P) (hx : x ∈ e.source) : proj (a p x) = proj x :=
          (efst _ (ha_src p hx)).symm.trans (congrArg Prod.fst (ha_e p hx))
        change proj (a (R p) (R q)) = proj (act (a p q) g)
        rw [b.proj_action, hproj q hq, ← b.proj_action q g]
        exact (efst _ (ha_src _ (hact hq g))).symm.trans
          (congrArg Prod.fst (ha_e _ (hact hq g)))
      · change (e (a (R p) (R q))).2 = (e (act (a p q) g)).2
        rw [ha_e _ (hact hq g), esnd _ (ha_src p hq), ha_e p hq]
        exact hc_eq hp g
    change mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) (a (R p)) (R p)
      (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) R p v) =
      mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) R p (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) (a p) p v)
    have h₁ := mfderiv_comp_apply p ((ha_q (R p) (hact hp g)).mdifferentiableAt (by simp)) hR v
    have h₂ := mfderiv_comp_apply_of_eq p hR ((ha_q p hp).mdifferentiableAt (by simp)) (ha_self hp) v
    rw [heq.mfderiv_eq] at h₁
    exact h₁.symm.trans h₂
  · intro p hp g v
    rw [← es] at hp
    let R : P → P := fun q ↦ act q g
    have heq : f (R p) ∘ R =ᶠ[𝓝 p] f p := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      change c (act q g) * (c (act p g))⁻¹ = c q * (c p)⁻¹
      rw [hc_eq hq, hc_eq hp, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    change mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EG) (f (R p)) (R p)
      (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EP) R p v) = _
    have hR : MDifferentiableAt 𝓘(ℝ, EP) 𝓘(ℝ, EP) R p :=
      (smoothRight b g).mdifferentiableAt (by simp)
    have hh := mfderiv_comp_apply p ((hf_q (p := R p) (hact hp g)).mdifferentiableAt (by simp)) hR v
    rw [heq.mfderiv_eq] at hh
    exact hh.symm

section Forms

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

private abbrev tangentTriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (x : X) :=
  trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := X)) x

private abbrev formSection {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (B : X → E →L[ℝ] E →L[ℝ] ℝ) (x : X) :
    TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
  ⟨x, B x⟩

private theorem formSection_iff (B : X → E →L[ℝ] E →L[ℝ] ℝ) (x : X) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (formSection B) x ↔
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y ↦ (B y).bilinearComp ((tangentTriv E x).symmL ℝ y)
        ((tangentTriv E x).symmL ℝ y)) x := by
  rw [contMDiffAt_hom_bundle]
  have heq : (fun y ↦ inCoordinates E (TangentSpace 𝓘(ℝ, E)) (E →L[ℝ] ℝ)
      (fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x y x y (B y)) =ᶠ[𝓝 x]
      (fun y ↦ (B y).bilinearComp ((tangentTriv E x).symmL ℝ y)
        ((tangentTriv E x).symmL ℝ y)) := by
    filter_upwards [(tangentTriv E x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x)] with y hy
    ext v w
    have hh := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ)
      (E₃ := Bundle.Trivial X ℝ) (ϕ := B y) (v := v) (w := w) hy hy (by simp)
    change _ = (Bundle.Trivial.trivialization X ℝ).linearMapAt ℝ y
      (B y ((tangentTriv E x).symm y v) ((tangentTriv E x).symm y w)) at hh
    rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply] at hh
    change _ = B y ((tangentTriv E x).symmL ℝ y v) ((tangentTriv E x).symmL ℝ y w)
    rw [Trivialization.symmL_apply _ hy, Trivialization.symmL_apply _ hy]
    exact hh
  exact ⟨fun h ↦ h.2.congr_of_eventuallyEq heq.symm,
    fun h ↦ ⟨contMDiffAt_id, h.congr_of_eventuallyEq heq⟩⟩

private theorem smoothBilinearComp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : X → F →L[ℝ] F →L[ℝ] ℝ} {A : X → E →L[ℝ] F} {x : X}
    (hB : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ B x)
    (hA : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] F) ∞ A x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y ↦ (B y).bilinearComp (A y) (A y)) x := by
  apply ((hA.clm_precomp (F₃ := ℝ)).clm_comp (hB.clm_comp hA)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y ↦ by ext v w; rfl

private theorem smoothPullForm {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    {g : X → Y} {A : X → E →L[ℝ] F} {B : Y → F →L[ℝ] F →L[ℝ] ℝ} {x : X}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x)
    (hA : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] F) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) (@id X) g A x) x)
    (hB : ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (formSection B) (g x)) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (formSection (fun y ↦ (B (g y)).bilinearComp (A y) (A y))) x := by
  apply (formSection_iff _ _).mpr
  have h := ((formSection_iff B (g x)).mp hB).comp x hg
  apply (smoothBilinearComp h hA).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((tangentTriv F (g x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) (g x)))] with y hy
  change g y ∈ (tangentTriv F (g x)).baseSet at hy
  ext v w
  let S := (tangentTriv E x).symmL ℝ y
  let t := tangentTriv F (g x)
  change B (g y) (A y (S v)) (A y (S w)) =
    B (g y) (t.symmL ℝ (g y) (t.continuousLinearMapAt ℝ (g y) (A y (S v))))
      (t.symmL ℝ (g y) (t.continuousLinearMapAt ℝ (g y) (A y (S w))))
  exact congrArg₂ (fun v w : F ↦ B (g y) v w)
    (t.symmL_continuousLinearMapAt hy (A y (S v))).symm
    (t.symmL_continuousLinearMapAt hy (A y (S w))).symm

private theorem form_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB : ∀ v ≠ 0, 0 < B v v) (v : F) : 0 ≤ B v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hB v hv).le

private theorem boundedForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ) (hB : ∀ v ≠ 0, 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : F | B v v < 1} := by
  by_cases h : (Metric.sphere (0 : F) 1).Nonempty
  · have hcont : Continuous (fun v : F ↦ B v v) := B.continuous.clm_apply continuous_id
    obtain ⟨u, hu, hmin⟩ :=
      (isCompact_sphere (0 : F) 1).exists_isMinOn h hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro hh
      simp [hh] at hu
    have hm := hB u hu0
    apply (NormedSpace.isVonNBounded_closedBall ℝ F (max 1 (B u u)⁻¹)).subset
    intro v hv
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hv₁ : ‖v‖ ≤ 1
    · exact hv₁.trans (le_max_left _ _)
    · have hn : 0 < ‖v‖ := by linarith
      have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
        simp [Metric.mem_sphere, norm_smul, abs_of_pos hn, hn.ne']
      have hmul : B u u ≤ ‖v‖⁻¹ * ‖v‖⁻¹ * B v v := by
        simpa [smul_eq_mul, mul_assoc] using hmin hs
      have hq : B u u * (‖v‖ * ‖v‖) ≤ B v v := by
        apply (le_div_iff₀ (mul_pos hn hn)).mp
        simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm] using hmul
      have hq' : B u u * ‖v‖ ≤ 1 := by
        change B v v < 1 at hv
        calc
          B u u * ‖v‖ ≤ B u u * (‖v‖ * ‖v‖) := by
            gcongr
            nlinarith
          _ ≤ 1 := hq.trans hv.le
      have hv₂ : ‖v‖ ≤ (B u u)⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hq')
      exact hv₂.trans (le_max_right _ _)
  · apply (NormedSpace.isVonNBounded_closedBall ℝ F 0).subset
    intro v _
    have hv : v = 0 := by
      by_contra hv
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      exact h ⟨‖v‖⁻¹ • v, by
        simp [Metric.mem_sphere, norm_smul, abs_of_pos hn, hn.ne']⟩
    simp [hv]

private theorem fixedForm (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ B : F →L[ℝ] F →L[ℝ] ℝ, (∀ v w, B v w = B w v) ∧ ∀ v ≠ 0, 0 < B v v := by
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    ((Module.finBasis ℝ F).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv
  let B : F →L[ℝ] F →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap
  refine ⟨B, ?_, ?_⟩
  · intro v w
    change inner ℝ (e v) (e w) = inner ℝ (e w) (e v)
    exact real_inner_comm _ _
  · intro v hv
    change 0 < inner ℝ (e v) (e v)
    exact real_inner_self_pos.mpr fun he ↦ hv (e.map_eq_zero_iff.mp he)

end Forms

private theorem smoothWeightedSum
    {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type*} [∀ p, TopologicalSpace (V p)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℝ (V p)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hproj : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EM) ∞ proj)
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, EM) M univ) (hρ : ρ.IsSubordinate U)
    (A : ∀ i p, V p)
    (hA : ∀ i, ContMDiffOn 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, F)) ∞
      (fun p ↦ TotalSpace.mk' F p (A i p)) (proj ⁻¹' U i)) :
    ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, F)) ∞
      (fun p ↦ TotalSpace.mk' F p (∑ᶠ i, ρ i (proj p) • A i p)) := by
  apply ContMDiff.finsum_section_of_locallyFinite
  · apply (ρ.locallyFinite.preimage_continuous hproj.continuous).subset
    intro i p hp
    exact left_ne_zero_of_smul hp
  · intro i
    refine ContMDiffOn.smul_section_of_tsupport
      (((ρ i).contMDiff.comp hproj).contMDiffOn) ((hU i).preimage hproj.continuous)
      ?_ (hA i)
    exact (tsupport_comp_subset_preimage (ρ i) hproj.continuous).trans
      (preimage_mono (hρ i))

private abbrev endSection (H : P → EP →L[ℝ] EP) (p : P) :
    TotalSpace (EP →L[ℝ] EP)
      (fun p : P ↦ TangentSpace 𝓘(ℝ, EP) p →L[ℝ] TangentSpace 𝓘(ℝ, EP) p) :=
  ⟨p, H p⟩

private theorem endSection_iff (H : P → EP →L[ℝ] EP) (p : P) :
    ContMDiffAt 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP →L[ℝ] EP)) ∞ (endSection H) p ↔
    ContMDiffAt 𝓘(ℝ, EP) 𝓘(ℝ, EP →L[ℝ] EP) ∞
      (inTangentCoordinates 𝓘(ℝ, EP) 𝓘(ℝ, EP) (@id P) id H p) p := by
  rw [contMDiffAt_hom_bundle]
  exact ⟨And.right, fun h ↦ ⟨contMDiffAt_id, h⟩⟩

private theorem smoothEndId :
    ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP →L[ℝ] EP)) ∞
      (endSection (fun _ : P ↦ ContinuousLinearMap.id ℝ EP)) := by
  intro p
  apply (endSection_iff _ _).mpr
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℝ EP)).congr_of_eventuallyEq
  filter_upwards [(tangentTriv EP p).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt EP (TangentSpace 𝓘(ℝ, EP)) p)] with q hq
  ext v
  exact (tangentTriv EP p).continuousLinearMapAt_symmL hq v

set_option maxHeartbeats 1200000 in
private theorem buildMetric
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EG]
    [T2Space M] [SecondCountableTopology M]
    (b : IsSmoothPrincipalBundle (EM := EM) (EP := EP) (EG := EG) proj act)
    (base : SmoothMetric EM M) :
    ∃ lifted : SmoothMetric EP P, IsInvariant act lifted ∧
      IsRiemannianSubmersion proj lifted base := by
  classical
  choose U hU hcover e es et he hei efst esnd using b.local_trivial
  let C (i : M) : LocalMaps (EM := EM) (EP := EP) (EG := EG) proj act (U i) :=
    Classical.choice (localMaps b (e i) (es i) (et i) (he i) (hei i) (efst i) (esnd i))
  letI : LocallyCompactSpace EM := 𝓘(ℝ, EM).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace EM M
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EM) isClosed_univ U hU (fun x _ ↦ Set.mem_iUnion_of_mem x (hcover x))
  -- The partition weights are constant along every fibre.
  let H (p : P) : EP →L[ℝ] EP := ∑ᶠ i, ρ i (proj p) • (C i).H p
  have hHs : ∀ p, H p = ∑ i ∈ ρ.finsupport (proj p), ρ i (proj p) • (C i).H p := by
    intro p
    exact (ρ.sum_finsupport_smul_eq_finsum (x₀ := proj p)
      (fun i _ ↦ (C i).H p)).symm
  have hmem (p : P) (i : M) (hi : i ∈ ρ.finsupport (proj p)) : p ∈ proj ⁻¹' U i :=
    hρ i (subset_closure (((ρ.mem_finsupport (proj p)).mp hi) : ρ i (proj p) ≠ 0))
  have hsH : ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP →L[ℝ] EP)) ∞
      (endSection H) :=
    smoothWeightedSum (V := fun p : P ↦
      TangentSpace 𝓘(ℝ, EP) p →L[ℝ] TangentSpace 𝓘(ℝ, EP) p)
      hU b.smooth_proj ρ hρ (fun i ↦ (C i).H)
      (fun i p hp ↦ ((endSection_iff _ _).mpr ((C i).smoothH p hp)).contMDiffWithinAt)
  let d (p : P) : EP →L[ℝ] EM := projD (EP := EP) (EM := EM) proj p
  let r (p : P) (g : G) : EP →L[ℝ] EP := rightD (EP := EP) act g p
  have hdH (p : P) (v : EP) : d p (H p v) = d p v := by
    rw [hHs]
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    calc
      _ = ∑ i ∈ ρ.finsupport (proj p), ρ i (proj p) • d p v := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show d p ((C i).H p v) = d p v from (C i).projH p (hmem p i hi) v]
      _ = _ := by rw [← Finset.sum_smul, ρ.sum_finsupport (proj p) (mem_univ (proj p))]; simp
  have hkH (p : P) (v : EP) (hv : d p v = 0) : H p v = 0 := by
    rw [hHs, sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [smul_apply, (C i).kerH p (hmem p i hi) v hv, smul_zero]
  have heH (p : P) (g : G) (v : EP) : H (act p g) (r p g v) = r p g (H p v) := by
    rw [hHs (act p g), hHs p, b.proj_action]
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (C i).H (act p g) (r p g v) = r p g ((C i).H p v) from
      (C i).equivH p (hmem p i hi) g v]
  -- J projects onto the kernel of the projection differential.
  let J (p : P) : EP →L[ℝ] EP := ContinuousLinearMap.id ℝ EP - H p
  have hj (p : P) (v : EP) : J p v = v - H p v := rfl
  have hdJ (p : P) (v : EP) : d p (J p v) = 0 := by rw [hj, map_sub, hdH, sub_self]
  have hkJ (p : P) (v : EP) (hv : d p v = 0) : J p v = v := by
    rw [hj, hkH p v hv, sub_zero]
  have heJ (p : P) (g : G) (v : EP) : J (act p g) (r p g v) = r p g (J p v) := by
    rw [hj, hj, heH, map_sub]
  have hsJ : ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP →L[ℝ] EP)) ∞
      (endSection J) := smoothEndId.sub_section hsH
  obtain ⟨B, hBsym, hBpos⟩ := fixedForm EG
  let t := tangentTriv EG (1 : G)
  let L (i : M) (p : P) : EP →L[ℝ] EG := (t.continuousLinearMapAt ℝ 1).comp ((C i).V p)
  let W (i : M) (p : P) : EP →L[ℝ] EP →L[ℝ] ℝ := B.bilinearComp (L i p) (L i p)
  have hsW (i : M) : ContMDiffOn 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP →L[ℝ] EP →L[ℝ] ℝ)) ∞
      (formSection (W i)) (proj ⁻¹' U i) := by
    intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply (formSection_iff _ _).mpr
    have hs := smoothBilinearComp (B := fun _ : P ↦ B)
      contMDiffAt_const ((C i).smoothV p hp)
    apply hs.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q ↦ by
      ext v w
      rfl
  have heL (i : M) (p : P) (hp : p ∈ proj ⁻¹' U i) (g : G) (v : EP) :
      L i (act p g) (r p g v) = L i p v := by
    change t.continuousLinearMapAt ℝ 1 ((C i).V (act p g) (r p g v)) =
      t.continuousLinearMapAt ℝ 1 ((C i).V p v)
    rw [show (C i).V (act p g) (r p g v) = (C i).V p v from (C i).equivV p hp g v]
  have hkL (i : M) (p : P) (hp : p ∈ proj ⁻¹' U i) (v : EP)
      (hd : d p v = 0) (hv : L i p v = 0) : v = 0 := by
    apply (C i).kerV p hp v hd
    have ht : (1 : G) ∈ t.baseSet := mem_baseSet_trivializationAt EG (TangentSpace 𝓘(ℝ, EG)) 1
    have hh := t.symmL_continuousLinearMapAt (R := ℝ) ht ((C i).V p v)
    change t.symmL ℝ 1 (L i p v) = _ at hh
    rw [hv] at hh
    exact (hh.symm.trans (map_zero _))
  let K (p : P) : EP →L[ℝ] EP →L[ℝ] ℝ := ∑ᶠ i, ρ i (proj p) • W i p
  have hsK : ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP →L[ℝ] EP →L[ℝ] ℝ)) ∞
      (formSection K) :=
    smoothWeightedSum (V := fun p : P ↦
      TangentSpace 𝓘(ℝ, EP) p →L[ℝ] TangentSpace 𝓘(ℝ, EP) p →L[ℝ] ℝ)
      hU b.smooth_proj ρ hρ W hsW
  have hK (p : P) (v w : EP) :
      K p v w = ∑ i ∈ ρ.finsupport (proj p), ρ i (proj p) * B (L i p v) (L i p w) := by
    change (∑ᶠ i, ρ i (proj p) • W i p) v w = _
    rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := proj p) (fun i _ ↦ W i p)]
    simp only [W, sum_apply, smul_apply, bilinearComp_apply, smul_eq_mul]
  have heK (p : P) (g : G) (v w : EP) :
      K (act p g) (r p g v) (r p g w) = K p v w := by
    rw [hK, hK, b.proj_action]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heL i p (hmem p i hi), heL i p (hmem p i hi)]
  have hnK (p : P) (v : EP) : 0 ≤ K p v v := by
    rw [hK]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ρ.nonneg i _) (form_nonneg B hBpos _)
  have hpK (p : P) (v : EP) (hd : d p v = 0) (hv : v ≠ 0) : 0 < K p v v := by
    rw [hK]
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ (proj p))
    have hi' : i ∈ ρ.finsupport (proj p) := (ρ.mem_finsupport (proj p)).mpr hi.ne'
    apply Finset.sum_pos' (fun j _ ↦ mul_nonneg (ρ.nonneg j _) (form_nonneg B hBpos _))
    exact ⟨i, hi', mul_pos hi (hBpos _ (fun hh ↦ hv (hkL i p (hmem p i hi') v hd hh)))⟩
  let baseForm (x : M) : EM →L[ℝ] EM →L[ℝ] ℝ := base.inner x
  -- Apply the vertical form only to the vertical components.
  let F (p : P) : EP →L[ℝ] EP →L[ℝ] ℝ :=
    (baseForm (proj p)).bilinearComp (d p) (d p) + (K p).bilinearComp (J p) (J p)
  have hF (p : P) (v w : EP) :
      F p v w = baseForm (proj p) (d p v) (d p w) + K p (J p v) (J p w) := rfl
  have hpF (p : P) (v : EP) (hv : v ≠ 0) : 0 < F p v v := by
    rw [hF]
    by_cases h : d p v = 0
    · simpa [h, hkJ p v h] using hpK p v h hv
    · exact add_pos_of_pos_of_nonneg (base.pos (proj p) _ h) (hnK p _)
  have hsF : ContMDiff 𝓘(ℝ, EP) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP →L[ℝ] EP →L[ℝ] ℝ)) ∞
      (formSection F) := by
    intro p
    have hd' : ContMDiffAt 𝓘(ℝ, EP) 𝓘(ℝ, EP →L[ℝ] EM) ∞
        (inTangentCoordinates 𝓘(ℝ, EP) 𝓘(ℝ, EM) (@id P) proj d p) p :=
      b.smooth_proj.contMDiffAt.mfderiv_const (m := ∞) (by simp)
    have h₁ := smoothPullForm b.smooth_proj.contMDiffAt hd' (base.contMDiff (proj p))
    have h₂ := smoothPullForm (g := id) contMDiffAt_id ((endSection_iff _ _).mp (hsJ p)) (hsK p)
    exact h₁.add_section h₂
  have hsymmetric (p : P) (v w : EP) : F p v w = F p w v := by
    have hbase : baseForm (proj p) (d p v) (d p w) =
        baseForm (proj p) (d p w) (d p v) := base.symm (proj p) (d p v) (d p w)
    rw [hF p v w, hF p w v, hbase, hK p (J p v) (J p w), hK p (J p w) (J p v)]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    exact fun i _ ↦ congrArg (ρ i (proj p) * ·) (hBsym _ _)
  have hinvariant (p : P) (g : G) (v w : EP) :
      F (act p g) (r p g v) (r p g w) = F p v w := by
    have hdr (u : EP) : d (act p g) (r p g u) = d p u := projD_rightD b p g u
    rw [hF (act p g), hF p, b.proj_action, hdr v, hdr w, heJ p g v, heJ p g w, heK]
  have hsubmersion (p : P) (v w : EP)
      (hv : ∀ z : EP, d p z = 0 → F p v z = 0) :
      F p v w = baseForm (proj p) (d p v) (d p w) := by
    have horth := hv (J p v) (hdJ p v)
    rw [hF p v (J p v), hkJ p (J p v) (hdJ p v), hdJ p v, map_zero, zero_add] at horth
    have hzero : J p v = 0 := by
      by_contra hh
      exact (hpK p (J p v) (hdJ p v) hh).ne' horth
    simp only [hF, hzero, map_zero, zero_apply, add_zero]
  let lifted : SmoothMetric EP P :=
    { inner := F
      symm := hsymmetric
      pos := hpF
      isVonNBounded := fun p ↦ boundedForm (F p) (hpF p)
      contMDiff := hsF }
  refine ⟨lifted, ?_, b.smooth_proj, ?_⟩
  · exact fun p g v w ↦ hinvariant p g v w
  · intro p
    refine ⟨(C (proj p)).onto p (hcover (proj p)), ?_⟩
    exact fun v w hv _ ↦ hsubmersion p v w (fun z hz ↦ hv z hz)

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_372424.main := by
  intro EM EP EG M P G
  intros
  exact OMA.buildMetric (EG := EG) (G := G) (by assumption) (by assumption)
