import OMAStatements.S_mo_129486

/-!
# An essential value not detected by any linear image

Answer to the first question of MathOverflow 129486.
Source https://mathoverflow.net/questions/129486
Original formal statement contributed by @deepqntm.
Proof developed with AI assistance.

Over each point of real three-space attach the direction of every affine
map to the plane, leaving that direction free on its zero set. Each
linear image then has arbitrarily small perturbations missing any
prescribed value. For the nonlinear image we use the squared norm minus
one together with the last coordinate. Its zero set is a circle.

A small zero-free perturbation would give a circle-valued map. Each
coordinate circle in each fiber has a continuous argument under that
map, since its parameter space is connected and the corresponding
affine zero set reaches arbitrarily far. First lift over a product of
circles, then pass from fiberwise lifts to a global lift by gluing angle
increments. Restriction to a circle of values with a continuous section
would now force the identity on the circle to have a continuous argument.
-/

noncomputable section

namespace TriLift
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev V := EuclideanSpace ℝ (Fin 2)
def HasLift {Y : Type} [TopologicalSpace Y] (g : Y → Circle) : Prop :=
  ∃ a : Y → ℝ, Continuous a ∧ ∀ y, Circle.exp (a y) = g y
end TriLift

namespace TriLift

abbrev I := (E →ₗ[ℝ] V) × V
abbrev iso : ℂ ≃ₗᵢ[ℝ] V := Complex.orthonormalBasisOneI.repr

def Val (i : I) (z : E) (u : Circle) : Prop :=
  i.1 z - i.2 = ‖i.1 z - i.2‖ • iso (u : ℂ)

def graph : Set (E × (I → Circle)) := {q | ∀ i, Val i q.1 (q.2 i)}
abbrev X := ↥graph
def p (x : X) : E := x.val.1

def φ (z : E) : ℂ := ((‖z‖^2 - 1 : ℝ) : ℂ) + (z 2 : ℂ) * Complex.I

def σ (w : ℂ) : E :=
  WithLp.toLp 2 ![Real.sqrt (1 + w.re / 2 - (w.im / 2)^2), 0, w.im / 2]

end TriLift

namespace TriLift

theorem isClosed_graph : IsClosed graph := by
  have hg : graph = ⋂ i : I, {q : E × (I → Circle) | Val i q.1 (q.2 i)} := by
    ext q
    rw [Set.mem_iInter]
    rfl
  rw [hg]
  apply isClosed_iInter
  intro i
  have hd : Continuous fun q : E × (I → Circle) => i.1 q.1 - i.2 :=
    (i.1.continuous_of_finiteDimensional.comp continuous_fst).sub continuous_const
  have hc : Continuous fun q : E × (I → Circle) => (q.2 i : ℂ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact isClosed_eq hd (hd.norm.smul (iso.continuous.comp hc))

theorem normalX : NormalSpace X := by
  have : SigmaCompactSpace X := isClosed_graph.sigmaCompactSpace
  infer_instance

theorem continuous_p : Continuous p :=
  continuous_fst.comp continuous_subtype_val

theorem closed_p : IsClosedMap p :=
  isClosedMap_fst_of_compactSpace.comp isClosed_graph.isClosedMap_subtype_val

theorem proper_p : IsProperMap p :=
  isProperMap_fst_of_compactSpace.comp isClosed_graph.isClosedEmbedding_subtypeVal.isProperMap

theorem compact_fiber (z : E) : IsCompact (p ⁻¹' {z}) :=
  proper_p.isCompact_preimage isCompact_singleton

theorem val_unique (i : I) (z : E) (u v : Circle) (h : i.1 z ≠ i.2)
    (hu : Val i z u) (hv : Val i z v) : u = v := by
  apply Circle.coe_injective
  apply iso.injective
  exact (smul_right_inj (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))).mp
    (Eq.trans (Eq.symm hu) hv)

theorem val_any (i : I) (z : E) (u : Circle) (h : i.1 z = i.2) :
    Val i z u := by
  simp [Val,h]

theorem val_exists (i : I) (z : E) : ∃ u, Val i z u := by
  by_cases h : i.1 z = i.2
  · exact ⟨1,val_any i z 1 h⟩
  let d := i.1 z - i.2
  have hd : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖‖d‖⁻¹ • iso.symm d‖ = 1 := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hd]
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr hu⟩,?_⟩
  change d = ‖d‖ • iso (‖d‖⁻¹ • iso.symm d)
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hd]

theorem surj_p : Function.Surjective p := by
  intro z
  exact ⟨⟨(z,fun i => (val_exists i z).choose),fun i => (val_exists i z).choose_spec⟩,rfl⟩

theorem connected_fiber (z : E) : IsConnected (p ⁻¹' {z}) := by
  classical
  let u (s : I → Circle) (i : I) : Circle :=
    if i.1 z = i.2 then s i else (val_exists i z).choose
  have hc : Continuous u := by
    apply continuous_pi
    intro i
    by_cases h : i.1 z = i.2
    · simp only [u,if_pos h]
      exact continuous_apply i
    · simp only [u,if_neg h]
      exact continuous_const
  have hv (s : I → Circle) : (z,u s) ∈ graph := by
    intro i
    by_cases h : i.1 z = i.2
    · exact val_any i z _ h
    · change Val i z (u s i)
      simpa only [u,if_neg h] using (val_exists i z).choose_spec
  let m : (I → Circle) → X := fun s => ⟨(z,u s), hv s⟩
  have hm : Continuous m := (continuous_const.prodMk hc).subtype_mk hv
  have hr : p ⁻¹' {z} = Set.range m := by
    ext x
    constructor
    · rintro h
      rcases x with ⟨⟨z',s⟩,hs⟩
      change z' = z at h
      subst z'
      refine ⟨s,Subtype.ext (Prod.ext rfl ?_)⟩
      change u s = s
      funext i
      by_cases h : i.1 z = i.2
      · simp only [u,if_pos h]
      · exact val_unique i z _ _ h (hv s i) (hs i)
    · rintro ⟨s,rfl⟩
      rfl
  rw [hr]
  exact isConnected_range hm

end TriLift

namespace TriLift

theorem continuous_φ : Continuous φ := by
  unfold φ
  fun_prop

theorem continuous_σ : Continuous σ := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem φ_σ (w : ℂ) (hw : ‖w‖ ≤ 1) : φ (σ w) = (2 : ℝ)⁻¹ • w := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
  have hi := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
  have hs : 0 ≤ 1 + w.re / 2 - (w.im / 2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hi.1)]
  have hk : ‖σ w‖ ^ 2 = 1 + w.re / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    rw [div_pow] at hs
    simp [σ,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hs,div_pow]
  unfold φ
  rw [hk]
  apply Complex.ext <;> simp [σ] <;> ring

theorem hlarge (i : I) (z : E) (hz : i.1 z = i.2) :
    ∃ w : E, i.1 w = i.2 ∧ 1 ≤ ‖φ w‖ := by
  have hk : i.1.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [finrank_euclideanSpace_fin]
    decide)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let t : ℝ := (‖z‖ + 2) / ‖v‖
  have ht : 0 ≤ t := div_nonneg (by linarith [norm_nonneg z]) (norm_nonneg _)
  have he : ‖t • v‖ = ‖z‖ + 2 := by
    rw [norm_smul,Real.norm_of_nonneg ht]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)
  let w := z + t • v
  have htwo : 2 ≤ ‖w‖ := by
    have h := norm_sub_le w z
    rw [show w - z = t • v by simp [w],he] at h
    linarith
  have hm : i.1 v = 0 := hv
  refine ⟨w,by simp [w,hz,hm],?_⟩
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (φ w)))
  have hre : (φ w).re = ‖w‖ ^ 2 - 1 := by simp [φ, -Complex.ofReal_pow]
  rw [hre]
  nlinarith

theorem no_essential_linear (L : E →ₗ[ℝ] V) (y : V) :
    ¬ OMA.S_mo_129486.IsEssentialValue (fun x : X => L (p x)) y := by
  rintro ⟨ε,hε,h⟩
  let i : I := (L,y)
  let d (x : X) : V := iso (x.val.2 i : ℂ)
  have hd : Continuous d := by
    have haux : Continuous fun x : X => x.val.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    exact iso.continuous.comp (continuous_subtype_val.comp haux)
  have hn (x : X) : ‖d x‖ = 1 := by
    rw [show d x = iso (x.val.2 i : ℂ) from rfl,LinearIsometryEquiv.norm_map,Circle.norm_coe]
  let g (x : X) := L (p x) + (ε / 2) • d x
  have hg : Continuous g :=
    (L.continuous_of_finiteDimensional.comp continuous_p).add (hd.const_smul (ε / 2))
  have hap (x : X) : dist (g x) (L (p x)) < ε := by
    rw [dist_eq_norm,show g x - L (p x) = (ε/2) • d x by simp [g],norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ ε/2),hn]
    linarith
  obtain ⟨x,hx⟩ := h g hg hap
  have hval : L (p x) - y = ‖L (p x) - y‖ • d x := x.property i
  have he : (‖L (p x) - y‖ + ε/2) • d x = 0 := by
    rw [add_smul,← hval,sub_add_eq_add_sub,
      show L (p x) + (ε/2) • d x = y from hx,sub_self]
  have hne : 0 < ‖L (p x) - y‖ + ε/2 := by linarith [norm_nonneg (L (p x)-y)]
  have hh := (smul_eq_zero.mp he).resolve_left hne.ne'
  have := hn x
  rw [hh,norm_zero] at this
  exact zero_ne_one this

end TriLift

namespace TriLift

open Filter Topology

/-- Descend a continuous real-valued function through the product exponential.
Changing any single coordinate by a period preserves the function, and the
finite replacements converge pointwise to an arbitrary replacement. -/
private theorem angle_descend {I : Type} [DecidableEq I] (F : (I → ℝ) → ℝ)
    (hF : Continuous F)
    (hu : ∀ (x : I → ℝ) (i : I) (t : ℝ), Circle.exp t = Circle.exp (x i) →
       F (Function.update x i t) = F x)
    (x y : I → ℝ) (hxy : ∀ i, Circle.exp (y i) = Circle.exp (x i)) :
    F y = F x := by
  let r : Finset I → I → ℝ := fun s i => if i ∈ s then y i else x i
  have hc (s : Finset I) : F (r s) = F x := by
    induction s using Finset.induction_on with
    | empty =>
      have : r ∅ = x := by funext i; simp [r]
      rw [this]
    | @insert i s hi ih =>
      have he : r (insert i s) = Function.update (r s) i (y i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [r]
        · simp [r, h]
      rw [he, hu _ _ _ (by simpa [r, hi] using hxy i)]
      exact ih
  have hr : Tendsto r atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    have his : i ∈ s := hs (Finset.mem_singleton_self _)
    simp [r,his]
  exact tendsto_nhds_unique ((hF.tendsto y).comp hr)
    (tendsto_const_nhds.congr (fun s => (hc s).symm))

/-- A circle-valued map on a possibly infinite product of circles has a
continuous angle whenever each one-coordinate restriction does. -/
theorem product_lift {I : Type} [DecidableEq I] (g : (I → Circle) → Circle) (hg : Continuous g)
    (h : ∀ (u : I → Circle) (i : I),
        HasLift (fun t : Circle => g (Function.update u i t))) :
    HasLift g := by
  let p (x : I → ℝ) : I → Circle := fun i => Circle.exp (x i)
  have hp : IsOpenQuotientMap p :=
    IsOpenQuotientMap.piMap (f := fun _ : I => (Circle.exp : ℝ → Circle))
      (fun _ => ⟨Circle.exp_surjective, Circle.isCoveringMap_exp.continuous,
                  Circle.isCoveringMap_exp.isOpenMap⟩)
  let G : C((I → ℝ), Circle) := ⟨g ∘ p, hg.comp hp.continuous⟩
  obtain ⟨F, ⟨_, hf⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    G 0 (G 0 : ℂ).arg (Circle.exp_arg (G 0))
  have hF (x : I → ℝ) : Circle.exp (F x) = g (p x) := congrFun hf x
  have hu (x : I → ℝ) (i : I) (t : ℝ) (ht : Circle.exp t = Circle.exp (x i)) :
      F (Function.update x i t) = F x := by
    obtain ⟨a, ha, hl⟩ := h (p x) i
    let d (s : ℝ) := F (Function.update x i s) - a (Circle.exp s)
    have hd : Continuous d :=
      (F.continuous.comp (continuous_const.update i continuous_id)).sub
        (ha.comp Circle.isCoveringMap_exp.continuous)
    have he (s : ℝ) : Circle.exp (d s) = 1 := by
      have ep : p (Function.update x i s) = Function.update (p x) i (Circle.exp s) := by
        funext j
        by_cases e : j = i
        · subst j; simp [p]
        · simp [p,e]
      unfold d
      rw [Circle.exp_sub, hF, ep, hl]
      exact div_self' _
    have eq := Circle.isCoveringMap_exp.const_of_comp hd
      (fun s r => (he s).trans (he r).symm) t (x i)
    unfold d at eq
    rw [Function.update_eq_self, ht] at eq
    exact sub_left_inj.mp eq
  let b (u : I → Circle) : I → ℝ := fun i => (u i : ℂ).arg
  have ep (u : I → Circle) : p (b u) = u := funext fun i => Circle.exp_arg (u i)
  refine ⟨F ∘ b, hp.isQuotientMap.continuous_iff.mpr ?_, fun u => ?_⟩
  · have eq : (F ∘ b) ∘ p = F :=
      funext fun x => angle_descend F F.continuous hu x (b (p x))
        (fun i => congrFun (ep (p x)) i)
    rw [eq]
    exact F.continuous
  · rw [Function.comp_apply, hF, ep]

end TriLift

namespace TriLift
open Set Function Topology

section Glue
variable {X : Type} [TopologicalSpace X]

/-- A lift on one fiber extends to a lift on a saturated open neighborhood. -/
private theorem lift_near_fiber [NormalSpace X] (p : X → E)
    (hp : Continuous p) (hpc : IsClosedMap p) (g : X → Circle) (hg : Continuous g) (b : E)
    (h : HasLift (fun x : ↥(p ⁻¹' {b}) => g x.1)) :
    ∃ (U : Set E) (a : X → ℝ), IsOpen U ∧ b ∈ U ∧
      ∀ x, p x ∈ U → ContinuousAt a x ∧ Circle.exp (a x) = g x := by
  obtain ⟨u,hu,ue⟩ := h
  have hclosed : IsClosed (p ⁻¹' {b}) := isClosed_singleton.preimage hp
  obtain ⟨v,hv⟩ := ContinuousMap.exists_restrict_eq hclosed ⟨u,hu⟩
  let d : X → Circle := fun x => g x / Circle.exp (v x)
  have hd : Continuous d := by
    simpa only [d, div_eq_mul_inv] using! hg.mul (Circle.exp.continuous.comp v.continuous).inv
  have hone (x : X) (hx : p x = b) : d x = 1 := by
    let z : ↥(p ⁻¹' {b}) := ⟨x,hx⟩
    have eq : v x = u z := DFunLike.congr_fun hv z
    change g x / Circle.exp (v x) = 1
    rw [eq, ue z]
    exact div_self' (g x)
  obtain ⟨e,he,heq⟩ := isLocalHomeomorph_circleExp 0
  have het : (1 : Circle) ∈ e.target := by
    rw [← Circle.exp_zero, heq]
    exact e.map_source he
  let U := (p '' (d ⁻¹' e.target)ᶜ)ᶜ
  have ho : IsOpen U := (hpc _ (e.open_target.preimage hd).isClosed_compl).isOpen_compl
  refine ⟨U, fun x => e.symm (d x) + v x, ho, ?_, ?_⟩
  · rintro ⟨x,hx,e'⟩
    apply hx
    exact show d x ∈ e.target from (hone x e').symm ▸ het
  · intro x hx
    have hx' : d x ∈ e.target := by
      by_contra hn
      exact hx ⟨x, hn, rfl⟩
    refine ⟨((e.symm.continuousAt hx').comp hd.continuousAt).add v.continuous.continuousAt, ?_⟩
    have inv : Circle.exp (e.symm (d x)) = d x := by
      rw [heq]
      exact e.right_inv hx'
    rw [Circle.exp_add, inv]
    exact div_mul_cancel (g x) (Circle.exp (v x))

/-- The increment between two points of a connected fiber
is independent of the chosen lift. -/
private theorem lift_increment {s : Set X} (hs : IsConnected s)
    {a b : X → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (h : ∀ x ∈ s, Circle.exp (a x) = Circle.exp (b x))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    a x - a y = b x - b y := by
  have he : EqOn (Circle.exp ∘ (fun t => a t - b t)) (Circle.exp ∘
      (fun _ => a y - b y)) s := by
    intro t ht
    simp only [Function.comp_apply, Circle.exp_sub, h t ht, h y hy, div_self']
  have hxy : a x - b x = a y - b y :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hs.isPreconnected
      (ha.sub hb) continuousOn_const he hy rfl hx
  linarith

private theorem lift_quotient (p : X → E) (hp : Continuous p)
    (hpc : IsClosedMap p) (hps : Surjective p)
    (g : X → Circle) (hg : Continuous g)
    (he : ∀ x y, p x = p y → g x = g y) :
    HasLift g := by
  let f : E → Circle := fun b => g (surjInv hps b)
  have hf : f ∘ p = g := funext fun x => he _ _ (surjInv_eq hps (p x))
  have fc : Continuous f := (hpc.isQuotientMap hp hps).continuous_iff.mpr (hf.symm ▸ hg)
  obtain ⟨F, ⟨_,hF⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨f,fc⟩ : C(E,Circle)) 0 (f 0 : ℂ).arg (Circle.exp_arg _)
  exact ⟨F ∘ p, F.continuous.comp hp, fun x => (congrFun hF (p x)).trans (congrFun hf x)⟩

private def pullPart (p : X → E) (hp : Continuous p)
    (ρ : PartitionOfUnity E E univ) : PartitionOfUnity E X univ where
  toFun i := ⟨fun x => ρ i (p x), (ρ i).continuous.comp hp⟩
  locallyFinite' := ρ.locallyFinite.preimage_continuous hp
  nonneg' := fun i x => ρ.nonneg i (p x)
  sum_eq_one' := fun x _ => ρ.sum_eq_one (mem_univ (p x))
  sum_le_one' := fun x => ρ.sum_le_one (p x)

private theorem glue_increment (p : X → E) (hcon : ∀ b, IsConnected (p ⁻¹' {b}))
    (g : X → Circle) (U : E → Set E) (a : E → X → ℝ)
    (hl : ∀ b x, p x ∈ U b → ContinuousAt (a b) x ∧ Circle.exp (a b x) = g x)
    (ρ : PartitionOfUnity E E univ) (hρ : ρ.IsSubordinate U)
    (x y : X) (hxy : p x = p y) :
    (g x / Circle.exp (∑ᶠ i, ρ i (p x) • a i x)) =
       g y / Circle.exp (∑ᶠ i, ρ i (p y) • a i y) := by
  classical
  let b := p y
  have ex : p x = b := hxy
  have ey : p y = b := rfl
  rw [ex, ey]
  let s := p ⁻¹' {b}
  have hx : x ∈ s := ex
  have hy : y ∈ s := ey
  have good (i) (hi : i ∈ ρ.finsupport b) : b ∈ U i :=
    hρ i (subset_closure ((ρ.mem_finsupport b).mp hi))
  obtain ⟨j,hj⟩ := ρ.exists_pos (mem_univ b)
  have hj' : b ∈ U j := hρ j (subset_closure hj.ne')
  have onfiber (i) (hi : b ∈ U i) (t : X) (ht : t ∈ s) :
      ContinuousAt (a i) t ∧ Circle.exp (a i t) = g t :=
    hl i t (by rwa [show p t = b from ht])
  have inc (i) (hi : i ∈ ρ.finsupport b) :
      a i x - a i y = a j x - a j y :=
    lift_increment (hcon b)
      (fun t ht => (onfiber i (good i hi) t ht).1.continuousWithinAt)
      (fun t ht => (onfiber j hj' t ht).1.continuousWithinAt)
      (fun t ht => (onfiber i (good i hi) t ht).2.trans (onfiber j hj' t ht).2.symm) hx hy
  have finiteSum (t : X) : (∑ᶠ i, ρ i b • a i t) = ∑ i ∈ ρ.finsupport b, ρ i b • a i t :=
    (ρ.sum_finsupport_smul_eq_finsum (x₀ := b) (fun i _ => a i t)).symm
  have eq : (∑ᶠ i, ρ i b • a i x) - (∑ᶠ i, ρ i b • a i y) = a j x - a j y := by
    rw [finiteSum x, finiteSum y, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ ρ.finsupport b, ρ i b • (a j x - a j y) := Finset.sum_congr rfl
        (fun i hi => by rw [← smul_sub, inc i hi])
      _ = _ := by rw [← Finset.sum_smul, ρ.sum_finsupport (mem_univ b), one_smul]
  have ee := congrArg (fun z => Circle.exp z) eq
  simp only [Circle.exp_sub, (onfiber j hj' x hx).2, (onfiber j hj' y hy).2] at ee
  rw [div_eq_div_iff_div_eq_div]
  exact ee.symm

/-- A circle map on the total space lifts if it lifts along every
connected fiber of a closed continuous surjection to Euclidean space. -/
theorem global_lift [NormalSpace X] [T2Space X] (p : X → E)
    (hp : Continuous p) (hpc : IsClosedMap p) (hps : Function.Surjective p)
    (_hc : ∀ b, IsCompact (p ⁻¹' {b})) (hcon : ∀ b, IsConnected (p ⁻¹' {b}))
    (g : X → Circle) (hg : Continuous g)
    (h : ∀ b : E, HasLift (fun x : ↥(p ⁻¹' {b}) => g x.1)) : HasLift g := by
  classical
  choose U a ho hu hl using fun b => lift_near_fiber p hp hpc g hg b (h b)
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun b _ => mem_iUnion.mpr ⟨b,hu b⟩)
  let H : X → ℝ := fun x => ∑ᶠ i, ρ i (p x) • a i x
  have hH : Continuous H := by
    apply (pullPart p hp ρ).continuous_finsum_smul (g := a)
    intro i x hx
    have hx' : p x ∈ tsupport (ρ i) := hp.closure_preimage_subset (support (ρ i)) hx
    exact (hl i x (hρ i hx')).1
  have hc : Continuous (fun x => g x / Circle.exp (H x)) := by
    simpa only [div_eq_mul_inv] using! hg.mul (Circle.exp.continuous.comp hH).inv
  obtain ⟨F,hF,he⟩ := lift_quotient p hp hpc hps _ hc (glue_increment p hcon g U a hl ρ hρ)
  refine ⟨fun x => F x + H x, hF.add hH, ?_⟩
  intro x
  rw [Circle.exp_add, he x]
  exact div_mul_cancel _ _

end Glue
end TriLift

namespace TriLift

/-- The identity on the circle has no continuous real angle. -/
private theorem no_angle_identity (A : Circle → ℝ) (hA : Continuous A)
    (ha : ∀ w, Circle.exp (A w) = w) : False := by
  let d (t : ℝ) := A (Circle.exp t) - t
  have hd : Continuous d := (hA.comp Circle.isCoveringMap_exp.continuous).sub continuous_id
  have he (t : ℝ) : Circle.exp (d t) = 1 := by
    unfold d
    rw [Circle.exp_sub, ha]
    exact div_self' _
  have eq := Circle.isCoveringMap_exp.const_of_comp hd
    (fun t r => (he t).trans (he r).symm) (2 * Real.pi) 0
  unfold d at eq
  rw [Circle.exp_zero, Circle.exp_two_pi] at eq
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne' (sub_right_inj.mp eq)

/-- A lift on a preimage descends through a closed surjection with connected
fibres. A section of the circle-valued map then gives an impossible angle. -/
theorem lifted_section_absurd {Y : Type} [TopologicalSpace Y] (p : Y → E)
    (hp : Continuous p) (hpc : IsClosedMap p) (hps : Function.Surjective p)
    (hcon : ∀ b, IsConnected (p ⁻¹' {b})) (S : Set E) (f : ↥S → Circle)
    (s : Circle → ↥S) (hs : Continuous s) (hfs : ∀ w, f (s w) = w)
    (h : HasLift (fun y : ↥(p ⁻¹' S) => f ⟨p y.1, y.2⟩)) : False := by
  obtain ⟨A, hA, ha⟩ := h
  let q := S.restrictPreimage p
  have hq : Topology.IsQuotientMap q :=
    (hpc.restrictPreimage S).isQuotientMap hp.restrictPreimage (S.restrictPreimage_surjective hps)
  have ha' (y) : Circle.exp (A y) = f (q y) := ha y
  have hfib (b : ↥S) (y z : ↥(p ⁻¹' S)) (hy : q y = b) (hz : q z = b) : A y = A z := by
    let B := p ⁻¹' ({b.1} : Set E)
    let : ConnectedSpace ↥B := isConnected_iff_connectedSpace.mp (hcon b.1)
    have sub : B ⊆ p ⁻¹' S := fun x hx => show p x ∈ S from (show p x = b.1 from hx).symm ▸ b.2
    let j : ↥B → ↥(p ⁻¹' S) := Set.inclusion sub
    have hj (x : ↥B) : q (j x) = b := Subtype.ext x.2
    have he (x : ↥B) : Circle.exp ((A ∘ j) x) = f b := (ha' (j x)).trans (congrArg f (hj x))
    exact Circle.isCoveringMap_exp.const_of_comp (hA.comp (continuous_inclusion sub))
      (fun x x' => (he x).trans (he x').symm)
      ⟨y.1, congrArg Subtype.val hy⟩ ⟨z.1, congrArg Subtype.val hz⟩
  obtain ⟨r, hr⟩ := hq.surjective.hasRightInverse
  have hdesc : Continuous (A ∘ r) := by
    apply hq.continuous_iff.mpr
    have he : (A ∘ r) ∘ q = A := funext fun y => hfib (q y) _ _ (hr _) rfl
    rw [he]
    exact hA
  apply no_angle_identity ((A ∘ r) ∘ s) (hdesc.comp hs)
  intro w
  exact (ha' (r (s w))).trans ((congrArg f (hr (s w))).trans (hfs w))

end TriLift

namespace TriLift
open Set Topology

section Angles
variable {Y : Type} [TopologicalSpace Y]

/-- A perturbation by less than a unit chord preserves the ability to choose
a continuous argument. We only need the branch at 1 of the argument. -/
theorem lift_near {u v : Y → Circle} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ y, ‖(v y : ℂ) - (u y : ℂ)‖ < 1) (hl : HasLift u) : HasLift v := by
  obtain ⟨a, ha, ea⟩ := hl
  let r : Y → Circle := fun y => v y / u y
  have hr : Continuous r := hv.div' hu
  have hn (y : Y) : (r y : ℂ) ∈ Complex.slitPlane := by
    have h1 : ‖(r y : ℂ) - 1‖ < 1 := by
      unfold r
      rw [Circle.coe_div, div_sub_one (u y).coe_ne_zero, norm_div,
        Circle.norm_coe, div_one]
      exact h y
    have h2 := Complex.mem_slitPlane_of_norm_lt_one h1
    rwa [add_sub_cancel] at h2
  have hb : Continuous (fun y => Complex.arg (r y : ℂ)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (Complex.continuousAt_arg (hn y)).comp (f := fun z => (r z : ℂ)) (continuous_subtype_val.comp hr).continuousAt
  refine ⟨fun y => Complex.arg (r y : ℂ) + a y, hb.add ha, fun y => ?_⟩
  rw [Circle.exp_add, Circle.exp_arg, ea]
  exact div_mul_cancel _ _

/-- Liftability along a compact parameter is locally constant in a
continuous family. No local path connectedness of the parameter space
is needed. -/
theorem propagate [PreconnectedSpace Y] (G : Y × Circle → Circle)
    (hG : Continuous G) (y₀ : Y) (hi : HasLift (fun t => G (y₀,t))) :
    ∀ y : Y, HasLift (fun t => G (y,t)) := by
  let S := {y : Y | HasLift (fun t => G (y,t))}
  have hc (y : Y) : Continuous (fun t => G (y,t)) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have loc (y : Y) : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, z ∈ S ↔ y ∈ S := by
    let W := {q : Y × Circle | ‖(G q : ℂ) - (G (y,q.2) : ℂ)‖ < 1}
    have hw : IsOpen W :=
      isOpen_lt ((continuous_subtype_val.comp hG).sub
        ((continuous_subtype_val.comp (hc y)).comp continuous_snd)).norm continuous_const
    have hsub : ({y} : Set Y) ×ˢ (univ : Set Circle) ⊆ W := by
      rintro ⟨z,t⟩ ⟨hz,_⟩
      change z = y at hz
      subst z
      simp [W]
    obtain ⟨U,V,hU,_,hy,hV,hW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hw hsub
    refine ⟨U,hU,hy rfl,fun z hz => ?_⟩
    have hdist (t : Circle) : ‖(G (z,t) : ℂ) - (G (y,t) : ℂ)‖ < 1 :=
      hW (show (z,t) ∈ U ×ˢ V from ⟨hz,hV (mem_univ _)⟩)
    exact ⟨lift_near (hc z) (hc y) (fun t => by rw [norm_sub_rev]; exact hdist t),
      lift_near (hc y) (hc z) hdist⟩
  have hcl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro y hy
      obtain ⟨u,hu,hyu,he⟩ := loc y
      exact ⟨u,fun z hz h => hy ((he z hz).mp h),hu,hyu⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro y hy
      obtain ⟨u,hu,hyu,he⟩ := loc y
      exact ⟨u,fun z hz => (he z hz).mpr hy,hu,hyu⟩
  intro y
  change y ∈ S
  rw [hcl.eq_univ ⟨y₀,hi⟩]
  trivial

def unitDir (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem unitDir_cont {F : Y → ℂ} (hf : Continuous F) (hn : ∀ y, F y ≠ 0) :
    Continuous (fun y => unitDir (F y) (hn y)) :=
  ((hf.norm.inv₀ fun y => norm_ne_zero_iff.mpr (hn y)).smul hf).subtype_mk _

theorem scale_unitDir (z : ℂ) (h : z ≠ 0) :
    ‖z‖ • (unitDir z h : ℂ) = z :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z

theorem normalize_near (z : ℂ) (hz : z ≠ 0) (v : Circle) (r : ℝ)
    (hr : 1/2 ≤ r) (h : ‖z - r • (v : ℂ)‖ < 1/8) :
    ‖(unitDir z hz : ℂ) - (v : ℂ)‖ < 1 := by
  let u : ℂ := unitDir z hz
  have hpos : 0 < r := by linarith
  have hh := abs_norm_sub_norm_le (r • (v : ℂ)) z
  rw [norm_smul, Real.norm_of_nonneg hpos.le, Circle.norm_coe, mul_one, norm_sub_rev] at hh
  have e : r • (u - (v : ℂ)) = (r - ‖z‖) • u + (z - r • (v : ℂ)) := by
    rw [smul_sub, sub_smul, show ‖z‖ • u = z from scale_unitDir z hz]
    abel
  have k := norm_add_le ((r - ‖z‖) • u) (z - r • (v : ℂ))
  rw [← e, norm_smul, Real.norm_of_nonneg hpos.le, norm_smul, Real.norm_eq_abs,
    show ‖u‖ = 1 from Circle.norm_coe _, mul_one] at k
  apply lt_of_mul_lt_mul_left _ hpos.le
  change r * ‖u - (v : ℂ)‖ < r * 1
  linarith

end Angles
end TriLift

namespace TriLift
open Set Function Topology

section FiberArgument
open scoped Classical

/-- Replace a freely variable angular coordinate on the inverse image
of its entire affine zero set. -/
private def setArg (i : I) (x : X) (h : i.1 (p x) = i.2) (t : Circle) : X :=
  ⟨(p x, Function.update x.val.2 i t), by
    intro j
    change Val j (p x) (Function.update x.val.2 i t j)
    by_cases e : j = i
    · subst j
      exact val_any i (p x) _ h
    · rw [Function.update_of_ne e]
      exact x.property j⟩

private theorem angle_lift (g : X → Circle) (hg : Continuous g)
    (hfar : ∀ z : E, 1 ≤ ‖φ z‖ → HasLift (fun x : ↥(p ⁻¹' {z}) => g x.1))
    (hlarge : ∀ i : I, ∀ z : E, (i.1 z = i.2) → ∃ w : E, i.1 w = i.2 ∧ 1 ≤ ‖φ w‖)
    (i : I) (x : X) (h : i.1 (p x) = i.2) :
    HasLift (fun t : Circle => g (setArg i x h t)) := by
  let T : Set E := i.1 ⁻¹' {i.2}
  let S : Set X := p ⁻¹' T
  have ht : IsClosed T := isClosed_singleton.preimage i.1.continuous_of_finiteDimensional
  have hct : IsConnected T :=
    ((convex_singleton i.2).linear_preimage i.1).isConnected ⟨p x,h⟩
  have hs : IsConnected S := Topology.IsCoinducing.isConnected_preimage_of_isClosed
    connected_fiber (closed_p.isQuotientMap continuous_p surj_p).isCoinducing ht hct
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hs
  let A : S × Circle → X := fun q => setArg i q.1.val q.1.property q.2
  have hc : Continuous A := by
    have c : Continuous (fun q : S × Circle => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have cu : Continuous (fun q : S × Circle => Function.update q.1.val.val.2 i q.2) :=
      (continuous_snd.comp (continuous_subtype_val.comp c)).update i continuous_snd
    exact ((continuous_p.comp c).prodMk cu).subtype_mk _
  obtain ⟨w,hi,hw⟩ := hlarge i (p x) h
  obtain ⟨y,hy⟩ := surj_p w
  let y₀ : S := ⟨y, show i.1 (p y) = i.2 from hy.symm ▸ hi⟩
  have h0 : HasLift (fun t => (g ∘ A) (y₀,t)) := by
    obtain ⟨v,hv,he⟩ := hfar w hw
    let a : Circle → ↥(p ⁻¹' {w}) := fun t => ⟨A (y₀,t),hy⟩
    have ha : Continuous a := (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    exact ⟨v ∘ a,hv.comp ha,fun t => he (a t)⟩
  exact propagate (g ∘ A) (hg.comp hc) y₀ h0 ⟨x,h⟩

/-- Every fiber is a retract of the product of angular coordinates.
Varying a single free coordinate produces a liftable loop by moving
along the corresponding affine zero set to a distant fiber. -/
theorem fiber_lift (g : X → Circle) (hg : Continuous g)
    (hfar : ∀ z : E, 1 ≤ ‖φ z‖ → HasLift (fun x : ↥(p ⁻¹' {z}) => g x.1))
    (hlarge : ∀ i : I, ∀ z : E, (i.1 z = i.2) → ∃ w : E, i.1 w = i.2 ∧ 1 ≤ ‖φ w‖)
    (z : E) : HasLift (fun x : ↥(p ⁻¹' {z}) => g x.1) := by
  let u (s : I → Circle) (i : I) : Circle :=
    if i.1 z = i.2 then s i else (val_exists i z).choose
  have hc : Continuous u := by
    apply continuous_pi
    intro i
    by_cases h : i.1 z = i.2
    · simp only [u,if_pos h]
      exact continuous_apply i
    · simp only [u,if_neg h]
      exact continuous_const
  have hv (s : I → Circle) : (z,u s) ∈ graph := by
    intro i
    by_cases h : i.1 z = i.2
    · exact val_any i z _ h
    · change Val i z (u s i)
      simpa only [u,if_neg h] using (val_exists i z).choose_spec
  let m : (I → Circle) → X := fun s => ⟨(z,u s), hv s⟩
  have hm : Continuous m := (continuous_const.prodMk hc).subtype_mk hv
  have hloop (s : I → Circle) (i : I) :
      HasLift (fun t => (g ∘ m) (Function.update s i t)) := by
    by_cases h : i.1 z = i.2
    · have eq : (fun t => (g ∘ m) (Function.update s i t)) =
          (fun t => g (setArg i (m s) h t)) := by
        funext t
        apply congrArg g
        refine Subtype.ext (Prod.ext rfl ?_)
        change u (Function.update s i t) = Function.update (u s) i t
        funext j
        by_cases e : j = i
        · subst j
          simp [u,h]
        · simp only [u,Function.update_of_ne e]
      rw [eq]
      exact angle_lift g hg hfar hlarge i (m s) h
    · have eq (t : Circle) : m (Function.update s i t) = m s := by
        refine Subtype.ext (Prod.ext rfl ?_)
        change u (Function.update s i t) = u s
        funext j
        by_cases e : j = i
        · subst j
          simp only [u,if_neg h]
        · simp only [u,Function.update_of_ne e]
      refine ⟨fun _ => (g (m s) : ℂ).arg,continuous_const,fun t => ?_⟩
      exact (Circle.exp_arg (g (m s))).trans (congrArg g (eq t).symm)
  obtain ⟨F,hF,he⟩ := product_lift (g ∘ m) (hg.comp hm) hloop
  let r : ↥(p ⁻¹' {z}) → (I → Circle) := fun x => x.val.val.2
  have hr : Continuous r :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have retract (x : ↥(p ⁻¹' {z})) : m (r x) = x.val := by
    rcases x with ⟨⟨⟨z',s⟩,hs⟩,hz⟩
    change z' = z at hz
    subst z'
    refine Subtype.ext (Prod.ext rfl ?_)
    change u s = s
    funext i
    by_cases h : i.1 z = i.2
    · simp only [u,if_pos h]
    · exact val_unique i z _ _ h (hv s i) (hs i)
  refine ⟨F ∘ r,hF.comp hr,fun x => ?_⟩
  rw [comp_apply, he, comp_apply, retract x]

end FiberArgument
end TriLift

namespace TriLift
open Set

/-- A restriction to the inverse image of a point where the reference
function stays away from zero has its direction in one short arc. -/
theorem far_lift (F : X → ℂ) (hc : Continuous F) (hn : ∀ x, F x ≠ 0)
    (ha : ∀ x, ‖F x - φ (p x)‖ < 1/8) (z : E) (hz : 1 ≤ ‖φ z‖) :
    HasLift (fun x : ↥(p ⁻¹' {z}) => unitDir (F x.1) (hn x.1)) := by
  have hφ : φ z ≠ 0 := norm_pos_iff.mp (by linarith)
  let c := unitDir (φ z) hφ
  have h₀ : HasLift (fun _ : ↥(p ⁻¹' {z}) => c) :=
    ⟨fun _ => Complex.arg (c : ℂ), continuous_const, fun _ => Circle.exp_arg c⟩
  refine lift_near continuous_const ((unitDir_cont hc hn).comp continuous_subtype_val) ?_ h₀
  intro x
  apply normalize_near _ _ c ‖φ z‖ (by linarith)
  rw [show ‖φ z‖ • (c : ℂ) = φ z from scale_unitDir _ _]
  have h := ha x.1
  rwa [show p x.1 = z from x.2] at h

/-- There is a circle of values of the reference function with a
continuous section. A global choice of angle for any sufficiently close
nonzero perturbation would give a continuous argument on that circle. -/
theorem obstruction (F : X → ℂ) (hc : Continuous F) (hn : ∀ x, F x ≠ 0)
    (ha : ∀ x, ‖F x - φ (p x)‖ < 1/8)
    (hl : HasLift (fun x => unitDir (F x) (hn x))) : False := by
  let S : Set E := {z | ‖φ z‖ = 1/2}
  have hmem (w : Circle) : σ (w : ℂ) ∈ S := by
    change ‖φ (σ (w : ℂ))‖ = 1/2
    rw [φ_σ _ (Circle.norm_coe w).le, norm_smul, Circle.norm_coe]
    norm_num
  let s : Circle → ↥S := fun w => ⟨σ w,hmem w⟩
  have hs : Continuous s :=
    (continuous_σ.comp continuous_subtype_val).subtype_mk _
  have hne (z : ↥S) : φ z ≠ 0 := by
    apply norm_pos_iff.mp
    rw [show ‖φ z‖ = 1/2 from z.property]
    norm_num
  let f : ↥S → Circle := fun z => unitDir (φ z) (hne z)
  have hf : Continuous f := unitDir_cont (continuous_φ.comp continuous_subtype_val) hne
  have he (w : Circle) : f (s w) = w := by
    apply Subtype.ext
    change ‖φ (σ w)‖⁻¹ • φ (σ w) = (w : ℂ)
    rw [show ‖φ (σ w)‖ = 1/2 from hmem w, φ_σ _ (Circle.norm_coe w).le, smul_smul]
    norm_num
  apply lifted_section_absurd p continuous_p closed_p surj_p connected_fiber S f s hs he
  obtain ⟨a,hc',he'⟩ := hl
  have h₀ : HasLift (fun x : ↥(p ⁻¹' S) => unitDir (F x) (hn x)) :=
    ⟨fun x => a x, hc'.comp continuous_subtype_val, fun x => he' x⟩
  refine lift_near ((unitDir_cont hc hn).comp continuous_subtype_val)
    (hf.comp (continuous_p.restrictPreimage (s := S))) ?_ h₀
  intro x
  rw [norm_sub_rev]
  change ‖(unitDir (F x) (hn x) : ℂ) - (f ⟨p x,x.2⟩ : ℂ)‖ < 1
  apply normalize_near _ _ _ ‖φ (p x)‖ (le_of_eq (Eq.symm (show ‖φ (p x)‖ = 1/2 from x.2)))
  have eq : ‖φ (p x)‖ • (f ⟨p x,x.2⟩ : ℂ) = φ (p x) :=
    scale_unitDir _ (hne ⟨p x,x.2⟩)
  rw [eq]
  exact ha x

theorem essential_if (move : ∀ g : X → Circle, Continuous g →
      (∀ z : E, 1 ≤ ‖φ z‖ → HasLift (fun x : ↥(p ⁻¹' {z}) => g x.1)) →
      ∀ z : E, HasLift (fun x : ↥(p ⁻¹' {z}) => g x.1)) :
    OMA.S_mo_129486.IsEssentialValue ((iso ∘ φ) ∘ p) 0 := by
  refine ⟨1/8,by norm_num,?_⟩
  intro G hG ha
  by_contra! hn
  let F : X → ℂ := fun x => iso.symm (G x)
  have hF : Continuous F := iso.symm.continuous.comp hG
  have hN (x : X) : F x ≠ 0 := by
    intro hx
    apply hn x
    exact iso.symm.injective (hx.trans (map_zero iso.symm).symm)
  have hA (x : X) : ‖F x - φ (p x)‖ < 1/8 := by
    have h := ha x
    change dist (G x) (iso (φ (p x))) < 1/8 at h
    rwa [← iso.symm.dist_map, iso.symm_apply_apply, dist_eq_norm] at h
  have : NormalSpace X := normalX
  apply obstruction F hF hN hA
  exact global_lift p continuous_p closed_p surj_p compact_fiber connected_fiber _
    (unitDir_cont hF hN) (move _ (unitDir_cont hF hN) (far_lift F hF hN hA))

end TriLift

namespace TriLift

/-- A fixed nonlinear image has the essential value zero. -/
theorem essential_zero : OMA.S_mo_129486.IsEssentialValue ((iso ∘ φ) ∘ p) 0 :=
  essential_if (fun g hg hfar => fiber_lift g hg hfar hlarge)

end TriLift

open TriLift in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129486.main) := by
  intro h
  obtain ⟨L,y,hy⟩ := h X 2 3 (by decide) p (iso ∘ φ) continuous_p
    (iso.continuous.comp continuous_φ) ⟨0,essential_zero⟩
  exact no_essential_linear L y hy
