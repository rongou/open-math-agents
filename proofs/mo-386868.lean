import OMAStatements.S_mo_386868

open OMA.S_mo_386868 TopologicalSpace Set

namespace OMA.P_mo_386868

def U (i : Bool) : Opens Circle :=
  ⟨{(if i then (1 : Circle) else -1)}ᶜ, isOpen_compl_singleton⟩

lemma Ucover : IsOpenCover U := by
  apply IsOpenCover.mk
  apply top_le_iff.mp
  intro x hx
  rw [Opens.mem_iSup]
  by_cases h : x = 1
  · refine ⟨false, ?_⟩
    change x ≠ -1
    rw [h]
    exact Ne.symm (Circle.neg_ne_self 1)
  · exact ⟨true, h⟩

lemma im_ne (x : Circle) (h₀ : x ∈ U false) (h₁ : x ∈ U true) :
    (x : ℂ).im ≠ 0 := by
  change x ≠ -1 at h₀
  change x ≠ 1 at h₁
  intro h
  have hn := Circle.normSq_coe x
  rw [Complex.normSq_apply, h] at hn
  have hr : (x : ℂ).re = 1 ∨ (x : ℂ).re = -1 := by
    have hh : ((x : ℂ).re - 1) * ((x : ℂ).re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith
    · right; linarith
  rcases hr with hr | hr
  · apply h₁
    apply Circle.ext
    exact Complex.ext (by simpa using hr) (by simpa using h)
  · apply h₀
    apply Circle.ext
    exact Complex.ext (by simpa using hr) (by simpa using h)

noncomputable def val (i j : Bool) (x : Circle) : ℤ :=
  if i = j then 0 else if (x : ℂ).im > 0 then (if i then -1 else 1) else 0

noncomputable def co : CechOneCocycle U ℤ where
  value i j := ⟨fun x => val i j x, by
    classical
    by_cases hij : i = j
    · apply IsLocallyConstant.of_constant
      simp [val, hij]
    · apply (IsLocallyConstant.iff_exists_open _).2
      intro x
      have hn : ((x.val : Circle) : ℂ).im ≠ 0 := by
        cases i <;> cases j <;> simp_all
        · exact im_ne x.val x.property.1 x.property.2
        · exact im_ne x.val x.property.2 x.property.1
      have hc : Continuous (fun y : ↥(U i ⊓ U j) => ((y.val : Circle) : ℂ).im) :=
        Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
      rcases lt_or_gt_of_ne hn with h | h
      · refine ⟨{y | ((y.val : Circle) : ℂ).im < 0}, isOpen_lt hc continuous_const, h, ?_⟩
        intro y hy
        change ((y.val : Circle) : ℂ).im < 0 at hy
        simp [val, hij, not_lt.mpr h.le, not_lt.mpr hy.le]
      · refine ⟨{y | 0 < ((y.val : Circle) : ℂ).im}, isOpen_lt continuous_const hc, h, ?_⟩
        intro y hy
        change 0 < ((y.val : Circle) : ℂ).im at hy
        simp [val, hij, h, hy]⟩
  cocycle i j k x hi hj hk := by
    change val i j x + val j k x = val i k x
    by_cases hx : (x : ℂ).im > 0 <;> cases i <;> cases j <;> cases k <;> norm_num [val, hx]

lemma glue {M : Type*} [TopologicalSpace M] {ι : Type*} {W : ι → Opens M}
    (c : CechOneCocycle W ℤ) {κ : Type*} {V : κ → Opens M} (hV : IsOpenCover V)
    (r : κ → ι) (hr : ∀ a, V a ≤ W (r a))
    (b : ∀ a, LocallyConstant ↥(V a) (ZMod 2))
    (hb : ∀ (a d : κ) (x : M) (ha : x ∈ V a) (hd : x ∈ V d),
      (c.value (r a) (r d) ⟨x, ⟨hr a ha, hr d hd⟩⟩ : ZMod 2) =
      b d ⟨x, hd⟩ - b a ⟨x, ha⟩) :
    ∃ B : ∀ i, LocallyConstant ↥(W i) (ZMod 2),
      ∀ i j x (hi : x ∈ W i) (hj : x ∈ W j),
        (c.value i j ⟨x, ⟨hi,hj⟩⟩ : ZMod 2) = B j ⟨x,hj⟩ - B i ⟨x,hi⟩ := by
  classical
  choose s hs using hV.exists_mem
  let F (i : ι) (x : W i) : ZMod 2 :=
    b (s x.val) ⟨x.val, hs x.val⟩ +
      (c.value (r (s x.val)) i ⟨x.val, ⟨hr _ (hs x.val), x.property⟩⟩ : ZMod 2)
  have hF (i : ι) (x : W i) (a : κ) (ha : x.val ∈ V a) :
      F i x = b a ⟨x.val, ha⟩ +
        (c.value (r a) i ⟨x.val, ⟨hr a ha,x.property⟩⟩ : ZMod 2) := by
    have h := c.cocycle (r (s x.val)) (r a) i x.val (hr _ (hs x.val)) (hr a ha) x.property
    apply_fun (fun z : ℤ => (z : ZMod 2)) at h
    push_cast at h
    have hh := hb (s x.val) a x.val (hs x.val) ha
    dsimp [F]
    linear_combination -h + hh
  have hloc (i : ι) : IsLocallyConstant (F i) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    let a := s x.val
    let W' : Opens M := W i ⊓ V a
    have hx : x.val ∈ W' := ⟨x.property, hs x.val⟩
    let f (y : W') : W i := ⟨y.val, y.property.1⟩
    let g (y : W') : V a := ⟨y.val, y.property.2⟩
    let k (y : W') : ↥(W (r a) ⊓ W i) :=
      ⟨y.val, ⟨hr a y.property.2,y.property.1⟩⟩
    have hf : IsLocallyConstant (F i ∘ f) := by
      have hg : Continuous g := continuous_subtype_val.subtype_mk _
      have hk : Continuous k := continuous_subtype_val.subtype_mk _
      have hh := ((b a).isLocallyConstant.comp_continuous hg).comp₂
        (((c.value (r a) i).isLocallyConstant.comp_continuous hk).comp
          (fun z : ℤ => (z : ZMod 2))) (· + ·)
      convert hh using 1
      funext y
      exact hF i (f y) a y.property.2
    obtain ⟨S,hS,hxs,hEq⟩ := hf.exists_open ⟨x.val,hx⟩
    have ho : IsOpen (Subtype.val '' S : Set M) := W'.isOpen.isOpenMap_subtype_val _ hS
    refine ⟨Subtype.val ⁻¹' (Subtype.val '' S : Set M), ho.preimage continuous_subtype_val,
      ⟨⟨x.val,hx⟩,hxs,rfl⟩, ?_⟩
    rintro y ⟨z,hz,hzy⟩
    have hy : f z = y := Subtype.ext hzy
    simpa [Function.comp_apply, hy, f] using hEq z hz
  refine ⟨fun i => ⟨F i,hloc i⟩, ?_⟩
  intro i j x hi hj
  change _ = F j _ - F i _
  rw [hF j ⟨x,hj⟩ (s x) (hs x), hF i ⟨x,hi⟩ (s x) (hs x)]
  have h := c.cocycle (r (s x)) i j x (hr _ (hs x)) hi hj
  apply_fun (fun z : ℤ => (z : ZMod 2)) at h
  push_cast at h
  linear_combination h

lemma noPrimitive (B : ∀ i, LocallyConstant ↥(U i) (ZMod 2))
    (hB : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      (co.value i j ⟨x, ⟨hi,hj⟩⟩ : ZMod 2) = B j ⟨x,hj⟩ - B i ⟨x,hi⟩) : False := by
  haveI (i : Bool) : PreconnectedSpace (U i) :=
    Subtype.preconnectedSpace (Circle.isPathConnected_compl_singleton _).isConnected.isPreconnected
  let p := Circle.exp (Real.pi / 2)
  let q := Circle.exp (-Real.pi / 2)
  have hp : (p : ℂ) = Complex.I := by simp [p, Complex.exp_pi_div_two_mul_I]
  have hq : (q : ℂ) = -Complex.I := by simp [q, Complex.exp_neg_pi_div_two_mul_I]
  have hp' (i : Bool) : p ∈ U i := by
    cases i <;> intro h <;> have hh := congrArg (fun z : Circle => (z : ℂ).im) h <;> simp [hp, U] at hh
  have hq' (i : Bool) : q ∈ U i := by
    cases i <;> intro h <;> have hh := congrArg (fun z : Circle => (z : ℂ).im) h <;> simp [hq, U] at hh
  have e (i : Bool) := (B i).apply_eq_of_preconnectedSpace ⟨p,hp' i⟩ ⟨q,hq' i⟩
  have h₀ := hB false true p (hp' false) (hp' true)
  have h₁ := hB false true q (hq' false) (hq' true)
  change (val false true p : ZMod 2) = _ at h₀
  change (val false true q : ZMod 2) = _ at h₁
  rw [e true, e false, ← h₁] at h₀
  norm_num [val, hp, hq] at h₀


universe u v

lemma lifted_counter (h : type_of% @OMA.S_mo_386868.main.{u,v}) : False := by
  let M := ULift.{u} Circle
  let e : M ≃ₜ Circle := Homeomorph.ulift
  letI : SecondCountableTopology M := e.secondCountableTopology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M := e.symm.chartedSpace
  let W (i : ULift.{v} Bool) : Opens M := (U i.down).comap ⟨e,e.continuous⟩
  have hW : IsOpenCover W := by
    apply IsOpenCover.mk
    apply top_le_iff.mp
    intro x hx
    obtain ⟨i,hi⟩ := Ucover.exists_mem (e x)
    exact Opens.mem_iSup.mpr ⟨ULift.up i,hi⟩
  let c : CechOneCocycle W ℤ := {
    value := fun i j => (co.value i.down j.down).comap
      ⟨fun x => ⟨e x.val,x.property⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
    cocycle := fun i j k x hi hj hk => co.cocycle i.down j.down k.down (e x) hi hj hk }
  obtain ⟨κ,V,hV,r,hr,b,hb⟩ := h 1 M (ULift.{v} Bool) W hW c
  obtain ⟨B,hB⟩ := glue c hV r hr b hb
  let B' (i : Bool) : LocallyConstant ↥(U i) (ZMod 2) :=
    (B (ULift.up i)).comap
      ⟨fun x => ⟨e.symm x.val, by change e (e.symm x.val) ∈ U i; simpa using x.property⟩,
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  apply noPrimitive B'
  intro i j x hi hj
  have h₀ : e.symm x ∈ W (ULift.up i) := by change e (e.symm x) ∈ U i; simpa using hi
  have h₁ : e.symm x ∈ W (ULift.up j) := by change e (e.symm x) ∈ U j; simpa using hj
  have hh := hB (ULift.up i) (ULift.up j) (e.symm x) h₀ h₁
  simpa [c, B', LocallyConstant.coe_comap_apply] using hh

end OMA.P_mo_386868

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386868.main) := by
  exact OMA.P_mo_386868.lifted_counter
