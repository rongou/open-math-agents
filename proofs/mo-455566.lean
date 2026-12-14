import OMAStatements.S_mo_455566

namespace OMA.S_mo_455566

open unitInterval Set
universe u v

lemma perm_two_cases (g : Equiv.Perm (Fin 2)) : g = 1 ∨ g = Equiv.swap 0 1 := by
  have cases2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have hne : g 0 ≠ g 1 := g.injective.ne (by decide)
  rcases cases2 (g 0) with h0 | h0 <;> rcases cases2 (g 1) with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · right
    ext i
    fin_cases i <;> simp [h0, h1]
  · exact (hne (h0.trans h1.symm)).elim

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : V) 1

noncomputable def coords (a b c : ℝ) : V := WithLp.toLp 2 ![a, b, c]

@[simp] lemma coords_apply_zero (a b c : ℝ) : coords a b c 0 = a := rfl
@[simp] lemma coords_apply_one (a b c : ℝ) : coords a b c 1 = b := rfl
@[simp] lemma coords_apply_two (a b c : ℝ) : coords a b c 2 = c := rfl

lemma continuous_coords {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => coords (a x) (b x) (c x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  exact continuous_pi fun i => by fin_cases i <;> first | exact ha | exact hb | exact hc

noncomputable def flipV (v : V) : V := coords (-v 0) (-v 1) (v 2)

lemma continuous_flipV : Continuous flipV := by
  apply continuous_coords <;> fun_prop

@[simp] lemma flipV_flipV (v : V) : flipV (flipV v) = v := by
  ext i
  fin_cases i <;> simp [flipV]

lemma norm_flipV (v : V) : ‖flipV v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, flipV]

noncomputable def flipS (s : S) : S := ⟨flipV s.1, by
  have hs := s.2
  rw [Metric.mem_sphere, dist_zero_right] at hs
  rw [Metric.mem_sphere, dist_zero_right, norm_flipV]
  exact hs⟩

@[simp] lemma flipS_flipS (s : S) : flipS (flipS s) = s := Subtype.ext (flipV_flipV s.1)

lemma continuous_flipS : Continuous flipS :=
  (continuous_flipV.comp continuous_subtype_val).subtype_mk _

lemma coords_nonzero (a b : ℝ) : coords a b 1 ≠ 0 := by
  intro h
  have h' := congrArg (fun v : V => v 2) h
  change (1 : ℝ) = 0 at h'
  exact one_ne_zero h'

noncomputable def embedPlane (a b : ℝ) : S :=
  ⟨‖coords a b 1‖⁻¹ • coords a b 1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (coords_nonzero a b))]⟩

lemma continuous_embedPlane {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => embedPlane (a x) (b x)) := by
  have hc := continuous_coords ha hb (continuous_const (y := (1 : ℝ)))
  exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (coords_nonzero (a x) (b x))).smul hc).subtype_mk _

lemma flip_embedPlane (a b : ℝ) : flipS (embedPlane a b) = embedPlane (-a) (-b) := by
  have hn : ‖coords (-a) (-b) 1‖ = ‖coords a b 1‖ := norm_flipV (coords a b 1)
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [embedPlane, flipS, flipV, hn]

lemma embedPlane_not_fixed (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    embedPlane a b ≠ flipS (embedPlane a b) := by
  intro he
  have hn := inv_ne_zero (norm_ne_zero_iff.mpr (coords_nonzero a b))
  rcases h with h | h
  · have h0 := congrArg (fun s : S => s.1 0) he
    change ‖coords a b 1‖⁻¹ * a = -(‖coords a b 1‖⁻¹ * a) at h0
    exact (mul_ne_zero hn h) (by linarith)
  · have h1 := congrArg (fun s : S => s.1 1) he
    change ‖coords a b 1‖⁻¹ * b = -(‖coords a b 1‖⁻¹ * b) at h1
    exact (mul_ne_zero hn h) (by linarith)

lemma spherePath : PathConnectedSpace S := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank]
  norm_cast
  simp

abbrev V2 := EuclideanSpace ℝ (Fin 2)

noncomputable def productModel : ModelProd V2 V2 ≃ₜ EuclideanSpace ℝ (Fin 4) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  exact (e.prodCongr e).trans ((Homeomorph.sumArrowHomeomorphProdArrow (X := ℝ)).symm.trans
    ((Homeomorph.piCongrLeft (Y := fun _ : Fin 4 => ℝ) finSumFinEquiv).trans
      (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm))

noncomputable abbrev prodSphereCharts : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (S × S) := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (ModelProd V2 V2) := productModel.symm.chartedSpace
  exact ChartedSpace.comp _ (ModelProd V2 V2) _

abbrev Tot := ULift.{u} (S × S)
abbrev Base := ULift.{v} S
abbrev G := Equiv.Perm (Fin 2)

lemma swap_two_ne_one : (Equiv.swap (0 : Fin 2) 1 : G) ≠ 1 := by
  intro h
  have hh := congrArg (fun g : G => g 0) h
  have he : (1 : Fin 2) = 0 := by simpa using hh
  exact (by decide : (1 : Fin 2) ≠ 0) he

noncomputable def flipT (x : Tot.{u}) : Tot.{u} := ⟨(flipS x.down.1, x.down.2)⟩

@[simp] lemma flipT_flipT (x : Tot.{u}) : flipT (flipT x) = x := by
  cases x
  simp [flipT]

lemma continuous_flipT : Continuous (flipT : Tot.{u} → Tot.{u}) :=
  continuous_uliftUp.comp ((continuous_flipS.comp continuous_uliftDown.fst).prodMk continuous_uliftDown.snd)

noncomputable instance : MulAction G Tot.{u} where
  smul g x := if g = 1 then x else flipT x
  one_smul x := if_pos rfl
  mul_smul g h x := by
    change (if g * h = 1 then x else flipT x) =
      (if g = 1 then (if h = 1 then x else flipT x) else flipT (if h = 1 then x else flipT x))
    rcases perm_two_cases g with rfl | rfl <;> rcases perm_two_cases h with rfl | rfl <;>
      simp [Equiv.swap_mul_self]

@[simp] lemma swap_smul_T (x : Tot.{u}) : (Equiv.swap (0 : Fin 2) 1) • x = flipT x := by
  change (if Equiv.swap (0 : Fin 2) 1 = 1 then x else flipT x) = flipT x
  rw [if_neg swap_two_ne_one]

instance : ContinuousConstSMul G Tot.{u} where
  continuous_const_smul g := by
    rcases perm_two_cases g with rfl | rfl
    · simp only [one_smul]
      exact continuous_id
    · simpa only [swap_smul_T] using (continuous_flipT : Continuous (flipT : Tot.{u} → Tot.{u}))

abbrev Orb := Quotient (MulAction.orbitRel G Tot.{u})
noncomputable abbrev orbitProj : Tot.{u} → Orb.{u} := Quotient.mk _

lemma orbit_flip (x : Tot.{u}) : orbitProj (flipT x) = orbitProj x := by
  apply Quotient.sound
  exact ⟨Equiv.swap 0 1, swap_smul_T x⟩

lemma orbit_cases {x y : Tot.{u}} (h : orbitProj x = orbitProj y) : x = y ∨ x = flipT y := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  rcases perm_two_cases g with rfl | rfl
  · exact Or.inl (by simpa using hg.symm)
  · exact Or.inr (by simpa using hg.symm)

noncomputable def φ (a b : ℝ) : Tot.{u} := ⟨(embedPlane a b, embedPlane 0 0)⟩

lemma continuous_φ {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => (φ (a x) (b x) : Tot.{u})) :=
  continuous_uliftUp.comp ((continuous_embedPlane ha hb).prodMk continuous_const)

lemma flip_φ (a b : ℝ) : flipT (φ a b : Tot.{u}) = φ (-a) (-b) := by
  simp [φ, flipT, flip_embedPlane]

lemma φ_not_fixed (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : (φ a b : Tot.{u}) ≠ flipT (φ a b) :=
  fun he => embedPlane_not_fixed a b h (congrArg (fun x : Tot.{u} => x.down.1) he)

lemma continuous_two_choice {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {f g h : X → Y} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hne : ∀ x, g x ≠ h x) (hc : ∀ x, f x = g x ∨ f x = h x) :
    (∀ x, f x = g x) ∨ (∀ x, f x = h x) := by
  have H := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    (isPreconnected_univ (α := X)) {x | f x = g x} {x | f x = h x}
      (isClosed_eq hf hg) (isClosed_eq hf hh) (fun x _ => hc x)
      (Set.disjoint_left.mpr fun x hx hy => hne x (hx.symm.trans hy))
  exact H.imp (fun H x => H (mem_univ x)) (fun H x => H (mem_univ x))

noncomputable def δ (t : I) : ℝ := (t : ℝ) * (1 - (t : ℝ))

lemma δ_nonneg (t : I) : 0 ≤ δ t := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)

lemma δ_le (t : I) : δ t ≤ 1/2 := by
  unfold δ
  nlinarith [sq_nonneg ((t : ℝ) - 1/2)]

lemma δ_mid (t : I) (h : (t : ℝ) = 1/2) : δ t ≠ 0 := by
  norm_num [δ, h]

noncomputable def edge (s : ℝ) (hs : s = 1 ∨ s = -1) (t : I) : I × I :=
  (⟨1/2 + s * δ t, by
    have h₀ := δ_nonneg t
    have h₁ := δ_le t
    rcases hs with rfl | rfl <;> constructor <;> linarith⟩, t)

lemma continuous_edge (s : ℝ) (hs : s = 1 ∨ s = -1) : Continuous (edge s hs) := by
  have hδ : Continuous δ := by unfold δ; fun_prop
  exact ((continuous_const.add (continuous_const.mul hδ)).subtype_mk _).prodMk continuous_id

noncomputable def halfI : I := ⟨1/2, by constructor <;> norm_num⟩

lemma edge_ends (s : ℝ) (hs : s = 1 ∨ s = -1) (t : I) (ht : δ t = 0) :
    edge s hs t = (halfI, t) := by
  apply Prod.ext
  · apply Subtype.ext
    change 1/2 + s * δ t = 1/2
    simp [ht]
  · rfl

set_option maxHeartbeats 2000000 in
lemma square_obstruction {Y Q : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Q]
    (τ : Y → Y) (ψ : ℝ → ℝ → Y) (q : Y → Q) (hτ : Continuous τ)
    (hψ : ∀ {a b : I × I → ℝ}, Continuous a → Continuous b → Continuous (fun x => ψ (a x) (b x)))
    (hq : Continuous q) (hττ : ∀ x, τ (τ x) = x) (flip_ψ : ∀ a b, τ (ψ a b) = ψ (-a) (-b))
    (ψ_not_fixed : ∀ a b, a ≠ 0 ∨ b ≠ 0 → ψ a b ≠ τ (ψ a b))
    (q_flip : ∀ x, q (τ x) = q x) (q_cases : ∀ {x y}, q x = q y → x = y ∨ x = τ y) :
    ∃ c : C(I × I, Q), ¬ ∃ l : C(I × I, Y), ∀ x, q (l x) = c x := by
  let A (x : I × I) : ℝ := (x.1 : ℝ) - 1/2
  let D (x : I × I) : ℝ := (x.2 : ℝ) - 1/2
  let L (x : I × I) : Y := ψ (A x) (D x)
  let R (x : I × I) : Y := ψ (A x) (-|D x|)
  have hA : Continuous A := by unfold A; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hL : Continuous L := hψ hA hD
  have hR : Continuous R := hψ hA hD.abs.neg
  have seam (x : I × I) (hx : A x = 0) : q (L x) = q (R x) := by
    by_cases hd : D x ≤ 0
    · simp [L, R, abs_of_nonpos hd]
    · have hr : R x = τ (L x) := by simp [R, L, flip_ψ, hx, abs_of_nonneg (le_of_not_ge hd)]
      rw [hr, q_flip]
  let c : C(I × I, Q) := ⟨fun x => if A x ≤ 0 then q (L x) else q (R x),
    (hq.comp hL).if (fun x hx => seam x (frontier_le_subset_eq hA continuous_const hx)) (hq.comp hR)⟩
  have cle (x : I × I) (hx : A x ≤ 0) : c x = q (L x) := if_pos hx
  have cge (x : I × I) (hx : 0 ≤ A x) : c x = q (R x) := by
    rcases hx.eq_or_lt with he | ht
    · exact (cle x he.ge).trans (seam x he.symm)
    · exact if_neg (not_le_of_gt ht)
  refine ⟨c, ?_⟩
  rintro ⟨l, hl⟩
  let e := edge (-1) (Or.inr rfl)
  let f := edge 1 (Or.inl rfl)
  have ee : Continuous e := continuous_edge _ _
  have ef : Continuous f := continuous_edge _ _
  have el (t : I) : A (e t) = -δ t := by change 1/2 + -1 * δ t - 1/2 = _; ring
  have fr (t : I) : A (f t) = δ t := by change 1/2 + 1 * δ t - 1/2 = _; ring
  have hnL (t : I) : L (e t) ≠ τ (L (e t)) := by
    apply ψ_not_fixed
    by_cases ht : (t : ℝ) = 1/2
    · exact Or.inl (by rw [el]; exact neg_ne_zero.mpr (δ_mid t ht))
    · exact Or.inr (sub_ne_zero.mpr ht)
  have hnR (t : I) : R (f t) ≠ τ (R (f t)) := by
    apply ψ_not_fixed
    by_cases ht : (t : ℝ) = 1/2
    · exact Or.inl (by rw [fr]; exact δ_mid t ht)
    · exact Or.inr (neg_ne_zero.mpr (abs_ne_zero.mpr (sub_ne_zero.mpr ht)))
  have hle := continuous_two_choice (l.continuous.comp ee) (hL.comp ee)
    (hτ.comp (hL.comp ee)) hnL (fun t => q_cases ((hl (e t)).trans (cle (e t) (by rw [el]; exact neg_nonpos.mpr (δ_nonneg t)))))
  have hrf := continuous_two_choice (l.continuous.comp ef) (hR.comp ef)
    (hτ.comp (hR.comp ef)) hnR (fun t => q_cases ((hl (f t)).trans (cge (f t) (by rw [fr]; exact δ_nonneg t))))
  have e0 : e 0 = (halfI, 0) := edge_ends _ _ _ (by norm_num [δ])
  have f0 : f 0 = (halfI, 0) := edge_ends _ _ _ (by norm_num [δ])
  have e1 : e 1 = (halfI, 1) := edge_ends _ _ _ (by norm_num [δ])
  have f1 : f 1 = (halfI, 1) := edge_ends _ _ _ (by norm_num [δ])
  have d0 : L (halfI, 0) = R (halfI, 0) := by
    have hd : D (halfI, 0) ≤ 0 := by change (0 : ℝ) - 1/2 ≤ 0; norm_num
    simp [L, R, abs_of_nonpos hd]
  have d1 : R (halfI, 1) = τ (L (halfI, 1)) := by
    have hd : 0 ≤ D (halfI, 1) := by change 0 ≤ (1 : ℝ) - 1/2; norm_num
    have ha : A (halfI, 1) = 0 := sub_self _
    simp [L, R, flip_ψ, ha, abs_of_nonneg hd]
  have n0 := hnL 0
  have n1 := hnL 1
  rw [e0] at n0
  rw [e1] at n1
  rcases hle with he | he <;> rcases hrf with hf | hf
  · have h1 : L (e 1) = R (f 1) :=
      (he 1).symm.trans ((congrArg l (e1.trans f1.symm)).trans (hf 1))
    rw [e1, f1, d1] at h1
    exact n1 h1
  · have h0 : L (e 0) = τ (R (f 0)) :=
      (he 0).symm.trans ((congrArg l (e0.trans f0.symm)).trans (hf 0))
    rw [e0, f0, ← d0] at h0
    exact n0 h0
  · have h0 : τ (L (e 0)) = R (f 0) :=
      (he 0).symm.trans ((congrArg l (e0.trans f0.symm)).trans (hf 0))
    rw [e0, f0, ← d0] at h0
    exact n0 h0.symm
  · have h1 : τ (L (e 1)) = τ (R (f 1)) :=
      (he 1).symm.trans ((congrArg l (e1.trans f1.symm)).trans (hf 1))
    rw [e1, f1, d1, hττ] at h1
    exact n1 h1.symm

lemma square_no_lift : ∃ c : C(I × I, Orb.{u}),
    ¬ ∃ l : C(I × I, Tot.{u}), ∀ x, orbitProj (l x) = c x :=
  square_obstruction flipT φ orbitProj continuous_flipT (fun ha hb => continuous_φ ha hb)
    continuous_quotient_mk' flipT_flipT flip_φ φ_not_fixed orbit_flip (fun h => orbit_cases h)

end OMA.S_mo_455566

open OMA.S_mo_455566 unitInterval

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455566.main) := by
  intro h
  let E := Tot
  let B := Base
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (S × S) := prodSphereCharts
  let : PathConnectedSpace S := spherePath
  let e := (Homeomorph.ulift : E ≃ₜ S × S)
  let b := (Homeomorph.ulift : B ≃ₜ S)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 4)) E := e.symm.chartedSpace
  letI : ChartedSpace V2 B := b.symm.chartedSpace
  let : SecondCountableTopology E := e.secondCountableTopology
  let : SecondCountableTopology B := b.secondCountableTopology
  let : PathConnectedSpace E := e.symm.surjective.pathConnectedSpace e.symm.continuous
  let : PathConnectedSpace B := b.symm.surjective.pathConnectedSpace b.symm.continuous
  let : LocallyPathConnectedSpace E := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) E
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace V2 B
  have hn : ∃ (g : G) (x : E), g ≠ 1 ∧ g • x = x := by
    refine ⟨Equiv.swap 0 1, φ 0 0, swap_two_ne_one, ?_⟩
    rw [swap_smul_T, flip_φ, neg_zero]
  let p : C(E, B) := ⟨fun x => ULift.up x.down.2, continuous_uliftUp.comp continuous_uliftDown.snd⟩
  have hp : IsHurewiczFibration p := by
    intro X _ H g hg
    let L : C(I × X, E) := ⟨fun z => ULift.up ((g z.2).down.1, (H z).down),
      continuous_uliftUp.comp ((continuous_uliftDown.comp (g.continuous.comp continuous_snd)).fst.prodMk
        (continuous_uliftDown.comp H.continuous))⟩
    refine ⟨L, fun _ => rfl, fun x => ?_⟩
    change ULift.up ((g x).down.1, (H (0, x)).down) = g x
    rw [← hg x]
    rfl
  have hs (a b : E) (hab : (MulAction.orbitRel G E).r a b) : p a = p b := by
    rcases hab with ⟨g, hg⟩
    change g • b = a at hg
    rw [← hg]
    rcases perm_two_cases g with rfl | rfl
    · rw [one_smul]
    · rw [swap_smul_T]; rfl
  let f : C(Orb, B) := ⟨Quotient.lift p hs, p.continuous.quotient_lift hs⟩
  have hh := h 2 4 2 E B hn p hp f (fun _ => rfl)
  let F : C((Fin 2 → I), I × I) := ⟨fun x => (x 0, x 1), (continuous_apply 0).prodMk (continuous_apply 1)⟩
  let J : C(I × I, (Fin 2 → I)) := ⟨fun x => ![x.1, x.2], continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩
  have hF (x : I × I) : F (J x) = x := rfl
  obtain ⟨c, hc⟩ := (square_no_lift : ∃ c : C(I × I, Orb),
    ¬ ∃ l : C(I × I, E), ∀ x, orbitProj (l x) = c x)
  obtain ⟨m, hm, r, l, hl⟩ := hh.2 2 (c.comp F)
  exact hc ⟨l.comp (r.comp J), fun x => by simpa only [ContinuousMap.comp_apply, hF] using hl (J x)⟩
