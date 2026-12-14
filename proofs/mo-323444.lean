import OMAStatements.S_mo_323444

open OMA.S_mo_323444 Function Set Filter Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal
namespace OMA.Reco
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
lemma regular [IsManifold 𝓘(ℝ,V) 1 N] [CompactSpace N] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (a : W ≃L[ℝ] V) (G : N → W) (S : Set N) (d : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) G x) (μ : Measure W) [μ.IsAddHaarMeasure] :
    ∀ᵐ t ∂μ, ∀ x ∈ S, G x = t → Surjective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) G x) := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun q : N => (chartAt V q).source) (fun q => (chartAt V q).open_source) (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source V x⟩)
  let T := fun q => G '' {x | x ∈ S ∧ x ∈ (chartAt V q).source ∧ ¬Surjective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) G x)}
  have hz (q : s) : ∀ᵐ t ∂μ, t ∉ T q := by
    apply compl_mem_ae_iff.mpr
    let e := chartAt V (q : N)
    let P := fun z : W => e.symm (a z)
    let U := {z : W | a z ∈ e.target ∧ P z ∈ S ∧ ¬ Surjective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) G (P z))}
    have difP {z : W} (hz : z ∈ U) : MDifferentiableAt 𝓘(ℝ,W) 𝓘(ℝ,V) P z :=
      ((mdifferentiable_chart (I := 𝓘(ℝ,V)) (q : N)).mdifferentiableAt_symm hz.1).comp z a.differentiableAt.mdifferentiableAt
    let A := fun z : W => fderiv ℝ (G ∘ P) z
    have hd {z : W} (hz : z ∈ U) : HasFDerivAt (G ∘ P) (A z) z :=
      (mdifferentiableAt_iff_differentiableAt.mp ((d _ hz.2.1).comp z (difP hz))).hasFDerivAt
    have hr {z : W} (hz : z ∈ U) : ¬Surjective (A z) := by
      have hcomp := mfderiv_comp z (d _ hz.2.1) (difP hz)
      rw [mfderiv_eq_fderiv] at hcomp
      intro h; apply hz.2.2; intro v
      obtain ⟨u, hu⟩ := h v
      exact ⟨_, (DFunLike.congr_fun hcomp u).symm.trans hu⟩
    have hm : μ ((G ∘ P) '' U) = 0 := by
      apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (fun z hz => (hd hz).hasFDerivWithinAt)
      intro z hz; by_contra hc
      exact hr hz ((A z).toLinearMap.equivOfDetNeZero hc).surjective
    apply measure_mono_null _ hm
    rintro _ ⟨x, ⟨hx, he, hc⟩, rfl⟩
    have eq : P (a.symm (e x)) = x := by simp [P,e.left_inv he]
    refine ⟨a.symm (e x), ⟨by simp [e.map_source he], eq.symm ▸ hx, ?_⟩, congrArg G eq⟩
    rw [eq]; exact hc
  filter_upwards [ae_all_iff.mpr hz] with t ht x hx hxt
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨his,hi⟩ := mem_iUnion.mp hi
  by_contra hh
  exact ht ⟨i,his⟩ ⟨x,⟨hx,hi,hh⟩,hxt⟩

lemma regularProd (n : ℕ) {K : Type*} [TopologicalSpace K] [ChartedSpace (E n) K] [IsManifold (model n) ∞ K] [CompactSpace K]
    (S : Set (K × K)) (F : K × K → E (2*n))
    (d : ∀ z ∈ S, MDifferentiableAt ((model n).prod (model n)) (model (2*n)) F z) :
    ∀ᵐ t ∂volume, ∀ z ∈ S, F z = t → Surjective (mfderiv ((model n).prod (model n)) (model (2*n)) F z) := by
  haveI : IsManifold (model n) 1 K := IsManifold.of_le (n := ∞) (by simp)
  have hm : IsManifold ((model n).prod (model n)) 1 (K × K) := inferInstance
  let c : ChartedSpace (E n × E n) (K × K) := inferInstanceAs (ChartedSpace (ModelProd (E n) (E n)) (K × K))
  have eq : 𝓘(ℝ,E n × E n) = (model n).prod (model n) := modelWithCornersSelf_prod
  have h : IsManifold 𝓘(ℝ,E n × E n) 1 (K × K) := by rw [eq]; exact hm
  have hdim : Module.finrank ℝ (E (2*n)) = Module.finrank ℝ (E n × E n) := by simp [E,Module.finrank_prod,two_mul]
  let a : E (2*n) ≃L[ℝ] E n × E n := (LinearEquiv.ofFinrankEq _ _ hdim).toContinuousLinearEquiv
  rw [← eq] at d ⊢
  exact regular a F S d volume

def spanAt (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N M : Type*} [TopologicalSpace N] [ChartedSpace V N] [TopologicalSpace M] [ChartedSpace W M]
    (A B : N → M) (x y : N) :=
  let a : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) A x
  let b : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) B y
  a.toLinearMap.range ⊔ b.toLinearMap.range = ⊤

lemma times_zero {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ V H} {D : N → W} {c : N → ℝ} {p : N}
    (dc : MDifferentiableAt I 𝓘(ℝ,ℝ) c p) (dD : MDifferentiableAt I 𝓘(ℝ,W) D p) (dz : D p = 0) :
    HasMFDerivAt I 𝓘(ℝ,W) (fun z => c z • D z) p (c p • (mfderiv I 𝓘(ℝ,W) D p : V →L[ℝ] W)) := by
  refine ⟨dc.continuousAt.smul dD.continuousAt, ?_⟩
  let e := extChartAt I p
  let v := e p
  have he : e.symm v = p := e.left_inv (mem_extChartAt_source p)
  let C : V →L[ℝ] ℝ := mfderiv I 𝓘(ℝ,ℝ) c p
  let B : V →L[ℝ] W := mfderiv I 𝓘(ℝ,W) D p
  have hc : HasFDerivWithinAt (c ∘ e.symm) C (range I) v := dc.hasMFDerivAt.2
  have hd : HasFDerivWithinAt (D ∘ e.symm) B (range I) v := dD.hasMFDerivAt.2
  have h1 := hc.smul hd
  have hz : (D ∘ e.symm) v = 0 := by simp [he,dz]
  have hzero : C.smulRight (0 : W) = 0 := by ext; simp
  rw [hz, show (c ∘ e.symm) v = c p by simp [he], hzero,add_zero] at h1
  exact h1

lemma regular_diff (A B : N → W) (w : N → ℝ) (p : N × N) (t : W)
    (da : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) A p.1) (db : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) B p.2)
    (dw : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) w p.2) (hw : w p.2 ≠ 0) (ht : A p.1 = B p.2 + w p.2 • t)
    (sur : Surjective (mfderiv (𝓘(ℝ,V).prod 𝓘(ℝ,V)) 𝓘(ℝ,W) (fun z : N × N => (w z.2)⁻¹ • (A z.1 - B z.2)) p)) : spanAt V W A (fun y => B y + w y • t) p.1 p.2 := by
  let I := 𝓘(ℝ,V).prod 𝓘(ℝ,V)
  let D := fun z : N × N => A z.1 - (B z.2 + w z.2 • t)
  let c := fun z : N × N => (w z.2)⁻¹
  have dc : MDifferentiableAt I 𝓘(ℝ,ℝ) c p := (dw.comp p mdifferentiableAt_snd).inv hw
  let B' := fun y => B y + w y • t
  have db' : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) B' p.2 := db.add (dw.smul mdifferentiableAt_const)
  have d1 : MDifferentiableAt I 𝓘(ℝ,W) (A ∘ Prod.fst) p := da.comp _ mdifferentiableAt_fst
  have d2 : MDifferentiableAt I 𝓘(ℝ,W) (B' ∘ Prod.snd) p := db'.comp _ mdifferentiableAt_snd
  have dD : MDifferentiableAt I 𝓘(ℝ,W) D p := d1.sub d2
  have eq : (fun z : N × N => (w z.2)⁻¹ • (A z.1 - B z.2)) =ᶠ[𝓝 p] (fun z => c z • D z + t) := by
    filter_upwards [(dw.comp p (mdifferentiableAt_snd (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,V)))).continuousAt.eventually_ne hw] with z hz
    change w z.2 ≠ 0 at hz
    simp [c,D,sub_add_eq_sub_sub,smul_sub,smul_smul,hz]
  let DD : V × V →L[ℝ] W := mfderiv I 𝓘(ℝ,W) D p
  let A1 : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) A p.1
  let B1 : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) B' p.2
  change A1.toLinearMap.range ⊔ B1.toLinearMap.range = ⊤
  have der := times_zero dc dD (sub_eq_zero.mpr ht : D p = 0)
  have hmf := der.add (hasMFDerivAt_const (c := t) (x := p) (I := I) (I' := 𝓘(ℝ,W)))
  have hg := eq.mfderiv_eq (I := I) (I' := 𝓘(ℝ,W))
  have hg' : mfderiv I 𝓘(ℝ,W) (fun z : N × N => (w z.2)⁻¹ • (A z.1 - B z.2)) p = c p • DD := hg.trans (hmf.mfderiv.trans (add_zero (c p • DD)))
  rw [hg'] at sur
  apply top_unique
  intro v _
  obtain ⟨u,hu⟩ := sur v
  have hsub := (d1.hasMFDerivAt.sub d2.hasMFDerivAt).mfderiv
  change DD = _ at hsub
  rw [mfderiv_comp _ da mdifferentiableAt_fst,mfderiv_comp _ db' mdifferentiableAt_snd] at hsub
  rw [hsub] at hu
  change c p • (A1 _ - B1 _) = v at hu
  rw [← hu,smul_sub]
  apply Submodule.sub_mem
  · apply Submodule.smul_mem; apply Submodule.mem_sup_left; exact ⟨_,rfl⟩
  · apply Submodule.smul_mem; apply Submodule.mem_sup_right; exact ⟨_,rfl⟩

lemma mergeReg (n : ℕ) {K : Type*} [TopologicalSpace K] [ChartedSpace (E n) K] [IsManifold (model n) ∞ K] [CompactSpace K]
    (A B : K → E (2*n)) (b : E (2*n) → ℝ) (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ t ∂volume, ∀ x y, MDifferentiableAt (model n) (model (2*n)) A x → MDifferentiableAt (model n) (model (2*n)) B y → b (B y) ≠ 0 → A x = B y + b (B y) • t → spanAt (E n) (E (2*n)) A (fun y => B y + b (B y) • t) x y := by
  let S := {z : K × K | MDifferentiableAt (model n) (model (2*n)) A z.1 ∧ MDifferentiableAt (model n) (model (2*n)) B z.2 ∧ b (B z.2) ≠ 0}
  let F := fun z : K × K => (b (B z.2))⁻¹ • (A z.1 - B z.2)
  have df (z : K × K) (hz : z ∈ S) : MDifferentiableAt ((model n).prod (model n)) (model (2*n)) F z := by
    have da := hz.1.comp z (mdifferentiableAt_fst (I := model n) (I' := model n))
    have db := hz.2.1.comp z (mdifferentiableAt_snd (I := model n) (I' := model n))
    exact (((hb.differentiable (by simp) _).mdifferentiableAt.comp z db).inv hz.2.2).smul (da.sub db)
  filter_upwards [regularProd n S F df] with t ht x y da db hn eq
  apply regular_diff A B (b ∘ B) (x,y) t da db ((hb.differentiable (by simp) _).mdifferentiableAt.comp y db) hn eq
  apply ht (x,y) ⟨da,db,hn⟩
  simp [F,eq,smul_smul,hn]

lemma smallMove [CompleteSpace V] (u : V → V) (hsm : ContDiff ℝ ∞ u) {k : ℝ≥0} (hl : LipschitzWith k u) (hk : k < 1) :
    ∃ g : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) V V ∞, ∀ z, g z = z + u z := by
  let e := ContinuousLinearEquiv.refl ℝ V
  let F := fun z => z + u z
  have ap : ApproximatesLinearOn F (e : V →L[ℝ] V) univ k := by
    apply LipschitzOnWith.approximatesLinearOn
    simpa [F, e, Pi.sub_def] using hl.lipschitzOnWith (s := univ)
  have hbound : Subsingleton V ∨ k < ‖(e.symm : V →L[ℝ] V)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial V with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (by simpa [e] using hk)
  let H := ap.toHomeomorph F hbound
  have hs : ContDiff ℝ ∞ H := contDiff_id.add hsm
  have hu (x : V) := (hsm.differentiable (by simp) x).hasFDerivAt
  have hunit (x : V) : IsUnit ((1 : V →L[ℝ] V) + fderiv ℝ u x) := by
    have bound : ‖fderiv ℝ u x‖ < 1 := lt_of_le_of_lt ((hu x).le_of_lipschitz hl) (by exact_mod_cast hk)
    exact ⟨Units.oneSub (-fderiv ℝ u x) (by simpa using bound),sub_neg_eq_add _ _⟩
  let B := fun x => ContinuousLinearEquiv.ofUnit (hunit x).unit
  have dH (x : V) : HasFDerivAt H ((B x : V ≃L[ℝ] V) : V →L[ℝ] V) x := by
    have heq : ((B x : V ≃L[ℝ] V) : V →L[ℝ] V) = 1 + fderiv ℝ u x := (hunit x).unit_spec
    rw [heq]; exact (hasFDerivAt_id x).add (hu x)
  exact ⟨⟨H.toEquiv,hs.contMDiff,(H.contDiff_symm dH hs).contMDiff⟩,fun _ => rfl⟩

lemma bumpMove [CompleteSpace V] (b : V → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ∀ᶠ t : V in 𝓝 0, ∃ g : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) V V ∞, ∀ z, g z = z + b z • t := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hb (by simp)
  have ht : ∀ᶠ t : V in 𝓝 0, ‖t‖₊ * C < 1 := by
    apply (continuous_nnnorm.mul continuous_const).continuousAt.eventually_lt continuousAt_const
    simp
  filter_upwards [ht] with t ht
  apply smallMove (fun z => b z • t) (hb.smul contDiff_const) _ ht
  exact ((ContinuousLinearMap.toSpanSingleton ℝ t).lipschitz.comp hC).weaken (by simp)

lemma extendMove {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M] [T2Space M] (q : M) (g : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) V V ∞) {C : Set V} (hC : IsCompact C)
    (hsub : C ⊆ (chartAt V q).target) (hide : ∀ z ∉ C, g z = z) :
    ∃ G : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) M M ∞,
      (∀ x ∈ (chartAt V q).source, G x ∈ (chartAt V q).source ∧ chartAt V q (G x) = g (chartAt V q x)) ∧
      ∀ x ∉ (chartAt V q).symm '' C, (G : M → M) =ᶠ[𝓝 x] id := by
  classical
  let e := chartAt V q
  let I := 𝓘(ℝ,V)
  let F := fun (u : V → V) x => if x ∈ e.source then e.symm (u (e x)) else x
  have hs : ∀ z ∉ C, g.symm z = z := by intro z hz; apply g.injective; simp [hide z hz]
  have maps (u : V ≃ V) (fix : ∀ z ∉ C, u z = z) : MapsTo u e.target e.target := by
    intro z hz; by_contra hn
    have h := fix (u z) (fun hh => hn (hsub hh))
    exact hn ((u.injective h).symm ▸ hz)
  have hclosed : IsClosed (e.symm '' C) := (hC.image_of_continuousOn (e.continuousOn_symm.mono hsub)).isClosed
  have loc (u : V → V) (fix : ∀ z ∉ C, u z = z) (x : M) (hx : x ∉ e.symm '' C) : F u =ᶠ[𝓝 x] id := by
    filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
    dsimp [F]; split_ifs with h
    · rw [fix, e.left_inv h]; intro hc; exact hy ⟨_,hc,e.left_inv h⟩
    · rfl
  have pair (u v : V ≃ V) (hu : ∀ z ∉ C, u z = z) (h : LeftInverse v u) : LeftInverse (F v) (F u) := by
    intro x; by_cases hx : x ∈ e.source
    · have hm := maps u hu (e.map_source hx)
      simp only [F,if_pos hx,if_pos (e.map_target hm),e.right_inv hm,h _,e.left_inv hx]
    · simp [F,hx]
  have smooth (u : Diffeomorph I I V V ∞) (fix : ∀ z ∉ C, u z = z) : ContMDiff I I ∞ (F u) := by
    intro x; by_cases hx : x ∈ e.source
    · have hm := maps u.toEquiv fix (e.map_source hx)
      have d : ContMDiffAt I I ∞ (e.symm ∘ u ∘ e) x :=
        (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hm).comp x (u.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hx))
      apply d.congr_of_eventuallyEq
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp [F,hy]
    · apply contMDiffAt_id.congr_of_eventuallyEq
      apply loc _ fix
      rintro ⟨v,hv,rfl⟩; exact hx (e.map_target (hsub hv))
  let E : M ≃ M := ⟨F g,F g.symm,pair _ _ hide g.left_inv,pair _ _ hs g.right_inv⟩
  refine ⟨⟨E,smooth g hide,smooth g.symm hs⟩,?_,loc g hide⟩
  intro x hx; change x ∈ e.source at hx
  change F g x ∈ e.source ∧ e (F g x) = g (e x)
  have hm := maps g.toEquiv hide (e.map_source hx)
  rw [show F g x = e.symm (g (e x)) from if_pos hx]; exact ⟨e.map_target hm,e.right_inv hm⟩

lemma chartSpan {M : Type*} [TopologicalSpace M] [ChartedSpace W M] [IsManifold 𝓘(ℝ,W) 1 M] (q : M) (A B : N → M) {x y : N} (eq : A x = B y) (hs : A x ∈ (chartAt W q).source)
    (da : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) A x) (db : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) B y) :
    spanAt V W ((chartAt W q) ∘ A) ((chartAt W q) ∘ B) x y ↔ spanAt V W A B x y := by
  let e := chartAt W q
  have de := mdifferentiable_chart (I := 𝓘(ℝ,W)) q
  let a : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) A x
  let b : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) B y
  let C (z : M) : W →L[ℝ] W := mfderiv 𝓘(ℝ,W) 𝓘(ℝ,W) e z
  let T : W ≃L[ℝ] W := de.mfderiv hs
  have h1 : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (e ∘ A) x : V →L[ℝ] W) = T.toContinuousLinearMap.comp a := mfderiv_comp x (de.mdifferentiableAt hs) da
  have h2 : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (e ∘ B) y : V →L[ℝ] W) = T.toContinuousLinearMap.comp b := by
    calc _ = (C (B y)).comp b := mfderiv_comp y (de.mdifferentiableAt (eq ▸ hs)) db
         _ = (C (A x)).comp b := by rw [eq]
  let a' : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (e ∘ A) x
  let b' : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (e ∘ B) y
  change a'.toLinearMap.range ⊔ b'.toLinearMap.range = ⊤ ↔ a.toLinearMap.range ⊔ b.toLinearMap.range = ⊤
  rw [show a' = _ from h1, show b' = _ from h2]
  change (T.toLinearEquiv.toLinearMap.comp a.toLinearMap).range ⊔ (T.toLinearEquiv.toLinearMap.comp b.toLinearMap).range = ⊤ ↔ _
  rw [LinearMap.range_comp,LinearMap.range_comp, ← Submodule.map_sup]
  constructor
  · intro h; apply top_unique; intro v hv
    have ht : T v ∈ (a.toLinearMap.range ⊔ b.toLinearMap.range).map T.toLinearEquiv.toLinearMap := h ▸ Submodule.mem_top
    obtain ⟨v',hv',heq⟩ := ht; exact T.injective heq ▸ hv'
  · intro h; rw [h,Submodule.map_top]; exact LinearMap.range_eq_top.mpr T.surjective

lemma dormant (b : W → ℝ) (db : ContDiff ℝ ∞ b) (hb : ∀ z, 0 ≤ b z) (B : N → W) (y : N)
    (hy : b (B y) = 0) (dB : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) B y) (t : W) :
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (fun z => B z + b (B z) • t) y : V →L[ℝ] W) = mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) B y := by
  have hm : IsLocalMin b (B y) := Filter.Eventually.of_forall (fun z => hy ▸ hb z)
  have h0 : HasFDerivAt b 0 (B y) := hm.fderiv_eq_zero ▸ (db.differentiable (by simp) _).hasFDerivAt
  have ht := (ContinuousLinearMap.toSpanSingleton ℝ t).hasFDerivAt.comp (B y) h0
  have d := (hasFDerivAt_id (B y)).add ht
  have d' : HasFDerivAt (fun z => z + b z • t) (ContinuousLinearMap.id ℝ W) (B y) := by
    convert d using 1
    · ext; simp
    · simp
  exact (d'.hasMFDerivAt.comp y dB.hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.id_comp _)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E (2*n)) M]
variable (n M) in
def bad (K : Set M) [ChartedSpace (E n) K] (f : Diff n M) :=
  {z : M | ∃ x y : K, (x : M) = z ∧ f (y : M) = z ∧ ¬spanAt (E n) (E (2*n)) Subtype.val (fun y : K => f (y : M)) x y}

lemma badStep [IsManifold (model (2*n)) ∞ M] (K : Set M) [ChartedSpace (E n) K]
    (hK : MDifferentiable (model n) (model (2*n)) (Subtype.val : K → M)) (f g : Diff n M) (q : M) (b : ContDiffBump (chartAt (E (2*n)) q q)) (t : E (2*n)) :
    let e := chartAt (E (2*n)) q
    tsupport b ⊆ e.target → (∀ z ∈ e.source, g z ∈ e.source ∧ e (g z) = e z + b (e z) • t) →
    (∀ z ∉ e.symm '' tsupport b, (g : M → M) =ᶠ[𝓝 z] id) →
    (∀ x y : K, MDifferentiableAt (model n) (model (2*n)) (fun x : K => e x) x → MDifferentiableAt (model n) (model (2*n)) (fun y : K => e (f (y : M))) y → b (e (f (y : M))) ≠ 0 → e x = e (f (y : M)) + b (e (f (y : M))) • t → spanAt (E n) (E (2*n)) (fun x : K => e x) (fun y : K => e (f (y : M)) + b (e (f (y : M))) • t) x y) →
    bad n M K (f.trans g) ⊆ bad n M K f \ (e.source ∩ e ⁻¹' support b) := by
  intro e hC move outside regul
  rintro z ⟨x,y,rfl,hgy,hbad⟩
  let V := E n
  let W := E (2*n)
  let A := (Subtype.val : K → M)
  let B := fun y : K => f (y : M)
  let D := fun y : K => g (B y)
  change D y = A x at hgy
  change ¬spanAt V W A D x y at hbad
  have db : MDifferentiableAt (model n) (model (2*n)) B y := (f.contMDiff.mdifferentiable (by simp) _).comp y (hK y)
  have dd : MDifferentiableAt (model n) (model (2*n)) D y := (g.contMDiff.mdifferentiable (by simp) _).comp y db
  haveI : IsManifold 𝓘(ℝ,W) 1 M := IsManifold.of_le (I := model (2*n)) (n := ∞) (by simp)
  by_cases hy : B y ∈ e.source
  · have hx : A x ∈ e.source := hgy ▸ (move _ hy).1
    have eq : e (A x) = e (B y) + b (e (B y)) • t := (congrArg e hgy).symm.trans (move _ hy).2
    let C := fun y => e (B y) + b (e (B y)) • t
    have hC' : e ∘ D =ᶠ[𝓝 y] C := by
      filter_upwards [db.continuousAt (e.open_source.mem_nhds hy)] with z hz using (move _ hz).2
    let dC : V →L[ℝ] W := mfderiv (model n) (model (2*n)) C y
    let dD : V →L[ℝ] W := mfderiv (model n) (model (2*n)) (e ∘ D) y
    let dA : V →L[ℝ] W := mfderiv (model n) (model (2*n)) (e ∘ A) x
    have hCD : dD = dC := hC'.mfderiv_eq
    have hn := mt (chartSpan q A D hgy.symm hx (hK x) dd).mp hbad
    change ¬dA.toLinearMap.range ⊔ dD.toLinearMap.range = ⊤ at hn
    rw [hCD] at hn
    have de := mdifferentiable_chart (I := model (2*n)) q
    have dE := (de.mdifferentiableAt hy).comp y db
    have hzero : b (e (B y)) = 0 := by
      by_contra h; exact hn (regul x y ((de.mdifferentiableAt hx).comp x (hK x)) dE h eq)
    have hxy : B y = A x := e.injOn hy hx (by simpa [hzero] using eq.symm)
    have hh := dormant b b.contDiff (fun _ => b.nonneg) (e ∘ B) y hzero dE t
    change dC = _ at hh
    rw [hh] at hn
    refine ⟨⟨x,y,rfl,hxy,mt (chartSpan q A B hxy.symm hx (hK x) db).mpr hn⟩,fun h => h.2 ?_⟩
    change b (e (A x)) = 0; rwa [← hxy]
  · have hg := outside (B y) (by rintro ⟨z,hz,eq⟩; exact hy (eq ▸ e.map_target (hC hz)))
    have hDB : D =ᶠ[𝓝 y] B := hg.comp_tendsto db.continuousAt
    have hxy := hDB.self_of_nhds.symm.trans hgy
    refine ⟨⟨x,y,rfl,hxy,?_⟩,fun h => hy (hxy.symm ▸ h.1)⟩
    let a : V →L[ℝ] W := mfderiv (model n) (model (2*n)) A x
    let d' : V →L[ℝ] W := mfderiv (model n) (model (2*n)) D y
    let b' : V →L[ℝ] W := mfderiv (model n) (model (2*n)) B y
    have hm : d' = b' := hDB.mfderiv_eq
    change ¬a.toLinearMap.range ⊔ d'.toLinearMap.range = ⊤ at hbad
    rw [hm] at hbad; exact hbad

set_option maxHeartbeats 800000 in
lemma perturb [CompactSpace M] [T2Space M] [IsManifold (model (2*n)) ∞ M] (K : Set M) [ChartedSpace (E n) K] [IsManifold (model n) ∞ K] (hc : IsClosed K) (hE : IsSmoothEmbedding (model n) (model (2*n)) ∞ (Subtype.val : K → M)) (p : M) (hp : p ∉ K) :
    ∃ f : Diff n M, (f : M → M) =ᶠ[𝓝 p] id ∧ transverseImage n M K f := by
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  have step (q : K) : ∃ U : Set M, IsOpen U ∧ (q : M) ∈ U ∧ ∀ f : Diff n M, ∃ g : Diff n M, (g : M → M) =ᶠ[𝓝 p] id ∧ bad n M K (f.trans g) ⊆ bad n M K f \ U := by
    let e := chartAt (E (2*n)) (q : M)
    let s := e.target ∩ e.symm ⁻¹' ({p}ᶜ)
    have op : IsOpen s := e.symm.isOpen_inter_preimage isClosed_singleton.isOpen_compl
    have hq : e q ∈ s := ⟨e.map_source (mem_chart_source _ _),by simpa [e.left_inv (mem_chart_source _ _)] using (show (q : M) ≠ p from fun h => hp (h ▸ q.2))⟩
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hq)
    let b : ContDiffBump (e q) := ⟨r/4,r/2,by positivity,by linarith⟩
    have hc : tsupport b ⊆ s := by rw [b.tsupport_eq]; exact (closedBall_subset_ball (by dsimp [b]; linarith)).trans hs
    have ht : tsupport b ⊆ e.target := fun z hz => (hc hz).1
    refine ⟨e.source ∩ e ⁻¹' support b,e.isOpen_inter_preimage (by rw [b.support_eq]; exact isOpen_ball),⟨mem_chart_source _ _,?_⟩,?_⟩
    · change e q ∈ support b; rw [b.support_eq]; exact mem_ball_self b.rOut_pos
    · intro f
      have good := mergeReg n (fun x : K => e x) (fun y : K => e (f (y : M))) b b.contDiff
      have freq := mem_closure_iff_frequently.mp ((Measure.dense_of_ae good) (0 : E (2*n)))
      obtain ⟨t,qt,u,hu⟩ := (freq.and_eventually (bumpMove b b.contDiff b.hasCompactSupport)).exists
      have fixed (z) (hz : z ∉ tsupport b) : u z = z := by rw [hu, image_eq_zero_of_notMem_tsupport hz,zero_smul,add_zero]
      haveI : IsManifold 𝓘(ℝ,E (2*n)) ∞ M := inferInstanceAs (IsManifold (model (2*n)) ∞ M)
      obtain ⟨g,mg,out⟩ := extendMove (q : M) u b.hasCompactSupport ht fixed
      refine ⟨g,out p (by rintro ⟨z,hz,eq⟩; exact (hc hz).2 eq),badStep K (hE.contMDiff.mdifferentiable (by simp)) f g q b t ht ?_ out qt⟩
      intro z hz; exact ⟨(mg z hz).1, (mg z hz).2.trans (hu _)⟩
  choose U op mem use using step
  obtain ⟨s,hs⟩ := hc.isCompact.elim_finite_subcover U op (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  have aux (t : Finset K) : ∃ f : Diff n M, (f : M → M) =ᶠ[𝓝 p] id ∧ Disjoint (bad n M K f) (⋃ i ∈ t,U i) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ _,EventuallyEq.rfl,by simp⟩
    | insert i t _ ih =>
      obtain ⟨f,hf,hd⟩ := ih
      obtain ⟨g,hg,hb⟩ := use i f
      refine ⟨f.trans g,?_,?_⟩
      · filter_upwards [hf,hg] with x hx hy; change g (f x) = x; rw [hx]; exact hy
      · rw [Finset.set_biUnion_insert,Set.disjoint_union_right]
        exact ⟨Set.disjoint_left.mpr (fun x hx => (hb hx).2),hd.mono_left (fun x hx => (hb hx).1)⟩
  obtain ⟨f,hf,hd⟩ := aux s
  refine ⟨f,hf,?_⟩
  intro x y eq; by_contra h
  exact Set.disjoint_left.mp hd (show (x : M) ∈ bad n M K f from ⟨x,y,rfl,eq.symm,h⟩) (hs x.2)

lemma recoverySub [CompactSpace M] [T2Space M] [IsManifold (model (2*n)) ∞ M] (hn : 0 < n) (L K : Set M) [ChartedSpace (E n) L] [ChartedSpace (E n) K] [IsManifold (model n) ∞ K]
    (hc : IsClosed K) (hE : IsSmoothEmbedding (model n) (model (2*n)) ∞ (Subtype.val : K → M)) (h : intersectionData n M L = intersectionData n M K) : L ⊆ K := by
  intro p hp; by_contra hpk
  obtain ⟨f,he,hf⟩ := perturb K hc hE p hpk
  have ht : transverseImage n M L f ↔ transverseImage n M K f := Iff.of_eq (congrArg (fun F : PFun (Diff n M) ℕ => (F f).Dom) h)
  let x : L := ⟨p,hp⟩
  have hg : (fun z : L => f (z : M)) =ᶠ[𝓝 x] Subtype.val := he.comp_tendsto continuous_subtype_val.continuousAt
  have hr := ht.mpr hf x x he.self_of_nhds.symm
  let A : E n →L[ℝ] E (2*n) := mfderiv (model n) (model (2*n)) (Subtype.val : L → M) x
  let B : E n →L[ℝ] E (2*n) := mfderiv (model n) (model (2*n)) (fun z : L => f (z : M)) x
  change A.toLinearMap.range ⊔ B.toLinearMap.range = ⊤ at hr
  rw [show B = A from hg.mfderiv_eq, sup_idem, LinearMap.range_eq_top] at hr
  have hh := LinearMap.finrank_le_finrank_of_surjective hr
  change Module.finrank ℝ (E (2*n)) ≤ Module.finrank ℝ (E n) at hh
  simp [E] at hh; omega

lemma closedId [T2Space M] : @IsClosed (Diff n M) (diffTopology n M) {Diffeomorph.refl (model (2*n)) M ∞} := by
  let t := diffTopology n M
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  have hne : f ≠ Diffeomorph.refl (model (2*n)) M ∞ := hf
  obtain ⟨p,hp⟩ : ∃ x, f x ≠ x := by by_contra! h; exact hne (Diffeomorph.ext h)
  let e := chartAt (E (2*n)) p
  let e' := chartAt (E (2*n)) (f p)
  let U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E (2*n)) (E (2*n))) := {u | u 0 ≠ e' p}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage (by fun_prop)
  let V := {g : Diff n M | Set.MapsTo (fun z => g (e.symm z)) {e p} e'.source ∧ Set.MapsTo (iteratedFDeriv ℝ 0 (fun z => e' (g (e.symm z)))) {e p} U}
  have op : IsOpen V := TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, f p, {e p}, 0, U, isCompact_singleton, Set.singleton_subset_iff.mpr (e.map_source (mem_chart_source _ _)), hU, rfl⟩
  have ep : e.symm (e p) = p := e.left_inv (mem_chart_source _ _)
  by_cases hx : p ∈ e'.source
  · have hv : f ∈ V := by
      constructor
      · simp [Set.MapsTo, ep, e', mem_chart_source]
      · simp [Set.MapsTo, U, ep, e'.injOn.ne (mem_chart_source _ _) hx hp]
    apply Filter.mem_of_superset (op.mem_nhds hv)
    intro g hg heq; change g = Diffeomorph.refl _ _ _ at heq; subst g
    have hh := hg.2 (Set.mem_singleton (e p)); simpa [U,ep] using hh
  · let W := {g : Diff n M | Set.MapsTo (fun z => g (e.symm z)) {e p} e'.source ∧ Set.MapsTo (iteratedFDeriv ℝ 0 (fun z => e' (g (e.symm z)))) {e p} Set.univ}
    have ow : IsOpen W := TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, f p, {e p}, 0, Set.univ, isCompact_singleton, Set.singleton_subset_iff.mpr (e.map_source (mem_chart_source _ _)), isOpen_univ, rfl⟩
    have hw : f ∈ W := ⟨by simpa [Set.MapsTo, ep, e'] using mem_chart_source (E (2*n)) (f p), Set.mapsTo_univ _ _⟩
    apply Filter.mem_of_superset (ow.mem_nhds hw)
    intro g hg heq; change g = Diffeomorph.refl _ _ _ at heq; subst g
    apply hx; simpa [ep] using hg.1 (Set.mem_singleton (e p))
end OMA.Reco
open OMA.Reco

theorem OMA.solution : type_of% @OMA.S_mo_323444.main := by
  intro n M t c hn t2 sc comp sm
  let e := Diffeomorph.refl (model (2*n)) M ∞
  refine ⟨{e}, ⟨rfl, ?_, ?_⟩, @isCompact_singleton _ (diffTopology n M) e, closedId, ?_⟩
  · rintro f (rfl : f = e); rfl
  · rintro f (rfl : f = e) g (rfl : g = e); rfl
  · intro L K cL cK sL sK hL hK iL iK he
    refine ⟨e,rfl,?_⟩
    have h := Set.Subset.antisymm (recoverySub hn L K hK iK he) (recoverySub hn K L hL iL he.symm)
    simpa [e] using h