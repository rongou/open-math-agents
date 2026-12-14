import OMAStatements.S_arxiv_1912_07129

namespace OMA.R_arxiv_1912_07129_R1

open Set OMA.S_arxiv_1912_07129
open scoped Manifold ContDiff

/- Credit: @bigdegenenergy

On a symmetric set, an ordinary entire approximant to an odd map can be
replaced by its odd part without increasing the uniform error. The straight
segment from the original map to that odd part stays inside the error bound.
The trivial subgroup's Oka property supplies the ordinary approximation.
-/

def H1 : Prop :=
  ∀ (n m : ℕ) (B : Set (V n)) (F : V n → V m) (ε : ℝ),
    MapsTo (fun x => -x) B B → (∀ x, F (-x) = -F x) → Continuous F →
    nearHol (n := n) (m := m) F B → 0 < ε →
    (∃ q : V n → V m, Differentiable ℂ q ∧ ∀ x ∈ B, dist (q x) (F x) < ε) →
    ∃ P : C(unitInterval × V n, V m),
      (∀ x, P (0,x) = F x) ∧ (∀ s x, P (s,-x) = -P (s,x)) ∧
      Differentiable ℂ (fun x => P (1,x)) ∧
      ∀ s, nearHol (n := n) (m := m) (fun x => P (s,x)) B ∧
        ∀ x ∈ B, dist (P (s,x)) (F x) < ε

/-- The remaining cases: at least one of the no-interpolation, convex-set,
global reflection-coordinate assumptions fails. The coordinate change on the
target is required to preserve its given metric, not just its complex structure. -/
def H2 : Prop :=
  ∀ (d n m : ℕ) (G X Y : Type)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (V d) G] [LieGroup 𝓘(ℂ,V d) ω G]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace (V n) X]
    [IsManifold 𝓘(ℂ,V n) ω X] [MetricSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (V m) Y] [IsManifold 𝓘(ℂ,V m) ω Y] [MulAction G X] [MulAction G Y]
    {t : ℕ} (ρ : G →* Mat t) (K : Subgroup G),
    reductiveModel (d := d) ρ → compactForm ρ K → stein (n := n) X →
    holAction (G := G) (X := X) (d := d) (n := n) →
    holAction (G := G) (X := Y) (d := d) (n := m) →
    (∀ L ≤ K, IsClosed (L : Set G) → fixedOka (Y := Y) (m := m) L) →
    ∀ (Z A : Set X) (l : ℕ) (f : X → Y) (ε : ℝ),
    subvariety (n := n) Z → (∀ g : G, ∀ x ∈ Z, g • x ∈ Z) → IsCompact A →
    holHull (n := n) A = A → (∀ g ∈ K, ∀ x ∈ A, g • x ∈ A) → Continuous f →
    (∀ g ∈ K, ∀ x, f (g • x) = g • f x) → nearHol (n := n) (m := m) f (A ∪ Z) → 0 < ε →
    ¬ (Z = ∅ ∧ K = ⊤ ∧ ∃ (e : X ≃ₘ^1⟮𝓘(ℂ,V n),𝓘(ℂ,V n)⟯ V n)
        (b : Y ≃ₘ^1⟮𝓘(ℂ,V m),𝓘(ℂ,V m)⟯ V m) (σ : G → ℂ),
        Isometry b ∧ Convex ℝ (e '' A) ∧ (∃ g, σ g = -1) ∧
        (∀ g, σ g = 1 ∨ σ g = -1) ∧ (∀ g x, e (g • x) = σ g • e x) ∧
        (∀ g y, b (g • y) = σ g • b y)) →
    ∃ H : C(unitInterval × X,Y), (∀ x, H (0,x) = f x) ∧
      (∀ s, ∀ g ∈ K, ∀ x, H (s,g • x) = g • H (s,x)) ∧
      MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V m) (fun x => H (1,x)) ∧
      (∀ (g : G) x, H (1,g • x) = g • H (1,x)) ∧
      ∀ s, nearHol (n := n) (m := m) (fun x => H (s,x)) (A ∪ Z) ∧
        jetsAgree (n := n) (m := m) f (fun x => H (s,x)) Z l ∧
        ∀ x ∈ A, dist (H (s,x)) (f x) < ε

/-- A countable basis codes the points by subsets of the natural numbers. -/
theorem smallManifold (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] : Small.{0} M := by
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis (α := M)
  refine small_of_injective (f := fun x : M => {j : ℕ | x ∈ B j}) ?_
  intro x y hxy
  by_contra hne
  obtain ⟨_, ⟨j, rfl⟩, hx, hy⟩ := hB.exists_mem_of_ne hne
  change {i : ℕ | x ∈ B i} = {i : ℕ | y ∈ B i} at hxy
  apply hy
  change j ∈ {i : ℕ | y ∈ B i}
  rw [← hxy]
  exact hx

/-- Carry the atlas to a homeomorphic copy, preserving the chosen charts. -/
private theorem transportCharts {n : ℕ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace (V n) M] [IsManifold 𝓘(ℂ,V n) ω M]
    (e : M ≃ₜ N) :
    ∃ c : ChartedSpace (V n) N, letI := c
      IsManifold 𝓘(ℂ,V n) ω N ∧ ContMDiff 𝓘(ℂ,V n) 𝓘(ℂ,V n) ω e ∧
        ContMDiff 𝓘(ℂ,V n) 𝓘(ℂ,V n) ω e.symm ∧
        ∀ y : N, chartAt (V n) y = e.symm.transOpenPartialHomeomorph (chartAt (V n) (e.symm y)) := by
  letI c : ChartedSpace (V n) N :=
    { atlas := e.symm.transOpenPartialHomeomorph '' atlas (V n) M
      chartAt := fun y => e.symm.transOpenPartialHomeomorph (chartAt (V n) (e.symm y))
      mem_chart_source := fun y => by
        rw [Homeomorph.transOpenPartialHomeomorph_source]
        exact mem_chart_source (H := V n) (e.symm y)
      chart_mem_atlas := fun y => ⟨_, chart_mem_atlas _ _, rfl⟩ }
  have hc (y : N) : chartAt (V n) y =
      e.symm.transOpenPartialHomeomorph (chartAt (V n) (e.symm y)) := rfl
  letI : HasGroupoid N (contDiffGroupoid ω 𝓘(ℂ,V n)) := by
    constructor
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    change (e.symm.transOpenPartialHomeomorph a).symm.trans
      (e.symm.transOpenPartialHomeomorph b) ∈ contDiffGroupoid ω 𝓘(ℂ,V n)
    rw [Homeomorph.transOpenPartialHomeomorph_eq_trans,
      Homeomorph.transOpenPartialHomeomorph_eq_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph, Homeomorph.symm_symm,
      OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc
        e.toOpenPartialHomeomorph e.symm.toOpenPartialHomeomorph b,
      ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.self_trans_symm,
      Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_trans]
    exact HasGroupoid.compatible ha hb
  letI : IsManifold 𝓘(ℂ,V n) ω N := IsManifold.mk' _ _ _
  refine ⟨c, inferInstance, ?_, ?_, hc⟩
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have h : ContMDiffAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) ω (id : M → M) x := contMDiffAt_id
    rw [contMDiffAt_iff] at h
    simpa [extChartAt_coe, extChartAt_coe_symm, hc,
      Homeomorph.transOpenPartialHomeomorph_eq_trans, Function.comp_def] using h.2
  · intro y
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have h : ContMDiffAt 𝓘(ℂ,V n) 𝓘(ℂ,V n) ω (id : M → M) (e.symm y) := contMDiffAt_id
    rw [contMDiffAt_iff] at h
    simpa [extChartAt_coe, extChartAt_coe_symm, hc,
      Homeomorph.transOpenPartialHomeomorph_eq_trans, Function.comp_def] using h.2

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_07129.main := by
  classical
  intro h₁ h₂ d n m G X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ρ K
  intro hred hK hSt hX hY hO Z A l f ε hZ hZG hAc hAh hAK hfc hfK hfhol hε
  by_cases hs : Z = ∅ ∧ K = ⊤ ∧ ∃ (e : X ≃ₘ^1⟮𝓘(ℂ,V n),𝓘(ℂ,V n)⟯ V n)
      (b : Y ≃ₘ^1⟮𝓘(ℂ,V m),𝓘(ℂ,V m)⟯ V m) (σ : G → ℂ),
      Isometry b ∧ Convex ℝ (e '' A) ∧ (∃ g, σ g = -1) ∧
      (∀ g, σ g = 1 ∨ σ g = -1) ∧ (∀ g x, e (g • x) = σ g • e x) ∧
      (∀ g y, b (g • y) = σ g • b y)
  · obtain ⟨rfl, rfl, e, b, σ, hbIso, hconv, ⟨r, hr⟩, hσ, heact, hbact⟩ := hs
    have he : MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) e := e.mdifferentiable one_ne_zero
    have hei : MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V n) e.symm := e.symm.mdifferentiable one_ne_zero
    have hb : MDifferentiable 𝓘(ℂ,V m) 𝓘(ℂ,V m) b := b.mdifferentiable one_ne_zero
    have hbi : MDifferentiable 𝓘(ℂ,V m) 𝓘(ℂ,V m) b.symm := b.symm.mdifferentiable one_ne_zero
    have hex (x : X) : e (r • x) = -e x := by simp [heact, hr]
    have hby (y : Y) : b (r • y) = -b y := by simp [hbact, hr]
    let B := e '' A
    let F : V n → V m := b ∘ f ∘ e.symm
    have hsym : MapsTo (fun x => -x) B B := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨r • x, hAK r (Subgroup.mem_top r) x hx, hex x⟩
    have hodd (x : V n) : F (-x) = -F x := by
      have h : e (r • e.symm x) = -x := by simpa using hex (e.symm x)
      have hinv : e.symm (-x) = r • e.symm x := by rw [← h, e.symm_apply_apply]
      change b (f (e.symm (-x))) = -b (f (e.symm x))
      rw [hinv, hfK r (Subgroup.mem_top r), hby]
    have hFc : Continuous F := b.continuous.comp (hfc.comp e.symm.continuous)
    obtain ⟨U, hU, hAU, hfu⟩ := hfhol
    let W := e.symm ⁻¹' U
    have hW : IsOpen W := hU.preimage e.symm.continuous
    have hBW : B ⊆ W := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [W] using hAU (Or.inl hx)
    have hfW : MDifferentiableOn 𝓘(ℂ,V n) 𝓘(ℂ,V m) (f ∘ e.symm) W :=
      hfu.comp hei.mdifferentiableOn (fun _ hx => hx)
    have hFhol : nearHol F B := ⟨W, hW, hBW, hb.comp_mdifferentiableOn hfW⟩
    have hq : ∃ q : V n → V m, Differentiable ℂ q ∧ ∀ x ∈ B, dist (q x) (F x) < ε := by
      by_cases hB : B.Nonempty
      · have hbot : IsClosed ((⊥ : Subgroup G) : Set G) := by
          simpa using (isClosed_singleton : IsClosed ({1} : Set G))
        obtain ⟨q, hqhol, _, hqerr⟩ := hO ⊥ bot_le hbot n B W hB
          (hAc.image e.continuous) hconv hW hBW (f ∘ e.symm) hfW
          (by
            intro x _ g hg
            have hg' : g = 1 := hg
            simp [hg']) ε hε
        refine ⟨b ∘ q, (hb.comp hqhol).differentiable, ?_⟩
        intro x hx
        change dist (b (q x)) (b (f (e.symm x))) < ε
        rw [hbIso.dist_eq]
        exact hqerr x hx
      · exact ⟨fun _ => 0, differentiable_const 0, fun x hx => (hB ⟨x, hx⟩).elim⟩
    obtain ⟨P, hP0, hPodd, hP1, hP⟩ := h₁ n m B F ε hsym hodd hFc hFhol hε hq
    let H : unitInterval × X → Y := fun p => b.symm (P (p.1, e p.2))
    have hHc : Continuous H := b.symm.continuous.comp
      (P.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
    have hHeq (s : unitInterval) (g : G) (x : X) : H (s,g • x) = g • H (s,x) := by
      apply b.injective
      change b (b.symm (P (s,e (g • x)))) = b (g • b.symm (P (s,e x)))
      rw [b.apply_symm_apply, heact, hbact, b.apply_symm_apply]
      rcases hσ g with hg | hg
      · simp [hg]
      · simpa [hg] using hPodd s (e x)
    have hH1 : MDifferentiable 𝓘(ℂ,V n) 𝓘(ℂ,V m) (fun x => H (1,x)) :=
      hbi.comp (hP1.mdifferentiable.comp he)
    refine ⟨H, hHc, ?_, fun s g _ x => hHeq s g x, hH1, hHeq 1, ?_⟩
    · intro x
      change b.symm (P (0,e x)) = f x
      simp [hP0, F, Function.comp_def]
    · intro s
      obtain ⟨⟨D, hD, hBD, hPs⟩, hPerr⟩ := hP s
      refine ⟨⟨e ⁻¹' D, hD.preimage e.continuous, ?_, ?_⟩, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ A := by simpa using hx
        exact hBD ⟨x, hx', rfl⟩
      · exact hbi.comp_mdifferentiableOn (hPs.comp he.mdifferentiableOn (fun _ hx => hx))
      · intro z hz
        exact (notMem_empty z hz).elim
      · intro x hx
        rw [← hbIso.dist_eq]
        simpa [H, F, Function.comp_def] using hPerr (e x) ⟨x, hx, rfl⟩
  · -- Apply the open remainder to equivalent small copies, then pull back.
    letI : Small.{0} G := smallManifold G
    letI : Small.{0} X := smallManifold X
    letI : Small.{0} Y := smallManifold Y
    let G' := Shrink.{0} G
    let X' := Shrink.{0} X
    let Y' := Shrink.{0} Y
    let ge : G' ≃ G := (equivShrink G).symm
    let xe : X' ≃ X := (equivShrink X).symm
    let ye : Y' ≃ Y := (equivShrink Y).symm
    letI : TopologicalSpace G' := ge.topologicalSpace
    letI : TopologicalSpace X' := xe.topologicalSpace
    letI : MetricSpace Y' := ye.metricSpace
    let g : G' ≃ₜ G := ge.homeomorph
    let x : X' ≃ₜ X := xe.homeomorph
    let y : Y' ≃ₜ Y := ye.homeomorph
    letI : Group G' := ge.group
    let gm : G' ≃* G := ge.mulEquiv
    have hg (a : G') : gm a = g a := rfl
    have hgi (a : G) : gm.symm a = g.symm a := rfl
    have hyiso : Isometry y := Isometry.of_dist_eq (fun _ _ => rfl)
    let gc : G' ≃ₜ* G :=
      { toMulEquiv := gm
        continuous_toFun := g.continuous
        continuous_invFun := g.symm.continuous }
    letI : IsTopologicalGroup G' := gc.isTopologicalGroup
    letI : T2Space G' := g.symm.t2Space
    letI : T2Space X' := x.symm.t2Space
    letI : SecondCountableTopology G' := g.secondCountableTopology
    letI : SecondCountableTopology X' := x.secondCountableTopology
    letI : SecondCountableTopology Y' := y.secondCountableTopology
    obtain ⟨cg, ig, hga, hgb, _⟩ := transportCharts (n := d) g.symm
    obtain ⟨cx, ix, hxa, hxb, _⟩ := transportCharts (n := n) x.symm
    obtain ⟨cy, iy, hya, hyb, hychart⟩ := transportCharts (n := m) y.symm
    letI : ChartedSpace (V d) G' := cg
    letI : ChartedSpace (V n) X' := cx
    letI : ChartedSpace (V m) Y' := cy
    letI : IsManifold 𝓘(ℂ,V d) ω G' := ig
    letI : IsManifold 𝓘(ℂ,V n) ω X' := ix
    letI : IsManifold 𝓘(ℂ,V m) ω Y' := iy
    letI : LieGroup 𝓘(ℂ,V d) ω G' := by
      refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
      · have hm : ContMDiff ((𝓘(ℂ,V d)).prod 𝓘(ℂ,V d)) 𝓘(ℂ,V d) ω
            (fun p : G × G => p.1 * p.2) := contMDiff_mul 𝓘(ℂ,V d) ω
        have hp := hgb.prodMap hgb
        exact hga.comp (hm.comp hp)
      · have hi : ContMDiff 𝓘(ℂ,V d) 𝓘(ℂ,V d) ω (fun a : G => a⁻¹) :=
          contMDiff_inv 𝓘(ℂ,V d) ω
        exact hga.comp (hi.comp hgb)
    letI : MulAction G' X := MulAction.compHom X gm.toMonoidHom
    letI : MulAction G' Y := MulAction.compHom Y gm.toMonoidHom
    letI : MulAction G' X' := xe.mulAction (M := G')
    letI : MulAction G' Y' := ye.mulAction (M := G')
    have gx (a : G') (p : X') : x (a • p) = gm a • x p := x.apply_symm_apply _
    have gy (a : G') (p : Y') : y (a • p) = gm a • y p := y.apply_symm_apply _
    have gxi (a : G) (p : X) : gm.symm a • x.symm p = x.symm (a • p) := by
      apply x.injective
      simp only [gx, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]
    have gyi (a : G) (p : Y) : gm.symm a • y.symm p = y.symm (a • p) := by
      apply y.injective
      simp only [gy, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]
    have hgd := hgb.mdifferentiable (by simp)
    have hxd := hxb.mdifferentiable (by simp)
    have hxid := hxa.mdifferentiable (by simp)
    have hyd := hyb.mdifferentiable (by simp)
    have hyid := hya.mdifferentiable (by simp)
    let ρ' := ρ.comp gm.toMonoidHom
    let K' := K.comap gm.toMonoidHom
    have hred' : reductiveModel (d := d) ρ' := by
      obtain ⟨hE, hD, hstar, eqs, hpol⟩ := hred
      refine ⟨hE.comp g.isEmbedding, fun i j => (hD i j).comp hgd, ?_, eqs, ?_⟩
      · intro a
        obtain ⟨c, hc⟩ := hstar (gm a)
        exact ⟨gm.symm c, by simpa [ρ'] using hc⟩
      · intro T
        rw [← hpol]
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨gm a, ha⟩
        · rintro ⟨a, ha⟩
          exact ⟨gm.symm a, by simpa [ρ'] using ha⟩
    have hK' : compactForm ρ' K' := fun a => hK (gm a)
    have hull (S : Set X) : holHull (n := n) (x ⁻¹' S) = x ⁻¹' holHull (n := n) S := by
      ext p
      constructor
      · intro hp q hq
        obtain ⟨a, ha, hle⟩ := hp (q ∘ x) (hq.comp hxd)
        exact ⟨x a, ha, hle⟩
      · intro hp q hq
        obtain ⟨a, ha, hle⟩ := hp (q ∘ x.symm) (hq.comp hxid)
        exact ⟨x.symm a, by simpa using ha, by simpa using hle⟩
    have hSt' : stein (n := n) X' := by
      constructor
      · intro B hB
        have hpre : x ⁻¹' (x '' B) = B := Set.preimage_image_eq _ x.injective
        rw [← hpre, hull]
        exact x.isCompact_preimage.mpr (hSt.1 _ (hB.image x.continuous))
      · intro a b hab
        obtain ⟨q, hq, hne⟩ := hSt.2 (x a) (x b) (x.injective.ne hab)
        exact ⟨q ∘ x, hq.comp hxd, hne⟩
    have hX' : holAction (G := G') (X := X') (d := d) (n := n) :=
      hxid.comp (hX.comp (hgd.prodMap hxd))
    have hY' : holAction (G := G') (X := Y') (d := d) (n := m) :=
      hyid.comp (hY.comp (hgd.prodMap hyd))
    have hO' : ∀ L ≤ K', IsClosed (L : Set G') → fixedOka (Y := Y') (m := m) L := by
      intro L hL hLc j B U hB hBc hBv hU hBU q hq hqf δ hδ
      let L₀ := L.map gm.toMonoidHom
      have hL₀ : L₀ ≤ K := by
        rintro _ ⟨a, ha, rfl⟩
        exact hL ha
      have hL₀c : IsClosed (L₀ : Set G) := g.isClosedMap (L : Set G') hLc
      obtain ⟨r, hr, hrf, hrd⟩ := hO L₀ hL₀ hL₀c j B U hB hBc hBv hU hBU (y ∘ q)
        (hyd.comp_mdifferentiableOn hq) (by
          rintro p hp _ ⟨a, ha, rfl⟩
          change gm a • y (q p) = y (q p)
          rw [← gy, hqf hp a ha]) δ hδ
      refine ⟨y.symm ∘ r, hyid.comp hr, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩ a ha
        apply y.injective
        simpa only [gy, Function.comp_apply, Homeomorph.apply_symm_apply] using
          hrf (mem_range_self p) (gm a) ⟨a, ha, rfl⟩
      · intro p hp
        rw [← hyiso.dist_eq]
        simpa using hrd p hp
    let Z' := x ⁻¹' Z
    let A' := x ⁻¹' A
    let f' : X' → Y' := y.symm ∘ f ∘ x
    have hZ' : subvariety (n := n) Z' := by
      refine ⟨hZ.1.preimage x.continuous, ?_⟩
      intro p hp
      obtain ⟨U, hU, hpU, k, q, hq, hzero⟩ := hZ.2 (x p) hp
      exact ⟨x ⁻¹' U, hU.preimage x.continuous, hpU, k, fun i => q i ∘ x,
        fun i => (hq i).comp hxd.mdifferentiableOn (fun _ h => h), fun a ha => hzero (x a) ha⟩
    have hZG' : ∀ a : G', ∀ p ∈ Z', a • p ∈ Z' := by
      intro a p hp
      change x (a • p) ∈ Z
      rw [gx]
      exact hZG (gm a) (x p) hp
    have hAc' : IsCompact A' := x.isCompact_preimage.mpr hAc
    have hAh' : holHull (n := n) A' = A' := by
      change holHull (n := n) (x ⁻¹' A) = x ⁻¹' A
      rw [hull, hAh]
    have hAK' : ∀ a ∈ K', ∀ p ∈ A', a • p ∈ A' := by
      intro a ha p hp
      change x (a • p) ∈ A
      rw [gx]
      exact hAK (gm a) ha (x p) hp
    have hfc' : Continuous f' := y.symm.continuous.comp (hfc.comp x.continuous)
    have hfK' : ∀ a ∈ K', ∀ p, f' (a • p) = a • f' p := by
      intro a ha p
      apply y.injective
      simpa only [f', Function.comp_apply, y.apply_symm_apply, gx, gy] using hfK (gm a) ha (x p)
    have hfhol' : nearHol (n := n) (m := m) f' (A' ∪ Z') := by
      obtain ⟨U, hU, hsub, hfU⟩ := hfhol
      exact ⟨x ⁻¹' U, hU.preimage x.continuous, fun p hp => hsub hp,
        hyid.comp_mdifferentiableOn (hfU.comp hxd.mdifferentiableOn (fun _ h => h))⟩
    have hn' : ¬ (Z' = ∅ ∧ K' = ⊤ ∧ ∃ (e : X' ≃ₘ^1⟮𝓘(ℂ,V n),𝓘(ℂ,V n)⟯ V n)
        (b : Y' ≃ₘ^1⟮𝓘(ℂ,V m),𝓘(ℂ,V m)⟯ V m) (σ : G' → ℂ),
        Isometry b ∧ Convex ℝ (e '' A') ∧ (∃ a, σ a = -1) ∧
        (∀ a, σ a = 1 ∨ σ a = -1) ∧ (∀ a p, e (a • p) = σ a • e p) ∧
        (∀ a p, b (a • p) = σ a • b p)) := by
      rintro ⟨hz', hk', e, b, σ, hb, hc, ⟨a, ha⟩, hσ, he, hb'⟩
      apply hs
      let ex : X ≃ₘ^1⟮𝓘(ℂ,V n),𝓘(ℂ,V n)⟯ X' :=
        ⟨x.symm.toEquiv, hxa.of_le (by simp), hxb.of_le (by simp)⟩
      let ey : Y ≃ₘ^1⟮𝓘(ℂ,V m),𝓘(ℂ,V m)⟯ Y' :=
        ⟨y.symm.toEquiv, hya.of_le (by simp), hyb.of_le (by simp)⟩
      refine ⟨?_, ?_, ex.trans e, ey.trans b, σ ∘ gm.symm, hb.comp ?_, ?_,
        ⟨gm a, by simpa using ha⟩, fun k => hσ _, ?_, ?_⟩
      · apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh : x.symm p ∈ Z' := by simpa [Z'] using hp
        simpa [hz'] using hh
      · apply top_unique
        intro k _
        have hh : gm.symm k ∈ K' := by rw [hk']; exact Subgroup.mem_top _
        change gm (gm.symm k) ∈ K at hh
        simpa using hh
      · apply Isometry.of_dist_eq
        intro p q
        change dist (y.symm p) (y.symm q) = dist p q
        simpa only [y.apply_symm_apply] using (hyiso.dist_eq (y.symm p) (y.symm q)).symm
      · change Convex ℝ ((e ∘ x.symm) '' A)
        rw [Set.image_comp, x.image_symm]
        exact hc
      · intro k p
        change e (x.symm (k • p)) = σ (gm.symm k) • e (x.symm p)
        rw [← gxi]
        exact he _ _
      · intro k p
        change b (y.symm (k • p)) = σ (gm.symm k) • b (y.symm p)
        rw [← gyi]
        exact hb' _ _
    obtain ⟨P, p0, pEq, p1, pG, pRest⟩ := h₂ d n m G' X' Y' ρ' K' hred' hK' hSt' hX' hY'
      hO' Z' A' l f' ε hZ' hZG' hAc' hAh' hAK' hfc' hfK' hfhol' hε hn'
    let H : unitInterval × X → Y := fun p => y (P (p.1,x.symm p.2))
    refine ⟨H, y.continuous.comp (P.continuous.comp
      (continuous_fst.prodMk (x.symm.continuous.comp continuous_snd))), ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      simp [H, p0, f']
    · intro s a ha p
      have hka : gm.symm a ∈ K' := by change gm (gm.symm a) ∈ K; simpa using ha
      simpa only [H, gxi, gy, MulEquiv.apply_symm_apply] using
        congrArg y (pEq s (gm.symm a) hka (x.symm p))
    · exact hyd.comp (p1.comp hxid)
    · intro a p
      simpa only [H, gxi, gy, MulEquiv.apply_symm_apply] using
        congrArg y (pG (gm.symm a) (x.symm p))
    · intro s
      obtain ⟨⟨U, hU, hsub, hPU⟩, hjet, herr⟩ := pRest s
      refine ⟨⟨x.symm ⁻¹' U, hU.preimage x.symm.continuous, ?_,
        hyd.comp_mdifferentiableOn (hPU.comp hxid.mdifferentiableOn (fun _ h => h))⟩, ?_, ?_⟩
      · intro p hp
        apply hsub
        simpa [A', Z'] using hp
      · intro p hp
        have hzp : x.symm p ∈ Z' := by simpa [Z'] using hp
        obtain ⟨hval, W, hW, hWp, hF, hP, hJ⟩ := hjet (x.symm p) hzp
        have hv : y (f' (x.symm p)) = f p := by simp [f']
        refine ⟨by simpa only [H, hv] using congrArg y hval, x.symm ⁻¹' W,
          hW.preimage x.symm.continuous, hWp, ?_, ?_, ?_⟩
        · intro q hq
          have h := hF hq
          simpa only [hychart, Homeomorph.symm_symm, Homeomorph.transOpenPartialHomeomorph_source,
            Set.mem_preimage, hv, f', Function.comp_apply, Homeomorph.apply_symm_apply] using h
        · intro q hq
          have h := hP hq
          simpa only [hychart, Homeomorph.symm_symm, Homeomorph.transOpenPartialHomeomorph_source,
            Set.mem_preimage, hv, H] using h
        · intro i
          obtain ⟨k, r, hr, hd⟩ := hJ i
          refine ⟨k, fun a j => r a j ∘ x.symm, ?_, ?_⟩
          · intro a j
            refine ⟨(hr a j).1.comp hxid.mdifferentiableOn (fun _ h => h), ?_⟩
            intro q hq
            exact (hr a j).2 (x.symm q) ⟨hq.1, by simpa [Z'] using hq.2⟩
          · intro q hq
            have hh := hd (x.symm q) hq
            simpa only [hychart, Homeomorph.symm_symm, Homeomorph.transOpenPartialHomeomorph_eq_trans,
              OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
              hv, f', Function.comp_apply, Homeomorph.apply_symm_apply, H] using hh
      · intro p hp
        have ha : x.symm p ∈ A' := by simpa [A'] using hp
        simpa [H, ← hyiso.dist_eq, f'] using herr (x.symm p) ha

end OMA.R_arxiv_1912_07129_R1
