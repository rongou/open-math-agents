import OMAStatements.S_mo_316499
import Mathlib

open CategoryTheory

theorem OMA.L316499.alg {V U W : Type*} [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
    (p : V →+ U) (d : U →+ W) (hU : ∀ u : U, u + u = 0)
    (h1 : ∀ v, p v = 0 → ∃ w, w + w = v)
    (h2 : ∀ u, d u = 0 → ∃ v, p v = u) (h2' : ∀ v, d (p v) = 0)
    (h3 : ∀ w, w + w = 0 → ∃ u, d u = w) :
    Nonempty (U ≃+ (V ⧸ LinearMap.range (LinearMap.id + LinearMap.id : V →ₗ[ℤ] V)) ×
      LinearMap.ker (LinearMap.id + LinearMap.id : W →ₗ[ℤ] W)) := by
  set S := LinearMap.range (LinearMap.id + LinearMap.id : V →ₗ[ℤ] V) with hS
  set K := LinearMap.ker (LinearMap.id + LinearMap.id : W →ₗ[ℤ] W) with hK
  have hA : ∀ x : V ⧸ S, 2 • x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [two_nsmul, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      exact ⟨v, rfl⟩
  have hB : ∀ x : K, 2 • x = 0 := by
    intro x
    apply Subtype.ext
    have h0 : (LinearMap.id + LinearMap.id : W →ₗ[ℤ] W) x = 0 := x.2
    simp only [LinearMap.add_apply, LinearMap.id_apply] at h0
    simp [two_nsmul, h0]
  have hU2 : ∀ u : U, 2 • u = 0 := fun u => by rw [two_nsmul]; exact hU u
  let _ : Module (ZMod 2) (V ⧸ S) := AddCommGroup.zmodModule hA
  let _ : Module (ZMod 2) K := AddCommGroup.zmodModule hB
  let _ : Module (ZMod 2) U := AddCommGroup.zmodModule hU2
  have hpS : S ≤ LinearMap.ker p.toIntLinearMap := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    show p (w + w) = 0
    rw [map_add, hU]
  let f0 := S.liftQ p.toIntLinearMap hpS
  let f : V ⧸ S →ₗ[ZMod 2] U := f0.toAddMonoidHom.toZModLinearMap 2
  have hd : ∀ u, d u ∈ K := fun u => by
    rw [hK, LinearMap.mem_ker]
    simp only [LinearMap.add_apply, LinearMap.id_apply, ← map_add, hU, map_zero]
  let g0 := d.toIntLinearMap.codRestrict K hd
  let g : U →ₗ[ZMod 2] K := g0.toAddMonoidHom.toZModLinearMap 2
  have hfv : ∀ v : V, f (Submodule.Quotient.mk v) = p v := fun v => rfl
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [hfv] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨w, hw⟩ := h1 v hx
      exact ⟨w, hw⟩
  have hex : Function.Exact f g := by
    intro u
    constructor
    · intro hu
      have hdu : d u = 0 := congrArg Subtype.val hu
      obtain ⟨v, rfl⟩ := h2 u hdu
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    · rintro ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        rw [hfv]
        apply Subtype.ext
        exact h2' v
  have hgsurj : Function.Surjective g := by
    rintro ⟨w, hw⟩
    have hw' : (LinearMap.id + LinearMap.id : W →ₗ[ℤ] W) w = 0 := hw
    simp only [LinearMap.add_apply, LinearMap.id_apply] at hw'
    obtain ⟨u, rfl⟩ := h3 w hw'
    exact ⟨u, rfl⟩
  obtain ⟨l, hl⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hgsurj)
  exact ⟨((hex.splitSurjectiveEquiv hfinj ⟨l, hl⟩).1).toAddEquiv⟩

theorem OMA.L316499.exact_of {k G : Type} [CommRing k] [Group G]
    (S : ShortComplex (Rep.{0} k G))
    (h : ∀ x₂ : S.X₂, S.g.hom x₂ = 0 → ∃ x₁ : S.X₁, S.f.hom x₁ = x₂) : S.Exact :=
  (forget₂ (Rep.{0} k G) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => h x hx

theorem OMA.L316499.mapadd {G : Type} [Group G] {A B : Rep ℤ G} (φ ψ : A ⟶ B) (n : ℕ) :
    (groupCohomology.functor ℤ G n).map (φ + ψ) =
      (groupCohomology.functor ℤ G n).map φ + (groupCohomology.functor ℤ G n).map ψ := by
  show HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℤ G).map (φ + ψ)) n = _
  rw [Functor.map_add, HomologicalComplex.homologyMap_add]
  rfl

theorem OMA.L316499.map_two {G : Type} [Group G] {A : Rep ℤ G} (n : ℕ) :
    ((groupCohomology.functor ℤ G n).map (𝟙 A + 𝟙 A)).hom = LinearMap.id + LinearMap.id := by
  rw [OMA.L316499.mapadd, CategoryTheory.Functor.map_id, ModuleCat.hom_add, ModuleCat.hom_id]

theorem OMA.solution : type_of% @OMA.S_mo_316499.main := by
  intro G _ χ n V W U
  let A := OMA.S_mo_316499.signRep χ
  let T := Rep.trivial ℤ G (ZMod 2)
  let redL : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  let red : A ⟶ T := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ redL (by
    intro g v
    show ((((χ g : ℤ) * v : ℤ)) : ZMod 2) = (v : ZMod 2)
    rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]))
  have hred : ∀ v : ℤ, red.hom v = (v : ZMod 2) := fun v => rfl
  let X : ShortComplex (Rep ℤ G) := ShortComplex.mk (𝟙 A + 𝟙 A) red (by
    ext
    show ((1 + 1 : ℤ) : ZMod 2) = 0
    decide)
  have hX : X.ShortExact := {
    exact := OMA.L316499.exact_of X (by
      show ∀ x : ℤ, X.g.hom x = 0 → ∃ y : ℤ, X.f.hom y = x
      intro x hx
      have hx' : ((x : ℤ) : ZMod 2) = 0 := hx
      obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx'
      exact ⟨c, show c + c = 2 * c by ring⟩)
    mono_f := by
      rw [Rep.mono_iff_injective]
      show ∀ x y : ℤ, X.f.hom x = X.f.hom y → x = y
      intro x y hxy
      have h3 : x + x = y + y := hxy
      omega
    epi_g := by
      rw [Rep.epi_iff_surjective]
      show ∀ z : ZMod 2, ∃ a : ℤ, X.g.hom a = z
      intro z
      refine ⟨(z.val : ℤ), ?_⟩
      show ((z.val : ℤ) : ZMod 2) = z
      simp }
  have hT : (𝟙 T + 𝟙 T : T ⟶ T) = 0 := by
    ext x
    have h : ∀ y : ZMod 2, y + y = 0 := by decide
    exact h x
  let p := ((groupCohomology.functor ℤ G n).map red).hom
  let d := (groupCohomology.δ hX n (n + 1) rfl).hom
  have two : ∀ (B : Rep ℤ G) (m : ℕ) (x : groupCohomology B m),
      ((groupCohomology.functor ℤ G m).map (𝟙 B + 𝟙 B)).hom x = x + x := by
    intro B m x
    rw [OMA.L316499.map_two]
    rfl
  have hU : ∀ u : U, u + u = 0 := by
    intro u
    rw [← two T n u, hT, Functor.map_zero]
    rfl
  have e2 := (ShortComplex.moduleCat_exact_iff _).1 (groupCohomology.mapShortComplex₂_exact hX n)
  have e3 := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₃_exact hX (i := n) (j := n + 1) rfl)
  have e1 := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₁_exact hX (i := n) (j := n + 1) rfl)
  have z3 := (groupCohomology.mapShortComplex₃ hX (i := n) (j := n + 1) rfl).moduleCat_zero_apply
  refine OMA.L316499.alg p.toAddMonoidHom d.toAddMonoidHom hU ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨w, hw⟩ := e2 v hv
    exact ⟨w, (two A n w).symm.trans hw⟩
  · intro u hu
    exact e3 u hu
  · intro v
    exact z3 v
  · intro w hw
    exact e1 w ((two A (n + 1) w).trans hw)
