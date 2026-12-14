import OMAStatements.S_mo_450034
import Mathlib

-- Problem: mo-450034
-- Upstream: https://mathoverflow.net/questions/450034
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux450034

open Bundle

noncomputable def vv {B : Type} {F : Type} {E : B → Type} [∀ x, AddCommGroup (E x)]
    (o : B) (e : TotalSpace F E) : E o := by
  classical
  exact if h : e.proj = o then cast (congrArg E h) e.snd else 0

theorem vv_mk {B : Type} {F : Type} {E : B → Type} [∀ x, AddCommGroup (E x)]
    (o : B) (w : E o) : vv o (⟨o, w⟩ : TotalSpace F E) = w := by
  simp [vv]

theorem K2 {B : Type} {F : Type} {E : B → Type} [∀ x, AddCommGroup (E x)]
    (o : B) (e : TotalSpace F E) (h : e.proj = o) : (⟨o, vv o e⟩ : TotalSpace F E) = e := by
  rcases e with ⟨x, w⟩
  change x = o at h
  subst h
  rw [vv_mk]

theorem vv_add {B : Type} {F : Type} {E : B → Type} [∀ x, AddCommGroup (E x)]
    (o : B) (x : B) (hx : x = o) (a b : E x) :
    vv o (⟨x, a + b⟩ : TotalSpace F E) = vv o (⟨x, a⟩ : TotalSpace F E) + vv o (⟨x, b⟩ : TotalSpace F E) := by
  subst hx
  simp only [vv_mk]

theorem vv_smul {B : Type} {F : Type} {E : B → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)]
    (o : B) (x : B) (hx : x = o) (c : ℝ) (a : E x) :
    vv o (⟨x, c • a⟩ : TotalSpace F E) = c • vv o (⟨x, a⟩ : TotalSpace F E) := by
  subst hx
  simp only [vv_mk]

end OMA.Aux450034

open Bundle OMA.S_mo_450034 OMA.Aux450034 in
theorem OMA.solution : type_of% @OMA.S_mo_450034.main := by
  intro G _ _ _ H hsec F E _ _ _ _ hproj hinc A hA1 hAmul hAcont hAlin
  set o : G ⧸ H := ((1 : G) : G ⧸ H) with ho
  have K1 : ∀ g (e : TotalSpace F E), (A g e).proj = g • e.proj := by
    rintro g ⟨x, v⟩
    obtain ⟨L, hL⟩ := hAlin g x
    rw [hL v]
  have hHo : ∀ h : H, (h : G) • o = o := by
    intro h
    show (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by simp)
  have hinv : ∀ (g : G) (y : G ⧸ H), (g : G ⧸ H) = y → g⁻¹ • y = o := by
    rintro g y rfl
    show ((g⁻¹ * g : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [inv_mul_cancel]
  have hgo : ∀ g : G, g • o = (g : G ⧸ H) := by
    intro g
    show ((g * 1 : G) : G ⧸ H) = _
    rw [mul_one]
  have hAh : ∀ (h : H) (v : E o),
      (⟨o, vv o (A h ⟨o, v⟩)⟩ : TotalSpace F E) = A h ⟨o, v⟩ :=
    fun h v => K2 o _ (by rw [K1]; exact hHo h)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : H →* Module.End ℝ (E o), ∀ h v, ρ h v = vv o (A h ⟨o, v⟩) := by
    refine ⟨{ toFun := fun h => { toFun := fun v => vv o (A h ⟨o, v⟩), map_add' := ?_,
                                   map_smul' := ?_ },
              map_one' := ?_, map_mul' := ?_ }, fun _ _ => rfl⟩
    · intro v w
      obtain ⟨L, hL⟩ := hAlin h o
      rw [hL, hL, hL, map_add]
      exact vv_add o _ (hHo h) _ _
    · intro c v
      obtain ⟨L, hL⟩ := hAlin h o
      rw [hL, hL, map_smul]
      exact vv_smul o _ (hHo h) _ _
    · ext v
      show vv o (A ((1 : H) : G) ⟨o, v⟩) = v
      rw [Subgroup.coe_one, hA1, vv_mk]
    · intro h h'
      ext v
      show vv o (A ((h * h' : H) : G) ⟨o, v⟩) = vv o (A h ⟨o, vv o (A h' ⟨o, v⟩)⟩)
      rw [Subgroup.coe_mul, hAmul, hAh]
  refine ⟨ρ, fun h v => by rw [hρ]; exact (hAh h v).symm, ?_⟩
  have hwd : ∀ p q : G × E o, AssocRel H ρ p q → A p.1 ⟨o, p.2⟩ = A q.1 ⟨o, q.2⟩ := by
    rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
    dsimp only at h1 h2 ⊢
    rw [h1, h2, hAmul, hρ, hAh]
  let Φ0 : Quot (AssocRel H ρ) → TotalSpace F E := Quot.lift (fun p => A p.1 ⟨o, p.2⟩) hwd
  have hinj : Function.Injective Φ0 := by
    rintro ⟨⟨g, v⟩⟩ ⟨⟨g', v'⟩⟩ hab
    have hab' : A g ⟨o, v⟩ = A g' ⟨o, v'⟩ := hab
    have hmem : g⁻¹ * g' ∈ H := by
      have := congrArg TotalSpace.proj hab'
      rw [K1, K1] at this
      exact QuotientGroup.eq.mp ((hgo g).symm.trans (this.trans (hgo g')))
    apply Quot.sound
    refine ⟨⟨g⁻¹ * g', hmem⟩, by simp, ?_⟩
    show v = ρ ⟨g⁻¹ * g', hmem⟩ v'
    rw [hρ]
    show v = vv o (A (g⁻¹ * g') ⟨o, v'⟩)
    rw [hAmul, ← hab', ← hAmul, inv_mul_cancel, hA1, vv_mk]
  have hsurj : Function.Surjective Φ0 := by
    intro e
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s := H) e.proj
    refine ⟨Quot.mk _ (g, vv o (A g⁻¹ e)), ?_⟩
    show A g ⟨o, vv o (A g⁻¹ e)⟩ = e
    rw [K2 o _ (by rw [K1]; exact hinv g _ hg), ← hAmul, mul_inv_cancel, hA1]
  have hcont : Continuous Φ0 := by
    refine continuous_quot_lift _ ?_
    exact hAcont.comp (continuous_fst.prodMk ((hinc o).continuous.comp continuous_snd))
  refine ⟨{ toEquiv := Equiv.ofBijective Φ0 ⟨hinj, hsurj⟩, continuous_toFun := hcont,
            continuous_invFun := ?_ }, fun g v => rfl⟩
  rw [continuous_iff_continuousAt]
  intro e
  obtain ⟨U, hU, s, hs, hsU⟩ := hsec e.proj
  have hpre : (TotalSpace.proj : TotalSpace F E → G ⧸ H) ⁻¹' U ∈ nhds e := hproj.continuousAt hU
  have h1 : ContinuousOn (fun e' : TotalSpace F E => s e'.proj)
      ((TotalSpace.proj : TotalSpace F E → G ⧸ H) ⁻¹' U) :=
    hs.comp hproj.continuousOn (fun e' he' => he')
  have h2 : ContinuousOn (fun e' : TotalSpace F E => vv o (A (s e'.proj)⁻¹ e'))
      ((TotalSpace.proj : TotalSpace F E → G ⧸ H) ⁻¹' U) := by
    rw [(hinc o).continuousOn_iff]
    refine ContinuousOn.congr (f := fun e' : TotalSpace F E => A (s e'.proj)⁻¹ e') ?_ ?_
    · exact hAcont.comp_continuousOn (h1.inv.prodMk continuousOn_id)
    · intro e' he'
      exact K2 o _ (by rw [K1]; exact hinv _ _ (hsU _ he'))
  have hL : ContinuousOn (fun e' : TotalSpace F E =>
      (Quot.mk (AssocRel H ρ) (s e'.proj, vv o (A (s e'.proj)⁻¹ e'))))
      ((TotalSpace.proj : TotalSpace F E → G ⧸ H) ⁻¹' U) :=
    continuous_quot_mk.comp_continuousOn (h1.prodMk h2)
  refine (hL.congr ?_).continuousAt hpre
  intro e' he'
  show (Equiv.ofBijective Φ0 ⟨hinj, hsurj⟩).symm e' = _
  rw [Equiv.symm_apply_eq]
  show e' = A (s e'.proj) ⟨o, vv o (A (s e'.proj)⁻¹ e')⟩
  rw [K2 o _ (by rw [K1]; exact hinv _ _ (hsU _ he')), ← hAmul, mul_inv_cancel, hA1]
