import OMAReductions.R_arxiv_2403_10727_R1

/-!
# Proof of H1 (Holm 2004, Prop. 2.27): Gorenstein Projective Modules of Finite Projective Dimension are Projective

Credit: @bigdegenenergy

Every Gorenstein projective left `R`-module of finite projective dimension is projective.
-/

namespace OMA.P_arxiv_2403_10727_R1_H1

open CategoryTheory

private noncomputable def resolutionShortComplex {R : Type} [Ring R]
    (C : OMA.S_arxiv_2403_10727.CompleteProjectiveResolution R) (m : ℤ) :
    ShortComplex (ModuleCat.{0} R) :=
  letI := C.addCommGroup
  letI := C.module
  { X₁ := ModuleCat.of R (LinearMap.ker (C.d (m + 1)))
    X₂ := ModuleCat.of R (C.P ((m + 1) + 1))
    X₃ := ModuleCat.of R (LinearMap.ker (C.d m))
    f := ModuleCat.ofHom (LinearMap.ker (C.d (m + 1))).subtype
    g := ModuleCat.ofHom ((C.d (m + 1)).codRestrict (LinearMap.ker (C.d m)) (fun x => by
      rw [C.exact m]
      exact LinearMap.mem_range_self _ x))
    zero := by
      ext x
      exact LinearMap.mem_ker.mp x.2 }

private lemma resolutionShortComplex_shortExact {R : Type} [Ring R]
    (C : OMA.S_arxiv_2403_10727.CompleteProjectiveResolution R) (m : ℤ) :
    (resolutionShortComplex C m).ShortExact := by
  let _ := C.addCommGroup
  let _ := C.module
  refine ModuleCat.shortComplex_shortExact (resolutionShortComplex C m) ?_ ?_ ?_
  · intro x
    simp only [resolutionShortComplex, ModuleCat.hom_ofHom]
    constructor
    · intro hx
      have hx' : C.d (m + 1) x = 0 := congrArg Subtype.val hx
      exact ⟨⟨x, hx'⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp y.2)
  · exact Subtype.coe_injective
  · rintro ⟨y, hy⟩
    rw [C.exact m] at hy
    rcases hy with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

private lemma hasProjectiveDimensionLE_ker_succ {R : Type} [Ring R]
    (C : OMA.S_arxiv_2403_10727.CompleteProjectiveResolution R) (m : ℤ) (k : ℕ)
    (h : HasProjectiveDimensionLE
      (ModuleCat.of R (letI := C.addCommGroup; letI := C.module; LinearMap.ker (C.d m))) (k + 1)) :
    HasProjectiveDimensionLE
      (ModuleCat.of R (letI := C.addCommGroup; letI := C.module; LinearMap.ker (C.d (m + 1)))) k := by
  let _ := C.addCommGroup
  let _ := C.module
  let _ := C.projective
  have hS := resolutionShortComplex_shortExact C m
  have hX₂ : Projective (resolutionShortComplex C m).X₂ :=
    (IsProjective.iff_projective (C.P ((m + 1) + 1))).mp inferInstance
  exact (hS.hasProjectiveDimensionLT_X₃_iff k hX₂).mp h

private lemma projective_ker_of_projective_ker_succ {R : Type} [Ring R]
    (C : OMA.S_arxiv_2403_10727.CompleteProjectiveResolution R) (m : ℤ)
    (hQ : Module.Projective R (letI := C.addCommGroup; letI := C.module; LinearMap.ker (C.d (m + 1)))) :
    Module.Projective R (letI := C.addCommGroup; letI := C.module; LinearMap.ker (C.d m)) := by
  let _ := C.addCommGroup
  let _ := C.module
  let _ := C.projective
  let Q := LinearMap.ker (C.d (m + 1))
  let K := LinearMap.ker (C.d m)
  let π₁ : C.P (((m + 1) + 1) + 1) →ₗ[R] Q :=
    (C.d ((m + 1) + 1)).codRestrict Q (fun x => by
      dsimp only [Q]
      rw [C.exact (m + 1)]
      exact LinearMap.mem_range_self _ x)
  have hπ₁_comp : π₁.comp (C.d (((m + 1) + 1) + 1)) = 0 := by
    ext x
    change C.d ((m + 1) + 1) (C.d (((m + 1) + 1) + 1) x) = 0
    have hx : C.d (((m + 1) + 1) + 1) x ∈ LinearMap.ker (C.d ((m + 1) + 1)) := by
      rw [C.exact ((m + 1) + 1)]
      exact LinearMap.mem_range_self _ x
    exact hx
  obtain ⟨r, hr⟩ := C.hom_exact Q ((m + 1) + 1) π₁ hπ₁_comp
  have hr_sect : ∀ y : Q, r y.1 = y := by
    intro y
    have hy : y.1 ∈ LinearMap.range (C.d ((m + 1) + 1)) := by
      rw [← C.exact (m + 1)]
      exact y.2
    rcases hy with ⟨z, hz⟩
    have hrz : r (C.d ((m + 1) + 1) z) = π₁ z := LinearMap.congr_fun hr z
    rw [hz] at hrz
    rw [hrz]
    exact Subtype.ext hz
  let π₀ : C.P ((m + 1) + 1) →ₗ[R] K :=
    (C.d (m + 1)).codRestrict K (fun x => by
      dsimp only [K]
      rw [C.exact m]
      exact LinearMap.mem_range_self _ x)
  have hπ₀_surj : Function.Surjective π₀ := by
    rintro ⟨y, hy⟩
    change y ∈ LinearMap.ker (C.d m) at hy
    rw [C.exact m] at hy
    rcases hy with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let p : C.P ((m + 1) + 1) →ₗ[R] C.P ((m + 1) + 1) :=
    LinearMap.id - Q.subtype.comp r
  have hp_ker : LinearMap.ker π₀ ≤ LinearMap.ker p := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hx' : x ∈ Q := congrArg Subtype.val hx
    have hrx : r x = ⟨x, hx'⟩ := hr_sect ⟨x, hx'⟩
    simp [p, hrx]
  let s : K →ₗ[R] C.P ((m + 1) + 1) :=
    ((LinearMap.ker π₀).liftQ p hp_ker).comp (π₀.quotKerEquivOfSurjective hπ₀_surj).symm.toLinearMap
  have hs_split : π₀.comp s = LinearMap.id := by
    ext ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hπ₀_surj ⟨y, hy⟩
    have hq : (π₀.quotKerEquivOfSurjective hπ₀_surj).symm ⟨y, hy⟩ = Submodule.Quotient.mk x := by
      apply (π₀.quotKerEquivOfSurjective hπ₀_surj).injective
      simp [hx]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, s, LinearEquiv.coe_coe]
    rw [hq]
    simp only [Submodule.liftQ_apply, p, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.coe_subtype, map_sub]
    have hsub : π₀ (r x).1 = 0 := Subtype.ext (r x).2
    rw [hsub, sub_zero, hx]
  exact (Module.Projective.iff_split_of_projective π₀ hπ₀_surj).mpr ⟨s, hs_split⟩

private lemma projective_ker_of_hasProjectiveDimensionLE {R : Type} [Ring R]
    (C : OMA.S_arxiv_2403_10727.CompleteProjectiveResolution R) :
    ∀ (n : ℕ) (m : ℤ),
      HasProjectiveDimensionLE
        (ModuleCat.of R (letI := C.addCommGroup; letI := C.module; LinearMap.ker (C.d m))) n →
      Module.Projective R (letI := C.addCommGroup; letI := C.module; LinearMap.ker (C.d m))
  | 0, m, h => by
    let _ := C.addCommGroup
    let _ := C.module
    have hcat : Projective (ModuleCat.of R (LinearMap.ker (C.d m))) :=
      (projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of R (LinearMap.ker (C.d m)))).mpr h
    exact (IsProjective.iff_projective (LinearMap.ker (C.d m))).mpr hcat
  | n + 1, m, h => by
    let _ := C.addCommGroup
    let _ := C.module
    have h1 := hasProjectiveDimensionLE_ker_succ C m n h
    have hproj := projective_ker_of_hasProjectiveDimensionLE C n (m + 1) h1
    exact projective_ker_of_projective_ker_succ C m hproj

end OMA.P_arxiv_2403_10727_R1_H1

theorem OMA.solution : OMA.R_arxiv_2403_10727_R1.H1 := by
  intro R _ G _ _ hG ⟨n, hn⟩
  rcases hG with ⟨C, ⟨e⟩⟩
  let _ := C.addCommGroup
  let _ := C.module
  have hK0 : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker (C.d 0))) n :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := ModuleCat.of R G)
      (N := ModuleCat.of R (LinearMap.ker (C.d 0))) e n
  have hproj : Module.Projective R (LinearMap.ker (C.d 0)) :=
    OMA.P_arxiv_2403_10727_R1_H1.projective_ker_of_hasProjectiveDimensionLE C n 0 hK0
  exact Module.Projective.of_equiv' e.symm
