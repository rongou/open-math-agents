import OMAStatements.S_mo_13136
import Mathlib

namespace W268C
open CategoryTheory Opposite AlgebraicGeometry OMA.S_mo_13136

abbrev k0 : CommRingCat.{0} := CommRingCat.of ℚ

noncomputable abbrev OpF : Presheaf k0 where
  obj X := X.unop.left.Opens
  map g := TypeCat.ofHom (fun W => g.unop.left ⁻¹ᵁ W)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun W => ?_
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun W => ?_
    rfl

lemma OpF_map {X Y : (OverField k0)ᵒᵖ} (g : X ⟶ Y) (W : X.unop.left.Opens) :
    OpF.map g W = g.unop.left ⁻¹ᵁ W := rfl

def U0 : Subfunctor OpF where
  obj X := {W : X.unop.left.Opens | W = ⊤}
  map g W hW := by
    change g.unop.left ⁻¹ᵁ (W : _) = ⊤
    change (W : _) = ⊤ at hW
    rw [hW]
    rfl

lemma U0_open : IsOpenSubfunctor U0 := by
  intro X W
  change X.left.Opens at W
  refine ⟨Over.mk (W.ι ≫ X.hom), Over.homMk W.ι rfl, show IsOpenImmersion W.ι from inferInstance, ?_⟩
  intro Y g
  constructor
  · intro h
    have h' : g.left ⁻¹ᵁ W = ⊤ := h
    have hr : Set.range g.left ⊆ Set.range W.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι W]
      have : y ∈ g.left ⁻¹ᵁ W := by rw [h']; trivial
      exact this
    refine ⟨Over.homMk (IsOpenImmersion.lift W.ι g.left hr) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w g]
    · ext1
      simp
  · rintro ⟨h, rfl⟩
    show (h ≫ Over.homMk W.ι rfl).left ⁻¹ᵁ W = ⊤
    rw [Over.comp_left, Scheme.Hom.comp_preimage]
    simp

end W268C

namespace W268C
open CategoryTheory Opposite AlgebraicGeometry OMA.S_mo_13136 Polynomial

noncomputable abbrev RX : CommRingCat.{0} := CommRingCat.of ℚ[X]

noncomputable abbrev A1 : OverField k0 := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])))

noncomputable abbrev Pt : OverField k0 := Over.mk (𝟙 (Spec k0))

noncomputable abbrev TnR (n : ℕ) : CommRingCat.{0} := CommRingCat.of (ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ n})

noncomputable abbrev Tn (n : ℕ) : OverField k0 :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ n}))))

noncomputable def qn (n : ℕ) : RX ⟶ TnR n := CommRingCat.ofHom (Ideal.Quotient.mk _)

noncomputable def gn (n : ℕ) : Tn n ⟶ A1 := Over.homMk (Spec.map (qn n)) (by
  simp only [Over.mk_hom]
  rw [← Spec.map_comp]
  rfl)

noncomputable def sn (n : ℕ) : Tn n ⟶ Pt := Over.homMk (Tn n).hom (by simp)

noncomputable def ev : RX ⟶ k0 := CommRingCat.ofHom (Polynomial.aeval (1 : ℚ)).toRingHom

noncomputable def g1 : Pt ⟶ A1 := Over.homMk (Spec.map ev) (by
  simp only [Over.mk_hom]
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp [ev])

lemma Opens_bot_ne_top : (⊥ : (Spec k0).Opens) ≠ ⊤ := by
  intro h
  obtain ⟨x⟩ : Nonempty (Spec k0) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  have hx : x ∈ (⊤ : (Spec k0).Opens) := trivial
  rw [← h] at hx
  simp at hx

lemma eq_zero_of_dvd (f : ℚ[X]) (h : ∀ n : ℕ, (X : ℚ[X]) ^ n ∣ f) : f = 0 := by
  by_contra hf
  have := Polynomial.natDegree_le_of_dvd (h (f.natDegree + 1)) hf
  rw [Polynomial.natDegree_X_pow] at this
  omega

theorem disproof : ¬ (type_of% @OMA.S_mo_13136.main) := by
  intro H
  obtain ⟨Z, hZ, hfield⟩ := H k0 (Field.toIsField ℚ) OpF U0 U0_open
  have hP : ∀ W : (Spec k0).Opens, W ∈ Z.obj (op Pt) ↔ W ≠ ⊤ := fun W =>
    (hfield k0 (Field.toIsField ℚ) (𝟙 _) W).trans (by simp [U0])
  let a : OpF.obj (op A1) := PrimeSpectrum.basicOpen (X : ℚ[X])
  obtain ⟨V, i, hi, hrep⟩ := hZ A1 a
  have hinj : Function.Injective i.left.appTop := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hdvd : ∀ n : ℕ, (X : ℚ[X]) ^ n ∣ (Scheme.ΓSpecIso RX).hom f := by
      intro n
      have hmem : OpF.map (gn n).op a ∈ Z.obj (op (Tn n)) := by
        have e : OpF.map (gn n).op a = OpF.map (sn n).op ⊥ := by
          rw [OpF_map, OpF_map]
          show PrimeSpectrum.basicOpen (qn n X) = _
          rw [(PrimeSpectrum.basicOpen_eq_bot_iff _).2]
          · ext x
            simp only [Scheme.Hom.preimage_bot]
            exact Iff.rfl
          · refine ⟨n, ?_⟩
            rw [← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        rw [e]
        exact Z.map (sn n).op ((hP ⊥).2 Opens_bot_ne_top)
      obtain ⟨h, hh⟩ := (hrep (Tn n) (gn n)).1 hmem
      have e1 : (gn n).left.appTop f = 0 := by
        rw [← hh, Over.comp_left, Scheme.Hom.comp_appTop]
        simp [hf]
      have e2 := congrArg (fun r => (Scheme.ΓSpecIso (TnR n)).hom r) e1
      simp only [map_zero] at e2
      have e3 : (Scheme.ΓSpecIso (TnR n)).hom ((gn n).left.appTop f) =
          qn n ((Scheme.ΓSpecIso RX).hom f) := by
        have := Scheme.ΓSpecIso_naturality (qn n)
        exact congrArg (fun φ => φ f) (congrArg CommRingCat.Hom.hom this)
      rw [e3] at e2
      exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 e2)
    have := eq_zero_of_dvd _ hdvd
    have e4 := congrArg (fun r => (Scheme.ΓSpecIso RX).inv r) this
    simpa using e4
  have : IsClosedImmersion i.left := hi
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec RX))
  have := IsClosedImmersion.isIso_of_injective_of_isAffine hinj
  have h1 : OpF.map g1.op a = ⊤ := by
    rw [OpF_map]
    show PrimeSpectrum.basicOpen (ev X) = ⊤
    simp [ev]
  have h1Z : OpF.map g1.op a ∉ Z.obj (op Pt) := by
    rw [hP, h1]; simp
  apply h1Z
  rw [hrep]
  refine ⟨g1 ≫ Over.homMk (inv i.left) ?_, ?_⟩
  · rw [IsIso.inv_comp_eq, Over.w i]
  · ext1
    simp

end W268C

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13136.main) := W268C.disproof
