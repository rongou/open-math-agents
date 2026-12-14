import OMAStatements.S_mo_42895
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Data.ZMod.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Polynomial LaurentPolynomial
open LaurentPolynomial
universe u

/-
Crux: For every commutative ring R, every nonzero c : R with c + c = 0 and
c * c = 0, and all a p q : R[X] with a - X divisible by C c, the Laurent
polynomial q(T⁻¹) differs from a(T)^2 * p(T) + c * a(T). The coefficient
of degree one is zero on the left and c on the right.
-/

namespace ProjectiveReduction

noncomputable section

abbrev sp (A : Type u) [CommRing A] := Spec (CommRingCat.of A)
abbrev sm {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

variable {R : Type u} [CommRing R]

def tUnit (A : Type u) [CommRing A] (n : ℤ) : (LaurentPolynomial A)ˣ :=
  ⟨T n, T (-n), by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩

def twistCoeff (c : R) : R[X] →+* (R[X])[T;T⁻¹] :=
  Polynomial.eval₂RingHom (C.comp Polynomial.C)
    (C Polynomial.X * T 2 + C (Polynomial.C c) * T 1)

def twist (c : R) : (R[X])[T;T⁻¹] →+* (R[X])[T;T⁻¹] :=
  eval₂ (twistCoeff c) (tUnit R[X] (-1))

@[simp] lemma twist_T_pos (c : R) : twist c (T 1) = T (-1) := by
  simpa [twist, tUnit] using eval₂_T_n (twistCoeff c) (tUnit R[X] (-1)) 1

@[simp] lemma twist_T_neg (c : R) : twist c (T (-1)) = T 1 := by
  simpa [twist, tUnit] using eval₂_T_neg_n (twistCoeff c) (tUnit R[X] (-1)) 1

@[simp] lemma twist_C_C (c r : R) : twist c (C (Polynomial.C r)) = C (Polynomial.C r) := by
  simp [twist, twistCoeff]

@[simp] lemma twist_C_X (c : R) : twist c (C Polynomial.X) =
    C Polynomial.X * T 2 + C (Polynomial.C c) * T 1 := by
  simp [twist, twistCoeff]

lemma twist_involutive (c : R) (hc : c + c = 0) : Function.Involutive (twist c) := by
  have ht : twist c (T 2) = T (-2) := by
    rw [show (2 : ℤ) = 1 + 1 by decide, T_add, map_mul, twist_T_pos, ← T_add]
    rfl
  suffices (twist c).comp (twist c) = RingHom.id _ by
    intro z
    exact DFunLike.congr_fun this z
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : (R[X])[X]))
  apply Polynomial.ringHom_ext
  · suffices (((twist c).comp (twist c)).comp C : R[X] →+* _) = C by
      intro p
      simpa only [RingHom.comp_apply, algebraMap_eq_toLaurent, Polynomial.toLaurent_C, RingHom.id_apply]
        using DFunLike.congr_fun this p
    apply Polynomial.ringHom_ext
    · intro r
      simp
    · simp only [RingHom.comp_apply, twist_C_X, map_add, map_mul, ht, twist_T_pos, twist_C_C]
      rw [add_mul, mul_assoc, ← T_add, show (2 : ℤ) + (-2) = 0 by decide,
        T_zero, mul_one, mul_assoc, ← T_add, show (1 : ℤ) + (-2) = -1 by decide,
        add_assoc, ← add_mul, ← map_add, ← map_add, hc, map_zero, map_zero, zero_mul, add_zero]
  · change twist c (twist c (Polynomial.toLaurent Polynomial.X)) = Polynomial.toLaurent Polynomial.X
    simp

def twistEquiv (c : R) (hc : c + c = 0) : (R[X])[T;T⁻¹] ≃+* (R[X])[T;T⁻¹] :=
  { twist c with
    invFun := twist c
    left_inv := twist_involutive c hc
    right_inv := twist_involutive c hc }

lemma coeff_one_obstruction (c : R) (hc : c ≠ 0) (p q : R[X]) :
    invert (Polynomial.toLaurent q) ≠ Polynomial.toLaurent p * T 2 + C c * T 1 := by
  have hnegative (s : R[X]) : (Polynomial.toLaurent s).coeff (-1) = 0 := by
    rw [coeff_toLaurent]
    apply Finsupp.mapDomain_notin_range
    rintro ⟨n, hn⟩
    change (n : ℤ) = -1 at hn
    omega
  have hshift (s : R[X]) : (Polynomial.toLaurent s * T 2).coeff 1 = 0 := by
    -- Multiplication by T² shifts all powers into degrees at least two.
    induction s using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, add_mul, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow, mul_assoc, ← T_add, ← single_eq_C_mul_T]
      exact Finsupp.single_eq_of_ne (by omega)
  intro e
  have he := congrArg (fun f : R[T;T⁻¹] => f.coeff 1) e
  rw [invert_apply, show -(1 : ℤ) = -1 by rfl, hnegative] at he
  change 0 = ((Polynomial.toLaurent p * T 2).coeff 1 + (C c * T 1).coeff 1) at he
  simp only [hshift, zero_add, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at he
  exact hc he.symm

section TwoCharts
variable {W U V : Scheme.{u}} (a : W ⟶ U) (b : W ⟶ V)
variable [IsOpenImmersion a] [IsOpenImmersion b]

private instance spanOpen {i j : WalkingSpan} (f : i ⟶ j) :
    IsOpenImmersion ((span a b).map f) := by
  change WidePushoutShape.Hom i j at f
  cases f with
  | id i =>
    change IsOpenImmersion ((span a b).map (𝟙 i))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  | init i => cases i <;> assumption

abbrev glued := pushout a b

private instance leftOpen : IsOpenImmersion (pushout.inl a b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))

private instance rightOpen : IsOpenImmersion (pushout.inr a b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

lemma charts_surj (p : glued a b) :
    p ∈ Set.range (pushout.inl a b) ∨ p ∈ Set.range (pushout.inr a b) := by
  obtain ⟨i, q, h⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) p
  cases i with
  | none =>
    left
    change W at q
    refine ⟨a q, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact (congrArg (fun f : W ⟶ _ => f q) (colimit.w (span a b) WalkingSpan.Hom.fst)).trans h
  | some i => cases i
              · exact Or.inl ⟨q, h⟩
              · exact Or.inr ⟨q, h⟩

lemma charts_inter (p : U) (q : V) (h : pushout.inl a b p = pushout.inr a b q) :
    ∃ r : W, a r = p ∧ b r = q := by
  obtain ⟨i, fl, fr, r, hl, hr⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (span a b)
      (i := WalkingSpan.left) (j := WalkingSpan.right)).mp h
  change WidePushoutShape.Hom i WalkingSpan.left at fl
  change WidePushoutShape.Hom i WalkingSpan.right at fr
  cases i with
  | none => cases fl; cases fr; exact ⟨r, hl, hr⟩
  | some i =>
    cases i
    · cases fr
    · cases fl

def gluedCover : (glued a b).OpenCover where
  I₀ := WalkingPair
  X := fun i => i.casesOn U V
  f := fun i => i.casesOn (pushout.inl a b) (pushout.inr a b)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun p => ?_, fun i => ?_⟩
    · rcases charts_surj a b p with ⟨q, e⟩ | ⟨q, e⟩
      · exact ⟨.left, q, e⟩
      · exact ⟨.right, q, e⟩
    · cases i <;> infer_instance

lemma charts_pb : IsPullback b a (pushout.inr a b) (pushout.inl a b) := by
  refine IsOpenImmersion.isPullback _ _ _ _ pushout.condition ?_
  ext p
  change (∃ q, pushout.inr a b q = pushout.inl a b p) ↔ ∃ r, a r = p
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨r, hr, _⟩ := charts_inter a b p q h.symm
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    exact ⟨b r, congrArg (fun f : W ⟶ _ => f r) pushout.condition.symm⟩

end TwoCharts

@[simp] lemma sm_comp {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) : sm g ≫ sm f = sm (g.comp f) := by
  rw [← Spec.map_comp]
  rfl

lemma sm_inj {A B : Type u} [CommRing A] [CommRing B]
    {f g : A →+* B} (h : sm f = sm g) : f = g :=
  CommRingCat.hom_ext_iff.mp (Spec.map_injective h)

lemma sm_surj {A B : Type u} [CommRing A] [CommRing B] (f : sp B ⟶ sp A) :
    ∃ g : A →+* B, sm g = f := by
  obtain ⟨g, hg⟩ := Spec.map_surjective f
  exact ⟨g.hom, hg⟩

abbrev leftChart (A : Type u) [CommRing A] : sp A[T;T⁻¹] ⟶ sp A[X] := sm Polynomial.toLaurent
abbrev rightChart (A : Type u) [CommRing A] : sp A[T;T⁻¹] ⟶ sp A[X] :=
  sm (invert.toRingHom.comp Polynomial.toLaurent)

private instance leftChartOpen (A : Type u) [CommRing A] : IsOpenImmersion (leftChart A) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : A[X])

lemma sm_iso {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (sm e.toRingHom) :=
  ⟨sm e.symm.toRingHom, by
    constructor
    · rw [sm_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
      exact Spec.map_id _
    · rw [sm_comp, RingEquiv.symm_toRingHom_comp_toRingHom]
      exact Spec.map_id _⟩

private instance rightChartOpen (A : Type u) [CommRing A] : IsOpenImmersion (rightChart A) := by
  change IsOpenImmersion (sm (invert.toRingHom.comp (Polynomial.toLaurent (R := A))))
  rw [← sm_comp, ← show leftChart A = sm Polynomial.toLaurent from rfl]
  have : IsIso (sm (invert (R := A)).toRingHom) := by
    exact sm_iso (A := A[T;T⁻¹]) (B := A[T;T⁻¹]) (invert (R := A)).toRingEquiv
  infer_instance

abbrev line (A : Type u) [CommRing A] := glued (leftChart A) (rightChart A)
abbrev lineL (A : Type u) [CommRing A] : sp A[X] ⟶ line A := pushout.inl _ _
abbrev lineR (A : Type u) [CommRing A] : sp A[X] ⟶ line A := pushout.inr _ _
abbrev polyBase (A : Type u) [CommRing A] : sp A[X] ⟶ sp A := sm Polynomial.C

lemma line_comm (A : Type u) [CommRing A] : leftChart A ≫ polyBase A = rightChart A ≫ polyBase A := by
  rw [sm_comp, sm_comp]
  congr 1
  ext r
  simp [invert]

def lineBase (A : Type u) [CommRing A] : line A ⟶ sp A := pushout.desc _ _ (line_comm A)

@[simp] lemma lineL_base (A : Type u) [CommRing A] : lineL A ≫ lineBase A = polyBase A :=
  pushout.inl_desc _ _ _

@[simp] lemma lineR_base (A : Type u) [CommRing A] : lineR A ≫ lineBase A = polyBase A :=
  pushout.inr_desc _ _ _

private instance polySmooth (A : Type u) [CommRing A] : Smooth (polyBase A) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  change (algebraMap A A[X]).Smooth
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

private instance lineSmooth (A : Type u) [CommRing A] : Smooth (lineBase A) := by
  let 𝒰 := gluedCover (leftChart A) (rightChart A)
  letI : ∀ i, IsAffine (𝒰.X i) := fun i => by cases i <;> exact inferInstanceAs (IsAffine (sp A[X]))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{u}) 𝒰
  intro i
  cases i
  · change ((lineL A ≫ lineBase A).appTop.hom).Smooth
    rw [lineL_base]
    exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{u})).1 (polySmooth A)
  · change ((lineR A ≫ lineBase A).appTop.hom).Smooth
    rw [lineR_base]
    exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{u})).1 (polySmooth A)

abbrev twistedChart (c : R) : sp (R[X])[T;T⁻¹] ⟶ sp (R[X])[X] :=
  sm ((twist c).comp Polynomial.toLaurent)

private instance twistedChartOpen (c : R) [h : Fact (c + c = 0)] : IsOpenImmersion (twistedChart c) := by
  change IsOpenImmersion (sm ((twist c).comp Polynomial.toLaurent))
  rw [← sm_comp]
  have : IsIso (sm (twist c)) := sm_iso (twistEquiv c h.out)
  infer_instance

section Torsor
variable (c : R) [Fact (c + c = 0)]

abbrev torsor := glued (leftChart R[X]) (twistedChart c)
abbrev torsorL : sp (R[X])[X] ⟶ torsor c := pushout.inl _ _
abbrev torsorR : sp (R[X])[X] ⟶ torsor c := pushout.inr _ _

def torsorBase : torsor c ⟶ sp R :=
  pushout.desc (polyBase R[X] ≫ polyBase R) (polyBase R[X] ≫ polyBase R) (by
    simp only [sm_comp]
    congr 1
    ext r
    simp)

@[simp] lemma torsorL_base : torsorL c ≫ torsorBase c = polyBase R[X] ≫ polyBase R :=
  pushout.inl_desc _ _ _

@[simp] lemma torsorR_base : torsorR c ≫ torsorBase c = polyBase R[X] ≫ polyBase R :=
  pushout.inr_desc _ _ _

private instance torsorSmooth : Smooth (torsorBase c) := by
  let 𝒰 := gluedCover (leftChart R[X]) (twistedChart c)
  letI : ∀ i, IsAffine (𝒰.X i) := fun i => by
    cases i <;> exact inferInstanceAs (IsAffine (sp (R[X])[X]))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{u}) 𝒰
  have hs : Smooth (polyBase R[X] ≫ polyBase R) := AlgebraicGeometry.smooth_comp _ _
  intro i
  cases i
  · change ((torsorL c ≫ torsorBase c).appTop.hom).Smooth
    rw [torsorL_base]
    exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{u})).1 hs
  · change ((torsorR c ≫ torsorBase c).appTop.hom).Smooth
    rw [torsorR_base]
    exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{u})).1 hs

end Torsor

section Reduction
variable {k : Type u} [CommRing k]
variable (ρ : R →+* k)

abbrev polyRed : sp k[X] ⟶ sp R[X] := sm (Polynomial.mapRingHom ρ)

def laurentRed : R[T;T⁻¹] →+* k[T;T⁻¹] := eval₂ (C.comp ρ) (tUnit k 1)

@[simp] lemma laurentRed_T (n : ℤ) : laurentRed ρ (T n) = T n := by
  rw [laurentRed, eval₂_T]
  induction n using Int.negInduction with
  | nat n => simp [tUnit, T_pow]
  | neg n => simp [tUnit, T_pow]

lemma red_left : leftChart k ≫ polyRed ρ = sm (laurentRed ρ) ≫ leftChart R := by
  simp only [sm_comp]
  congr 1
  apply Polynomial.ringHom_ext
  · intro r
    simp [laurentRed, eval₂_C]
  · simp

lemma red_right : rightChart k ≫ polyRed ρ = sm (laurentRed ρ) ≫ rightChart R := by
  simp only [sm_comp]
  congr 1
  apply Polynomial.ringHom_ext
  · intro r
    simp [invert_C, laurentRed, eval₂_C]
  · simp

def redLine : line k ⟶ line R :=
  pushout.desc (polyRed ρ ≫ lineL R) (polyRed ρ ≫ lineR R) (by
    rw [← Category.assoc, red_left, ← Category.assoc, red_right]
    simp only [Category.assoc, pushout.condition])

@[simp] lemma lineL_red : lineL k ≫ redLine ρ = polyRed ρ ≫ lineL R :=
  pushout.inl_desc _ _ _

@[simp] lemma lineR_red : lineR k ≫ redLine ρ = polyRed ρ ≫ lineR R :=
  pushout.inr_desc _ _ _

@[simp] lemma polyRed_base : polyRed ρ ≫ polyBase R = polyBase k ≫ sm ρ := by
  simp only [sm_comp]
  congr 1
  ext r
  simp

lemma redLine_base : redLine ρ ≫ lineBase R = lineBase k ≫ sm ρ := by
  apply pushout.hom_ext
  · change lineL k ≫ _ = lineL k ≫ _
    rw [← Category.assoc, lineL_red, Category.assoc, lineL_base, polyRed_base,
      ← Category.assoc, lineL_base]
  · change lineR k ≫ _ = lineR k ≫ _
    rw [← Category.assoc, lineR_red, Category.assoc, lineR_base, polyRed_base,
      ← Category.assoc, lineR_base]

def zeroChart : (R[X])[X] →+* k[X] :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp ρ) 0) Polynomial.X

def zeroOverlap : (R[X])[T;T⁻¹] →+* k[T;T⁻¹] :=
  eval₂ (C.comp (Polynomial.eval₂RingHom ρ 0)) (tUnit k 1)

@[simp] lemma zeroOverlap_T (n : ℤ) : zeroOverlap ρ (T n) = T n := by
  rw [zeroOverlap, eval₂_T]
  exact (eval₂_T (C.comp ρ) (tUnit k 1) n).symm.trans (laurentRed_T ρ n)

@[simp] lemma zeroOverlap_C_C (r : R) : zeroOverlap ρ (C (Polynomial.C r)) = C (ρ r) := by
  simp [zeroOverlap]

@[simp] lemma zeroOverlap_C_X : zeroOverlap ρ (C Polynomial.X) = 0 := by
  simp [zeroOverlap]

lemma zero_left : leftChart k ≫ sm (zeroChart ρ) = sm (zeroOverlap ρ) ≫ leftChart R[X] := by
  simp only [sm_comp]
  congr 1
  apply Polynomial.ringHom_ext
  · suffices (Polynomial.toLaurent.comp (zeroChart ρ)).comp Polynomial.C =
        ((zeroOverlap ρ).comp Polynomial.toLaurent).comp Polynomial.C by
      exact DFunLike.congr_fun this
    apply Polynomial.ringHom_ext
    · intro r
      simp [zeroChart]
    · simp [zeroChart]
  · simp [zeroChart]

variable (c : R) [Fact (c + c = 0)] (hcρ : ρ c = 0)
include hcρ

lemma zero_right : rightChart k ≫ sm (zeroChart ρ) = sm (zeroOverlap ρ) ≫ twistedChart c := by
  simp only [sm_comp]
  congr 1
  apply Polynomial.ringHom_ext
  · suffices (((invert.toRingHom.comp Polynomial.toLaurent).comp (zeroChart ρ)).comp Polynomial.C) =
        (((zeroOverlap ρ).comp ((twist c).comp Polynomial.toLaurent)).comp Polynomial.C) by
      exact DFunLike.congr_fun this
    apply Polynomial.ringHom_ext
    · intro r
      simp [zeroChart]
    · simp [zeroChart, hcρ]
  · simp [zeroChart]

def zeroLine : line k ⟶ torsor c :=
  pushout.desc (sm (zeroChart ρ) ≫ torsorL c) (sm (zeroChart ρ) ≫ torsorR c) (by
    rw [← Category.assoc, zero_left, ← Category.assoc, zero_right ρ c hcρ]
    simp only [Category.assoc, pushout.condition])

@[simp] lemma lineL_zero :
    lineL k ≫ zeroLine ρ c hcρ = sm (zeroChart ρ) ≫ torsorL c := pushout.inl_desc _ _ _

@[simp] lemma lineR_zero :
    lineR k ≫ zeroLine ρ c hcρ = sm (zeroChart ρ) ≫ torsorR c := pushout.inr_desc _ _ _

omit hcρ in
lemma zeroChart_base : sm (zeroChart ρ) ≫ (polyBase R[X] ≫ polyBase R) =
    polyBase k ≫ sm ρ := by
  simp only [← Category.assoc, sm_comp]
  congr 1
  ext r
  simp [zeroChart]

lemma zeroLine_base : zeroLine ρ c hcρ ≫ torsorBase c = lineBase k ≫ sm ρ := by
  apply pushout.hom_ext
  · change lineL k ≫ _ = lineL k ≫ _
    rw [← Category.assoc, lineL_zero ρ c hcρ, Category.assoc, torsorL_base c, zeroChart_base ρ,
      ← Category.assoc, lineL_base]
  · change lineR k ≫ _ = lineR k ≫ _
    rw [← Category.assoc, lineR_zero ρ c hcρ, Category.assoc, torsorR_base c, zeroChart_base ρ,
      ← Category.assoc, lineR_base]

end Reduction

section BaseChange
variable {k : Type u} [CommRing k] (ρ : R →+* k)

lemma left_range (A : Type u) [CommRing A] :
    Set.range (leftChart A) = (PrimeSpectrum.basicOpen (Polynomial.X : A[X])).carrier := by
  exact PrimeSpectrum.localization_away_comap_range A[T;T⁻¹] Polynomial.X

lemma right_range (A : Type u) [CommRing A] : Set.range (rightChart A) = Set.range (leftChart A) := by
  change Set.range (sm (invert.toRingHom.comp (Polynomial.toLaurent (R := A)))) = _
  rw [← sm_comp, Scheme.Hom.comp_base]
  change Set.range ((leftChart A) ∘ sm (invert (R := A)).toRingHom) = _
  have : IsIso (sm (invert (R := A)).toRingHom) :=
    sm_iso (A := A[T;T⁻¹]) (B := A[T;T⁻¹]) (invert (R := A)).toRingEquiv
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨t, ht⟩ := Scheme.Hom.surjective (sm (invert (R := A)).toRingHom) q
    exact ⟨t, congrArg (leftChart A) ht⟩

lemma red_mem_left (p : sp k[X]) : polyRed ρ p ∈ Set.range (leftChart R) ↔
    p ∈ Set.range (leftChart k) := by
  rw [left_range, left_range]
  change (Polynomial.mapRingHom ρ Polynomial.X ∉ p.asIdeal) ↔ Polynomial.X ∉ p.asIdeal
  simp

lemma red_mem_right (p : sp k[X]) : polyRed ρ p ∈ Set.range (rightChart R) ↔
    p ∈ Set.range (rightChart k) := by
  rw [right_range, right_range, red_mem_left]

lemma red_chart_left : IsPullback (polyRed ρ) (lineL k) (lineL R) (redLine ρ) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (lineL_red ρ)
  ext p
  change (∃ a, lineL R a = redLine ρ p) ↔ ∃ b, lineL k b = p
  constructor
  · rintro ⟨a, ha⟩
    rcases charts_surj (leftChart k) (rightChart k) p with h | ⟨b, rfl⟩
    · exact h
    rw [← Scheme.Hom.comp_apply, lineR_red, Scheme.Hom.comp_apply] at ha
    obtain ⟨t, _, ht⟩ := charts_inter (leftChart R) (rightChart R) a _ ha
    obtain ⟨s, hs⟩ := (red_mem_right ρ b).1 ⟨t, ht⟩
    refine ⟨leftChart k s, ?_⟩
    rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply, hs]
  · rintro ⟨b, rfl⟩
    exact ⟨polyRed ρ b, by rw [← Scheme.Hom.comp_apply, ← lineL_red, Scheme.Hom.comp_apply]⟩

lemma red_chart_right : IsPullback (polyRed ρ) (lineR k) (lineR R) (redLine ρ) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (lineR_red ρ)
  ext p
  change (∃ a, lineR R a = redLine ρ p) ↔ ∃ b, lineR k b = p
  constructor
  · rintro ⟨a, ha⟩
    rcases charts_surj (leftChart k) (rightChart k) p with ⟨b, rfl⟩ | h
    · rw [← Scheme.Hom.comp_apply, lineL_red, Scheme.Hom.comp_apply] at ha
      obtain ⟨t, ht, _⟩ := charts_inter (leftChart R) (rightChart R) _ a ha.symm
      obtain ⟨s, hs⟩ := (red_mem_left ρ b).1 ⟨t, ht⟩
      refine ⟨rightChart k s, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pushout.condition, Scheme.Hom.comp_apply, hs]
    · exact h
  · rintro ⟨b, rfl⟩
    exact ⟨polyRed ρ b, by rw [← Scheme.Hom.comp_apply, ← lineR_red, Scheme.Hom.comp_apply]⟩

lemma poly_red_pb : IsPullback (polyRed ρ) (polyBase k) (polyBase R) (sm ρ) := by
  apply isPullback_SpecMap_of_isPushout
  have w : CommRingCat.ofHom (Polynomial.C (R := R)) ≫
      CommRingCat.ofHom (Polynomial.mapRingHom ρ) =
      CommRingCat.ofHom ρ ≫ CommRingCat.ofHom Polynomial.C := by
    ext r
    simp
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  apply PushoutCocone.isColimitAux'
  intro s
  let F := Polynomial.eval₂RingHom s.inr.hom (s.inl.hom Polynomial.X)
  refine ⟨CommRingCat.ofHom F, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    change F.comp (Polynomial.mapRingHom ρ) = s.inl.hom
    apply Polynomial.ringHom_ext
    · intro r
      simpa [F] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition).symm r
    · simp [F]
  · ext r
    change F (Polynomial.C r) = s.inr.hom r
    simp [F]
  · intro m hm₁ hm₂
    apply CommRingCat.hom_ext
    change m.hom = F
    apply Polynomial.ringHom_ext
    · intro r
      change m.hom (Polynomial.C r) = F (Polynomial.C r)
      have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm₂) r
      change m.hom (Polynomial.C r) = s.inr.hom r at he
      exact he.trans (by simp [F])
    · have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm₁) Polynomial.X
      change m.hom (Polynomial.mapRingHom ρ Polynomial.X) = s.inl.hom Polynomial.X at he
      change m.hom Polynomial.X = F Polynomial.X
      change m.hom ((Polynomial.X : R[X]).map ρ) = s.inl.hom Polynomial.X at he
      rw [Polynomial.map_X] at he
      exact he.trans (by simp [F])

lemma red_line_pb : IsPullback (redLine ρ) (lineBase k) (lineBase R) (sm ρ) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (gluedCover (leftChart R) (rightChart R))
  intro i
  cases i
  · let e := (red_chart_left ρ).flip.isoPullback
    change IsPullback (pullback.snd (redLine ρ) (lineL R))
      (pullback.fst _ _ ≫ lineBase k) (lineL R ≫ lineBase R) (sm ρ)
    rw [lineL_base]
    exact (poly_red_pb ρ).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [e]) (by rw [← Category.assoc, show e.hom ≫ pullback.fst _ _ = lineL k from
        (red_chart_left ρ).flip.isoPullback_hom_fst, lineL_base]; simp) (by simp) (by simp)
  · let e := (red_chart_right ρ).flip.isoPullback
    change IsPullback (pullback.snd (redLine ρ) (lineR R))
      (pullback.fst _ _ ≫ lineBase k) (lineR R ≫ lineBase R) (sm ρ)
    rw [lineR_base]
    exact (poly_red_pb ρ).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [e]) (by rw [← Category.assoc, show e.hom ≫ pullback.fst _ _ = lineR k from
        (red_chart_right ρ).flip.isoPullback_hom_fst, lineR_base]; simp) (by simp) (by simp)

end BaseChange

section Proper
variable {D K : Type u} [CommRing D]

def coord (β : R →+* D) (d : D) : R[X] →+* D := Polynomial.eval₂RingHom β d

@[simp] lemma coord_base (β : R →+* D) (d : D) : sm (coord β d) ≫ polyBase R = sm β := by
  rw [sm_comp]
  congr 1
  ext r
  simp [coord]

lemma coord_ext (φ : R[X] →+* D) : φ = coord (φ.comp Polynomial.C) (φ Polynomial.X) := by
  apply Polynomial.ringHom_ext <;> simp [coord]

lemma coord_map [CommRing K] (β : R →+* D) (d : D) (ι : D →+* K) :
    ι.comp (coord β d) = coord (ι.comp β) (ι d) := by
  apply Polynomial.ringHom_ext <;> simp [coord]

lemma coord_spec_map [CommRing K] (β : R →+* D) (d : D) (ι : D →+* K)
    {X : Scheme.{u}} (i : sp R[X] ⟶ X) :
    sm ι ≫ sm (coord β d) ≫ i = sm (coord (ι.comp β) (ι d)) ≫ i := by
  rw [← Category.assoc, sm_comp, coord_map]

lemma coord_switch (β : R →+* D) (d : Dˣ) :
    sm (coord β d) ≫ lineL R = sm (coord β ↑d⁻¹) ≫ lineR R := by
  let F : R[T;T⁻¹] →+* D := eval₂ β d
  have hl : sm F ≫ leftChart R = sm (coord β d) := by
    rw [sm_comp]
    congr 1
    apply Polynomial.ringHom_ext
    · intro r
      simp [F, coord]
    · simpa [F, coord] using eval₂_T_n β d 1
  have hr : sm F ≫ rightChart R = sm (coord β ↑d⁻¹) := by
    change sm F ≫ sm (invert.toRingHom.comp Polynomial.toLaurent) = _
    rw [sm_comp]
    congr 1
    apply Polynomial.ringHom_ext
    · intro r
      simp [F, coord]
    · simpa [F, coord] using eval₂_T_neg_n β d 1
  rw [← hl, ← hr, Category.assoc, Category.assoc, pushout.condition]

lemma chart_coord [IsLocalRing D] (β : R →+* D) (f : sp D ⟶ line R)
    (hf : f ≫ lineBase R = sm β) :
    (∃ d : D, f = sm (coord β d) ≫ lineL R) ∨
    (∃ d : D, f = sm (coord β d) ≫ lineR R) := by
  have aux (i : sp R[X] ⟶ line R) [IsOpenImmersion i] (hi : i ≫ lineBase R = polyBase R)
      (h : f (IsLocalRing.closedPoint D) ∈ Set.range i) : ∃ d : D, f = sm (coord β d) ≫ i := by
    have hr : Set.range f ⊆ Set.range i := by
      rintro _ ⟨x, rfl⟩
      exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open
        i.isOpenEmbedding.isOpen_range h
    obtain ⟨φ, hφ⟩ := sm_surj (IsOpenImmersion.lift i f hr)
    have fac : sm φ ≫ i = f := by rw [hφ, IsOpenImmersion.lift_fac]
    have hβ : φ.comp Polynomial.C = β := by
      apply sm_inj
      rw [← sm_comp]
      change sm φ ≫ polyBase R = sm β
      rw [← hi, ← Category.assoc, fac, hf]
    exact ⟨φ Polynomial.X, by rw [← hβ, ← coord_ext, fac]⟩
  rcases charts_surj (leftChart R) (rightChart R) (f (IsLocalRing.closedPoint D)) with h | h
  · exact Or.inl (aux (lineL R) (lineL_base R) h)
  · exact Or.inr (aux (lineR R) (lineR_base R) h)

lemma opposite_coords (β : R →+* D) (d e : D)
    (h : sm (coord β d) ≫ lineL R = sm (coord β e) ≫ lineR R) : d * e = 1 := by
  let pb := (charts_pb (leftChart R) (rightChart R)).flip
  obtain ⟨χ, hχ⟩ := sm_surj (pb.lift (sm (coord β d)) (sm (coord β e)) h)
  have hd : χ.comp Polynomial.toLaurent = coord β d := by
    apply sm_inj
    rw [← sm_comp, hχ]
    exact pb.lift_fst _ _ _
  have he : χ.comp (invert.toRingHom.comp Polynomial.toLaurent) = coord β e := by
    apply sm_inj
    rw [← sm_comp, hχ]
    exact pb.lift_snd _ _ _
  have hd' : χ (T 1) = d := by simpa [coord] using DFunLike.congr_fun hd Polynomial.X
  have he' : χ (T (-1)) = e := by simpa [coord] using DFunLike.congr_fun he Polynomial.X
  rw [← hd', ← he', ← map_mul, ← T_add, show (1 : ℤ) + (-1) = 0 by decide, T_zero, map_one]

private instance lineCompact (A : Type u) [CommRing A] : CompactSpace (line A) := by
  constructor
  have h : Set.range (lineL A) ∪ Set.range (lineR A) = Set.univ :=
    Set.eq_univ_of_forall (charts_surj (leftChart A) (rightChart A))
  rw [← h]
  exact (isCompact_range (lineL A).continuous).union (isCompact_range (lineR A).continuous)

lemma line_ranges_inter (A : Type u) [CommRing A] :
    Set.range (lineL A) ∩ Set.range (lineR A) = Set.range (leftChart A ≫ lineL A) := by
  ext p
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨t, ht, _⟩ := charts_inter (leftChart A) (rightChart A) a b hb.symm
    exact ⟨t, congrArg (lineL A) ht⟩
  · rintro ⟨t, rfl⟩
    refine ⟨⟨leftChart A t, rfl⟩, ⟨rightChart A t, ?_⟩⟩
    exact congrArg (fun f : sp A[T;T⁻¹] ⟶ line A => f t) pushout.condition.symm

private instance lineQS (A : Type u) [CommRing A] : QuasiSeparated (lineBase A) := by
  apply (quasiSeparated_iff_quasiSeparatedSpace (lineBase A)).2
  let 𝒰 := gluedCover (leftChart A) (rightChart A)
  apply Scheme.quasiSeparatedSpace_of_isOpenCover (fun i => (𝒰.f i).opensRange)
      𝒰.iSup_opensRange
  · intro i
    cases i
    · exact isAffineOpen_opensRange (lineL A)
    · exact isAffineOpen_opensRange (lineR A)
  · intro i j
    cases i <;> cases j
    · change IsCompact (Set.range (lineL A) ∩ Set.range (lineL A))
      rw [Set.inter_self]
      exact isCompact_range (lineL A).continuous
    · change IsCompact (Set.range (lineL A) ∩ Set.range (lineR A))
      rw [line_ranges_inter]
      exact isCompact_range (leftChart A ≫ lineL A).continuous
    · change IsCompact (Set.range (lineR A) ∩ Set.range (lineL A))
      rw [Set.inter_comm, line_ranges_inter]
      exact isCompact_range (leftChart A ≫ lineL A).continuous
    · change IsCompact (Set.range (lineR A) ∩ Set.range (lineR A))
      rw [Set.inter_self]
      exact isCompact_range (lineR A).continuous

lemma line_val_exists (A : Type u) [CommRing A] : ValuativeCriterion.Existence (lineBase A) := by
  intro S
  obtain ⟨β, hβ⟩ := sm_surj S.i₂
  let ι := algebraMap S.R S.K
  have w : S.i₁ ≫ lineBase A = sm (ι.comp β) := by
    rw [← sm_comp, hβ]
    exact S.commSq.w
  have mem (d : S.K) : (∃ t, ι t = d) ∨ (∃ t, ι t = d⁻¹) := by
    change (∃ t, algebraMap S.R S.K t = d) ∨ (∃ t, algebraMap S.R S.K t = d⁻¹)
    rw [← ValuationRing.mem_integer_iff S.R S.K d,
        ← ValuationRing.mem_integer_iff S.R S.K d⁻¹]
    simpa only [Valuation.mem_integer_iff] using
      (ValuationRing.valuation S.R S.K).val_le_one_or_val_inv_le_one d
  have aux (d : S.K) (hd : ¬ ∃ t, ι t = d) : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0, map_zero ι⟩
  rcases chart_coord (ι.comp β) S.i₁ w with ⟨d, hd⟩ | ⟨d, hd⟩
  · by_cases h : ∃ t, ι t = d
    · obtain ⟨t, ht⟩ := h
      refine ⟨⟨sm (coord β t) ≫ lineL A, ?_, ?_⟩⟩
      · rw [coord_spec_map β t ι (lineL A), ht, ← hd]
      · rw [Category.assoc, lineL_base, coord_base, hβ]
    · obtain ⟨t, ht⟩ := (mem d).resolve_left h
      refine ⟨⟨sm (coord β t) ≫ lineR A, ?_, ?_⟩⟩
      · rw [coord_spec_map β t ι (lineR A), ht, hd]
        exact (coord_switch (ι.comp β) (Units.mk0 d (aux d h))).symm
      · rw [Category.assoc, lineR_base, coord_base, hβ]
  · by_cases h : ∃ t, ι t = d
    · obtain ⟨t, ht⟩ := h
      refine ⟨⟨sm (coord β t) ≫ lineR A, ?_, ?_⟩⟩
      · rw [coord_spec_map β t ι (lineR A), ht, ← hd]
      · rw [Category.assoc, lineR_base, coord_base, hβ]
    · obtain ⟨t, ht⟩ := (mem d).resolve_left h
      refine ⟨⟨sm (coord β t) ≫ lineL A, ?_, ?_⟩⟩
      · rw [coord_spec_map β t ι (lineL A), ht, hd]
        exact coord_switch (ι.comp β) (Units.mk0 d (aux d h))⁻¹
      · rw [Category.assoc, lineL_base, coord_base, hβ]

lemma line_val_unique (A : Type u) [CommRing A] : ValuativeCriterion.Uniqueness (lineBase A) := by
  intro S
  constructor
  intro g h
  obtain ⟨β, hβ⟩ := sm_surj S.i₂
  let ι := algebraMap S.R S.K
  have hg := g.fac_right.trans hβ.symm
  have hh := h.fac_right.trans hβ.symm
  have w := g.fac_left.trans h.fac_left.symm
  have same (i : sp A[X] ⟶ line A) [Mono i] (d e : S.R)
      (w' : sm (coord (ι.comp β) (ι d)) ≫ i = sm (coord (ι.comp β) (ι e)) ≫ i) : d = e := by
    rw [cancel_mono] at w'
    exact (IsFractionRing.injective S.R S.K) (show ι d = ι e by
      simpa [coord] using DFunLike.congr_fun (sm_inj w') Polynomial.X)
  have cross (d e : S.R)
      (w' : sm (coord (ι.comp β) (ι d)) ≫ lineL A =
        sm (coord (ι.comp β) (ι e)) ≫ lineR A) :
      sm (coord β d) ≫ lineL A = sm (coord β e) ≫ lineR A := by
    have hmul : d * e = 1 := by
      apply IsFractionRing.injective S.R S.K
      simpa only [map_mul, map_one] using opposite_coords (ι.comp β) (ι d) (ι e) w'
    exact coord_switch β ⟨d, e, hmul, by simpa [mul_comm] using hmul⟩
  apply CommSq.LiftStruct.ext
  rcases chart_coord β g.l hg with ⟨d, hd⟩ | ⟨d, hd⟩ <;>
    rcases chart_coord β h.l hh with ⟨e, he⟩ | ⟨e, he⟩ <;>
    rw [hd, he, coord_spec_map β d ι _, coord_spec_map β e ι _] at w <;>
    rw [hd, he]
  · rw [same (lineL A) d e w]
  · exact cross d e w
  · exact (cross e d w.symm).symm
  · rw [same (lineR A) d e w]

private instance lineProper (A : Type u) [CommRing A] : IsProper (lineBase A) := by
  letI : QuasiCompact (lineBase A) :=
    (quasiCompact_iff_compactSpace (lineBase A)).2 (lineCompact A)
  letI : LocallyOfFiniteType (lineBase A) := inferInstance
  exact IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.2
    ⟨line_val_exists A, line_val_unique A⟩)

end Proper

section Obstruction
variable {k : Type u} [CommRing k] (ρ : R →+* k)
variable (c : R) [hc : Fact (c + c = 0)]
variable (hd : ∀ r, ρ r = 0 → c ∣ r)
include hd

lemma poly_kernel_dvd (p : R[X]) (hp : p.map ρ = 0) : Polynomial.C c ∣ p := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro n
  apply hd
  rw [← Polynomial.coeff_map, hp, Polynomial.coeff_zero]

lemma polyRed_surj (hs : Function.Surjective ρ) (hc₂ : c * c = 0) :
    Function.Surjective (polyRed ρ) := by
  rw [← Set.range_eq_univ]
  change Set.range (PrimeSpectrum.comap (Polynomial.mapRingHom ρ)) = Set.univ
  rw [range_comap_of_surjective _ _ (Polynomial.map_surjective ρ hs)]
  apply Set.eq_univ_of_forall
  intro p
  rw [PrimeSpectrum.mem_zeroLocus]
  intro a ha
  change a.map ρ = 0 at ha
  obtain ⟨b, rfl⟩ := poly_kernel_dvd ρ c hd _ ha
  have h : (Polynomial.C c * b) * (Polynomial.C c * b) = 0 := by
    have hC : Polynomial.C c * Polynomial.C c = 0 := by rw [← map_mul, hc₂, map_zero]
    calc
      _ = (Polynomial.C c * Polynomial.C c) * (b * b) := by ring
      _ = 0 := by rw [hC, zero_mul]
  exact (p.isPrime.mem_or_mem (h ▸ p.asIdeal.zero_mem)).elim id id

omit hd in
lemma factor_chart {i : sp R[X] ⟶ line R} {j : sp (R[X])[X] ⟶ torsor c}
    [IsOpenImmersion j] (f : line R ⟶ torsor c) (hs : Function.Surjective (polyRed ρ))
    (h : polyRed ρ ≫ i ≫ f = sm (zeroChart ρ) ≫ j) :
    ∃ φ : (R[X])[X] →+* R[X], sm φ ≫ j = i ≫ f ∧
      (Polynomial.mapRingHom ρ).comp φ = zeroChart ρ := by
  have hr : Set.range (i ≫ f) ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := hs p
    exact ⟨sm (zeroChart ρ) q, (congrArg (fun a : sp k[X] ⟶ torsor c => a q) h).symm⟩
  obtain ⟨φ, hφ⟩ := sm_surj (IsOpenImmersion.lift j (i ≫ f) hr)
  have hcomm : sm φ ≫ j = i ≫ f := by rw [hφ, IsOpenImmersion.lift_fac]
  refine ⟨φ, hcomm, sm_inj ?_⟩
  rw [← sm_comp, ← cancel_mono j, Category.assoc, hcomm, h]

lemma no_lift (hc₀ : c ≠ 0) (hc₂ : c * c = 0) (hs : Function.Surjective ρ)
    (hcρ : ρ c = 0) (f : line R ⟶ torsor c) (hf : f ≫ torsorBase c = lineBase R)
    (hred : redLine ρ ≫ f = zeroLine ρ c hcρ) : False := by
  have hs' := polyRed_surj ρ c hd hs hc₂
  obtain ⟨φ, hφ, hφred⟩ := factor_chart ρ c f hs' (i := lineL R) (j := torsorL c) (by
    rw [← Category.assoc, ← lineL_red, Category.assoc, hred, lineL_zero])
  obtain ⟨ψ, hψ, _⟩ := factor_chart ρ c f hs' (i := lineR R) (j := torsorR c) (by
    rw [← Category.assoc, ← lineR_red, Category.assoc, hred, lineR_zero])
  have hbase : φ.comp (Polynomial.C.comp Polynomial.C) = Polynomial.C := by
    apply sm_inj
    rw [← sm_comp, ← sm_comp, ← torsorL_base c, ← Category.assoc, hφ, Category.assoc,
      hf, lineL_base]
  let a := φ Polynomial.X
  let p := φ (Polynomial.C Polynomial.X)
  let q := ψ (Polynomial.C Polynomial.X)
  have ha : a.map ρ = Polynomial.X := by
    simpa [a, zeroChart] using DFunLike.congr_fun hφred Polynomial.X
  have hac : Polynomial.C c ∣ a - Polynomial.X :=
    poly_kernel_dvd ρ c hd _ (by simp [Polynomial.map_sub, ha])
  obtain ⟨b, hb⟩ := hac
  have ha' : a = Polynomial.X + Polynomial.C c * b := by
    rw [← hb]
    abel
  have hc' : Polynomial.C c + Polynomial.C c = 0 := by rw [← map_add, hc.out, map_zero]
  have hc'' : Polynomial.C c * Polynomial.C c = 0 := by rw [← map_mul, hc₂, map_zero]
  have ha₂ : a ^ 2 = Polynomial.X ^ 2 := by
    rw [ha']
    linear_combination (Polynomial.X * b) * hc' + b ^ 2 * hc''
  have hca : Polynomial.C c * a = Polynomial.C c * Polynomial.X := by
    rw [ha']
    linear_combination b * hc''
  have e : (leftChart R ≫ sm φ) ≫ torsorL c =
      (rightChart R ≫ sm ψ) ≫ torsorR c := by
    simp only [Category.assoc, hφ, hψ, ← pushout.condition_assoc (f := leftChart R)
      (g := rightChart R)]
  let pb := (charts_pb (leftChart R[X]) (twistedChart c)).flip
  obtain ⟨χ, hχ⟩ := sm_surj (pb.lift (leftChart R ≫ sm φ) (rightChart R ≫ sm ψ) e)
  have hχL : χ.comp Polynomial.toLaurent = Polynomial.toLaurent.comp φ := by
    apply sm_inj
    rw [← sm_comp, ← sm_comp, hχ]
    exact pb.lift_fst _ _ _
  have hχR : χ.comp ((twist c).comp Polynomial.toLaurent) =
      (invert.toRingHom.comp Polynomial.toLaurent).comp ψ := by
    apply sm_inj
    calc
      _ = sm χ ≫ twistedChart c := (sm_comp _ _).symm
      _ = rightChart R ≫ sm ψ := by rw [hχ]; exact pb.lift_snd _ _ _
      _ = _ := sm_comp _ _
  have hT : χ (T 1) = Polynomial.toLaurent a := by
    simpa [a] using DFunLike.congr_fun hχL Polynomial.X
  have hP : χ (C Polynomial.X) = Polynomial.toLaurent p := by
    simpa [p] using DFunLike.congr_fun hχL (Polynomial.C Polynomial.X)
  have hC : χ (C (Polynomial.C c)) = C c := by
    have hh := DFunLike.congr_fun hbase c
    change φ (Polynomial.C (Polynomial.C c)) = Polynomial.C c at hh
    simpa [hh] using
      DFunLike.congr_fun hχL (Polynomial.C (Polynomial.C c))
  have hQ := DFunLike.congr_fun hχR (Polynomial.C Polynomial.X)
  simp only [RingHom.comp_apply, Polynomial.toLaurent_C, twist_C_X, map_add, map_mul,
    hP, hC, hT] at hQ
  rw [show (T 2 : (R[X])[T;T⁻¹]) = T 1 ^ 2 by simpa using (T_pow (R := R[X]) 1 2).symm,
    map_pow, hT, ← map_pow, ha₂, Polynomial.toLaurent_X_pow, ← Polynomial.toLaurent_C,
    ← map_mul, hca, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X] at hQ
  exact coeff_one_obstruction c hc₀ p q hQ.symm

end Obstruction

section ExampleRing

abbrev baseRing := ULift.{u} (ZMod 4)

private instance : Fact (1 < 4) := ⟨by decide⟩

lemma modFour_nonunit (x : ZMod 4) (hx : ¬ IsUnit x) : x = 0 ∨ x = 2 := by
  have unit3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  fin_cases x
  · exact Or.inl rfl
  · exact (hx isUnit_one).elim
  · exact Or.inr rfl
  · exact (hx unit3).elim

lemma base_nonunit (x : baseRing.{u}) (hx : ¬ IsUnit x) : x = 0 ∨ x = 2 := by
  let e : baseRing.{u} ≃+* ZMod 4 := ULift.ringEquiv
  have h : ¬ IsUnit (e x) := fun hh => hx (by simpa using hh.map e.symm.toRingHom)
  exact (modFour_nonunit x.down h).imp (ULift.ext _ _) (ULift.ext _ _)

private instance baseLocal : IsLocalRing baseRing.{u} := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rcases base_nonunit a ha with rfl | rfl <;> rcases base_nonunit b hb with rfl | rfl
  · simpa using ha
  · simpa using hb
  · simpa using ha
  · change ¬ IsUnit ((2 : baseRing.{u}) + 2)
    rw [show (2 : baseRing.{u}) + 2 = 0 by decide]
    simp

private instance baseHenselian : HenselianLocalRing baseRing.{u} where
  is_henselian f hf a ha hu :=
    HenselianRing.is_henselian f hf a ha (hu.map (IsLocalRing.residue baseRing.{u}))

end ExampleRing

def twoSummandCover (U V : Scheme.{u}) : (U ⨿ V).OpenCover where
  I₀ := WalkingPair
  X := fun i => i.casesOn U V
  f := fun i => i.casesOn coprod.inl coprod.inr
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun p => ?_, fun i => ?_⟩
    · obtain ⟨w, rfl⟩ := (coprodMk U V).surjective p
      cases w with
      | inl a => exact ⟨.left, a, (coprodMk_inl U V a).symm⟩
      | inr b => exact ⟨.right, b, (coprodMk_inr U V b).symm⟩
    · cases i <;> infer_instance

lemma smooth_desc {U V B : Scheme.{u}} (f : U ⟶ B) (g : V ⟶ B)
    [Smooth f] [Smooth g] : Smooth (coprod.desc f g) := by
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth.{u}) (twoSummandCover U V)
  intro i
  cases i
  · change Smooth (coprod.inl ≫ coprod.desc f g)
    rw [coprod.inl_desc]
    infer_instance
  · change Smooth (coprod.inr ≫ coprod.desc f g)
    rw [coprod.inr_desc]
    infer_instance


end
end ProjectiveReduction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42895.main) := by
  intro main
  open ProjectiveReduction in
  let R := baseRing
  have m := main R
  let c : R := 2
  letI : Fact (c + c = 0) := ⟨by decide⟩
  have hne : c ≠ 0 := by decide
  have hsq : c * c = 0 := by decide
  let ρ := IsLocalRing.residue R
  have hcρ : ρ c = 0 := by
    have hm : ρ c * ρ c = 0 := by rw [← map_mul, hsq, map_zero]
    exact (mul_eq_zero.mp hm).elim id id
  have hd (r : R) (hr : ρ r = 0) : c ∣ r := by
    have hnu : ¬ IsUnit r := fun hu => (hu.map ρ).ne_zero hr
    rcases base_nonunit r hnu with hr' | hr'
    · rw [hr']; exact dvd_zero c
    · exact hr' ▸ dvd_refl c
  let X := line R ⨿ torsor c
  let x : X ⟶ sp R := coprod.desc (lineBase R) (torsorBase c)
  let y : line R ⟶ X := coprod.inl
  let j : torsor c ⟶ X := coprod.inr
  have hy : y ≫ x = lineBase R := coprod.inl_desc _ _
  have hj : j ≫ x = torsorBase c := coprod.inr_desc _ _
  letI : Smooth x := smooth_desc _ _
  letI : Smooth y := by
    letI : IsOpenImmersion y := inferInstanceAs (IsOpenImmersion (coprod.inl : line R ⟶ X))
    infer_instance
  letI : IsProper (y ≫ x) := hy ▸ lineProper R
  have hsurj := m X (line R) x y
  rw [hy] at hsurj
  let pb := red_line_pb ρ
  let s := zeroLine ρ c hcρ
  have hs : (pb.isoPullback.inv ≫ s ≫ j) ≫ x =
      pullback.fst (lineBase R) (sm ρ) ≫ lineBase R := by
    have hsBase : s ≫ torsorBase c = lineBase _ ≫ sm ρ := zeroLine_base ρ c hcρ
    rw [Category.assoc, Category.assoc, hj, hsBase, ← redLine_base,
      ← Category.assoc, pb.isoPullback_inv_fst]
  obtain ⟨f, hf⟩ := hsurj ⟨pb.isoPullback.inv ≫ s ≫ j, hs⟩
  have hred : redLine ρ ≫ f.val = s ≫ j := by
    have he := congrArg Subtype.val hf
    change pullback.fst (lineBase R) (sm ρ) ≫ f.val = pb.isoPullback.inv ≫ s ≫ j at he
    rw [← pb.isoPullback_hom_fst, Category.assoc, he, Iso.hom_inv_id_assoc]
  have hr : Set.range f.val ⊆ Set.range j := by
    have hsur := polyRed_surj ρ c hd IsLocalRing.residue_surjective hsq
    have hl : Function.Surjective (redLine ρ) := by
      intro p
      rcases charts_surj (leftChart R) (rightChart R) p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · obtain ⟨t, rfl⟩ := hsur q
        exact ⟨lineL _ t, congrArg (fun a : sp _ ⟶ line R => a t) (lineL_red ρ)⟩
      · obtain ⟨t, rfl⟩ := hsur q
        exact ⟨lineR _ t, congrArg (fun a : sp _ ⟶ line R => a t) (lineR_red ρ)⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := hl p
    exact ⟨s q, (congrArg (fun a : line _ ⟶ X => a q) hred).symm⟩
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (coprod.inr : torsor c ⟶ X))
  let F := IsOpenImmersion.lift j f.val hr
  have hF : F ≫ j = f.val := IsOpenImmersion.lift_fac j _ hr
  have hbase : F ≫ torsorBase c = lineBase R := by
    rw [← hj, ← Category.assoc, hF]
    exact f.property
  have hF0 : redLine ρ ≫ F = s := by
    rw [← cancel_mono j, Category.assoc, hF, hred]
  exact no_lift ρ c hd hne hsq IsLocalRing.residue_surjective hcρ F hbase hF0
