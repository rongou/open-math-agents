import OMAStatements.S_mo_416063

open CategoryTheory CategoryTheory.Abelian
open DihedralGroup
open scoped LaurentPolynomial Polynomial

noncomputable section

namespace DihedralSelfExt

abbrev q0 := DihedralGroup 0

def q1 : q0 →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => Multiplicative.ofAdd 0
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> try rfl
    change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 + 1 : ZMod 2)
    decide

abbrev q2 := q1.ker

instance : q2.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_ker]
  exact Nat.card_pos.ne'

def q3 : Multiplicative ℤ ≃* q2 where
  toFun i := ⟨r i.toAdd, rfl⟩
  invFun i := match i.val with
    | .r k => Multiplicative.ofAdd k
    | .sr _ => 1
  left_inv i := rfl
  right_inv := by
    rintro ⟨i | i, hi⟩
    · rfl
    · change Multiplicative.ofAdd (1 : ZMod 2) = 1 at hi
      exact False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hi)
  map_mul' i j := by
    apply Subtype.ext
    exact (r_mul_r (n := 0) (show ZMod 0 from i.toAdd) (show ZMod 0 from j.toAdd)).symm

abbrev q4 (K : Type) [Group K] := Rep.trivial ℚ K ℚ

abbrev q5 := MonoidAlgebra ℚ q2
abbrev q6 := MonoidAlgebra ℚ q0

def q7 : q5 ≃+* ℚ[T;T⁻¹] :=
  (MonoidAlgebra.mapDomainRingEquiv ℚ q3.symm).trans
    (AddMonoidAlgebra.toMultiplicative ℚ ℤ).symm

theorem q8 : IsNoetherianRing q5 := by
  haveI : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℚ[X])) _ inferInstance
  exact isNoetherianRing_of_ringEquiv _ q7.symm

def q9 : q5 →+* q6 := MonoidAlgebra.mapDomainRingHom ℚ q2.subtype

theorem q10 : IsNoetherianRing q6 := by
  classical
  letI : Module q5 q6 := Module.compHom q6 q9
  letI : IsScalarTower q5 q6 q6 := ⟨fun a b c => mul_assoc (q9 a) b c⟩
  letI : IsNoetherianRing q5 := q8
  suffices Module.Finite q5 q6 by exact IsNoetherianRing.of_finite q5 q6
  let s : q6 := MonoidAlgebra.single (sr 0) 1
  let P := Submodule.span q5 ({1, s} : Set q6)
  refine Module.Finite.of_fg_top ⟨({1, s} : Finset q6), ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  change P = ⊤
  suffices h : ∀ b : q6, b ∈ P by exact top_unique (fun b _ => h b)
  intro b
  induction b using MonoidAlgebra.induction_on with
  | add x y hx hy => exact P.add_mem hx hy
  | smul q b hb =>
    have hh := P.smul_mem (MonoidAlgebra.single (1 : q2) q : q5) hb
    change q9 (MonoidAlgebra.single 1 q) * b ∈ P at hh
    have hs : q9 (MonoidAlgebra.single (1 : q2) q) * b = q • b := by
      ext g
      simp [q9]
    rwa [hs] at hh
  | of g =>
    cases g with
    | r i =>
      let h : q2 := ⟨r i, rfl⟩
      have hm : (1 : q6) ∈ P := Submodule.subset_span (by simp)
      have hp := P.smul_mem (MonoidAlgebra.single h 1 : q5) hm
      change q9 (MonoidAlgebra.single h 1) * 1 ∈ P at hp
      simpa [q9, h, MonoidAlgebra.of] using hp
    | sr i =>
      let h : q2 := ⟨r (-i), rfl⟩
      have hm : s ∈ P := Submodule.subset_span (by simp)
      have hp := P.smul_mem (MonoidAlgebra.single h 1 : q5) hm
      change q9 (MonoidAlgebra.single h 1) * s ∈ P at hp
      simpa [q9, h, s, MonoidAlgebra.of, MonoidAlgebra.single_mul_single] using hp

def q11 (K : Type) [Monoid K] : MonoidAlgebra ℚ K →+* ℚ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℚ) (1 : K →* ℚ) (fun _ _ => Commute.all _ _)

@[simp] theorem augmentation_single (K : Type) [Monoid K] (g : K) (q : ℚ) :
    q11 K (MonoidAlgebra.single g q) = q := by
  simp [q11]

abbrev q12 (K : Type) [Monoid K] : ModuleCat (MonoidAlgebra ℚ K) :=
  (ModuleCat.restrictScalars (q11 K)).obj (ModuleCat.of ℚ ℚ)

abbrev q13 := ℚ[T;T⁻¹]
abbrev q14 : q13 →+* ℚ := LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)

theorem q15 : q14.comp q7.toRingHom = q11 q2 := by
  have hs (g : Multiplicative ℤ) (q : ℚ) :
      (AddMonoidAlgebra.toMultiplicative ℚ ℤ).symm (MonoidAlgebra.single g q) =
        AddMonoidAlgebra.single g.toAdd q := by
    apply (AddMonoidAlgebra.toMultiplicative ℚ ℤ).injective
    rw [RingEquiv.apply_symm_apply, AddMonoidAlgebra.toMultiplicative_single]
    rfl
  apply MonoidAlgebra.ringHom_ext <;> intro a <;>
    simp [q7, hs, LaurentPolynomial.single_eq_C_mul_T]

theorem q16 (f : q13) (hf : q14 f = 0) :
    ∃ q : q13, q * (LaurentPolynomial.T 1 - 1) = f := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hp0 : p.eval 1 = 0 := by
    have e := congrArg q14 hp
    simpa [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      LaurentPolynomial.eval₂_T, hf] using e
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
  refine ⟨q.toLaurent * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
  calc
    _ = p.toLaurent * LaurentPolynomial.T (-(n : ℤ)) := by
      rw [hq, map_mul, map_sub, Polynomial.toLaurent_C, map_one]
      have hx : (Polynomial.X : ℚ[X]).toLaurent = LaurentPolynomial.T 1 := by
        simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using
          (LaurentPolynomial.algebraMap_X_pow (R := ℚ) 1)
      rw [hx]
      ring
    _ = f := by rw [hp, LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

abbrev q17 := ModuleCat.of q5 q5

def q18 : q5 :=
  q7.symm (LaurentPolynomial.T 1 - 1)

def q19 : q17 ⟶ q17 :=
  ModuleCat.ofHom (LinearMap.mulRight q5 q18)

def q20 : q17 ⟶ q12 q2 :=
  ModuleCat.ofHom (X := q17) (Y := q12 q2)
    { toFun := q11 q2
      map_add' := map_add _
      map_smul' := fun a b => by
        change q11 q2 (a * b) = q11 q2 a * q11 q2 b
        exact map_mul _ _ _ }

theorem q21 : q11 q2 q18 = 0 := by
  rw [← q15, RingHom.comp_apply]
  change q14 (q7 (q7.symm _)) = 0
  rw [q7.apply_symm_apply]
  simp [LaurentPolynomial.eval₂_T]

abbrev q22 : ShortComplex (ModuleCat q5) :=
  ShortComplex.mk q19 q20 (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change q11 q2 (a * q18) = 0
    simp [q21])

theorem q23 : q22.ShortExact := by
  refine
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_
      mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
      epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · intro a
    change q11 q2 a = 0 ↔ ∃ q : q5, q * q18 = a
    constructor
    · intro ha
      have he : q14 (q7 a) = 0 := by
        change (q14.comp q7.toRingHom) a = 0
        rwa [q15]
      obtain ⟨q, hq⟩ := q16 _ he
      refine ⟨q7.symm q, q7.injective ?_⟩
      simpa only [map_mul, q18, RingEquiv.apply_symm_apply] using hq
    · rintro ⟨q, rfl⟩
      simp [q21]
  · change Function.Injective (fun a : q5 => a * q18)
    intro a b hab
    apply q7.injective
    have e := congrArg q7 hab
    simp only [map_mul, q18, RingEquiv.apply_symm_apply] at e
    refine mul_right_cancel₀ ?_ e
    intro he
    have hT : (LaurentPolynomial.T 1 : q13) = 1 := sub_eq_zero.mp he
    have h := congrArg (fun p : q13 => p.coeff 1) hT
    change (AddMonoidAlgebra.single 1 1 : q13).coeff 1 =
      (AddMonoidAlgebra.single 0 1 : q13).coeff 1 at h
    change (Finsupp.single (1 : ℤ) (1 : ℚ)) 1 =
      (Finsupp.single (0 : ℤ) (1 : ℚ)) 1 at h
    norm_num [Finsupp.single_apply] at h
  · change Function.Surjective (q11 q2)
    intro q
    exact ⟨MonoidAlgebra.single 1 q, augmentation_single q2 1 q⟩

open Rep

def q24 (K : Type) [Group K] :
    (Rep.toModuleMonoidAlgebra.obj (q4 K)) ≅ q12 K := by
  let T := q4 K
  let e : (Rep.toModuleMonoidAlgebra.obj T : ModuleCat (MonoidAlgebra ℚ K)) ≃ₗ[MonoidAlgebra ℚ K]
      (q12 K) :=
    { toEquiv := T.ρ.asModuleEquiv.toEquiv
      map_add' := T.ρ.asModuleEquiv.map_add
      map_smul' := fun a q => by
        change T.ρ.asModuleEquiv (a • q) = q11 K a * (T.ρ.asModuleEquiv q : ℚ)
        let x : T.ρ.asModule := q
        refine (Representation.asModuleEquiv_map_smul (ρ := T.ρ) a x).trans ?_
        change T.ρ.asAlgebraHom a (T.ρ.asModuleEquiv x) =
          q11 K a * (T.ρ.asModuleEquiv x : ℚ)
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          simp [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, T, q4,
            Rep.trivial, Representation.trivial]
        | add a b ha hb => simp [map_add, LinearMap.add_apply, ha, hb, add_mul]
        | smul r a ha =>
          have hs : r • a = MonoidAlgebra.single 1 r * a := by
            ext g
            simp
          have hsaug : q11 K (r • a) = r * q11 K a := by
            rw [hs, map_mul, augmentation_single]
          simp only [map_smul, LinearMap.smul_apply, ha, hsaug]
          change r * (q11 K a * (show ℚ from T.ρ.asModuleEquiv x)) =
            r * q11 K a * (show ℚ from T.ρ.asModuleEquiv x)
          exact (mul_assoc _ _ _).symm }
  exact e.toModuleIso

def q25 (K : Type) [Group K] :
    Rep.ofModuleMonoidAlgebra.obj (q12 K) ≅ q4 K :=
  (Rep.ofModuleMonoidAlgebra.mapIso (q24 K)).symm ≪≫
    (Rep.unitIso (q4 K)).symm

abbrev q26 := Rep.coind q2.subtype (q4 q2)

theorem q27 (f : q26) (i : ZMod 0) : f.val (r i) = f.val 1 := by
  simpa [q2, q4, Rep.trivial, Representation.trivial] using f.property (⟨r i, rfl⟩ : q2) 1

theorem q28 (f : q26) (i : ZMod 0) : f.val (sr i) = f.val (sr 0) := by
  simpa [q2, q4, Rep.trivial, Representation.trivial] using
    f.property (⟨r (-i), rfl⟩ : q2) (sr 0)

def q29 : q4 q0 ⟶ q26 :=
  Rep.ofHom
    { toFun := fun q => ⟨fun _ => q, fun _ _ => rfl⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      isIntertwining' := fun _ => by ext1; rfl }

def q30 : q26 ⟶ q4 q0 :=
  Rep.ofHom
    { toFun := fun f => (f.val 1 + f.val (sr 0)) / 2
      map_add' := fun f h => by
        change ((f.val 1 + h.val 1) + (f.val (sr 0) + h.val (sr 0))) / 2 =
          (f.val 1 + f.val (sr 0)) / 2 + (h.val 1 + h.val (sr 0)) / 2
        ring
      map_smul' := fun q f => by
        change ((q : ℚ) * f.val 1 + q * f.val (sr 0)) / 2 =
          q * ((f.val 1 + f.val (sr 0)) / 2)
        ring
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro f
        change (f.val (1 * g) + f.val (sr 0 * g)) / 2 = (f.val 1 + f.val (sr 0)) / 2
        rw [one_mul]
        cases g with
        | r i => rw [sr_mul_r, zero_add, q27, q28]
        | sr i => rw [sr_mul_sr, sub_zero, q27, q28, add_comm] }

def q31 : Retract (q4 q0) q26 where
  i := q29
  r := q30
  retract := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro q
    change ((q : ℚ) + q) / 2 = q
    ring

theorem q32 : HasProjectiveDimensionLT (q12 q0) 2 := by
  classical
  let F : ModuleCat q5 ⥤ Rep ℚ q0 :=
    Rep.ofModuleMonoidAlgebra ⋙ Rep.coindFunctor ℚ q2.subtype
  letI : (Rep.coindFunctor ℚ q2.subtype).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (Rep.coindResAdjunction ℚ q2)
  let T := Rep.toModuleMonoidAlgebra (k := ℚ) (G := q0)
  haveI : T.Additive := Functor.additive_of_preserves_binary_products T
  haveI : Mono q22.f := q23.mono_f
  haveI : Epi q22.g := q23.epi_g
  have hPT : Projective ((F ⋙ T).obj q17) :=
    (F ⋙ T).projective_obj_of_projective inferInstance
  have hdT : HasProjectiveDimensionLT ((F ⋙ T).obj (q12 q2)) 2 :=
    (q23.map (F ⋙ T)).hasProjectiveDimensionLT_X₃ 1
      (show HasProjectiveDimensionLT ((F ⋙ T).obj q17) 1 by infer_instance)
      (show HasProjectiveDimensionLT ((F ⋙ T).obj q17) 2 by infer_instance)
  let U := Rep.coindFunctor ℚ q2.subtype ⋙ T
  haveI : HasProjectiveDimensionLT (U.obj (Rep.ofModuleMonoidAlgebra.obj (q12 q2))) 2 := hdT
  haveI : HasProjectiveDimensionLT (T.obj q26) 2 :=
    hasProjectiveDimensionLT_of_iso (U.mapIso (q25 q2)) 2
  let r : Retract (T.obj (q4 q0)) (T.obj q26) :=
    { i := T.map q31.i
      r := T.map q31.r
      retract := by rw [← T.map_comp, q31.retract, T.map_id] }
  haveI := r.hasProjectiveDimensionLT 2
  exact hasProjectiveDimensionLT_of_iso (q24 q0) 2

theorem q33 : ¬ Subsingleton (Ext (q12 q2) (q12 q2) 1) := by
  intro h
  obtain ⟨e, he⟩ :=
    Ext.contravariant_sequence_exact₁ q23 (q12 q2)
      (Ext.mk₀ q20) (by decide : 1 + 0 = 1) (by exact h.elim _ _)
  let g : q17 ⟶ q12 q2 := Ext.homEquiv₀ e
  have hf : q19 ≫ g = q20 := by
    change Ext.comp (Ext.mk₀ q19) e (zero_add 0) = Ext.mk₀ q20 at he
    rw [← Ext.mk₀_homEquiv₀_apply e, Ext.mk₀_comp_mk₀] at he
    exact (Ext.mk₀_bijective _ _).injective he
  have h1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) (1 : q5)
  change (show ℚ from g.hom (1 * q18)) = q11 q2 1 at h1
  rw [one_mul] at h1
  have hz := g.hom.map_smul q18 (1 : q5)
  change (show ℚ from g (q18 * 1)) =
    q11 q2 q18 * (show ℚ from g 1) at hz
  rw [mul_one, q21, zero_mul] at hz
  rw [hz, map_one] at h1
  exact zero_ne_one h1

abbrev q34 := ModuleCat.of q6 q6

def q35 : q34 ⟶ q12 q0 :=
  ModuleCat.ofHom (X := q34) (Y := q12 q0)
    { toFun := q11 q0
      map_add' := map_add _
      map_smul' := fun a b => by
        change q11 q0 (a * b) = q11 q0 a * q11 q0 b
        exact map_mul _ _ _ }

abbrev q36 := q35.hom.ker

def q37 : ModuleCat.of q6 q36 ⟶ q34 := ModuleCat.ofHom q36.subtype

abbrev q38 : ShortComplex (ModuleCat q6) :=
  ShortComplex.mk q37 q35 <| by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun a => a.property

theorem q39 : q38.ShortExact := by
  refine
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_
      mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · intro a
    change q35.hom a = 0 ↔ ∃ q : q36, q.val = a
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨q, rfl⟩; exact q.property⟩
  · intro q
    exact ⟨MonoidAlgebra.single 1 q, augmentation_single q0 1 q⟩

abbrev q40 := MonoidAlgebra.of ℚ q0

theorem q41 (g : q0) : q11 q0 (q40 g) = 1 := by
  simp [MonoidAlgebra.of_apply]

def q42 (g : q0) : q36 :=
  ⟨q40 g - 1, by
    change q11 q0 (q40 g - 1) = 0
    simp⟩

theorem q43 (g h : q0) :
    q42 (g * h) = q40 g • q42 h + q42 g := by
  apply Subtype.ext
  change q40 (g * h) - 1 = q40 g * (q40 h - 1) + (q40 g - 1)
  rw [map_mul, mul_sub, mul_one]
  abel

def q44 (b : q6) : q36 :=
  ⟨b - MonoidAlgebra.single 1 (q11 q0 b), by
    change q11 q0 (b - MonoidAlgebra.single 1 (q11 q0 b)) = 0
    simp⟩

theorem q45 (g : q0) : q44 (q40 g) = q42 g := by
  apply Subtype.ext
  change q40 g - MonoidAlgebra.single 1 (q11 q0 (q40 g)) = q40 g - 1
  rw [q41, MonoidAlgebra.one_def]

theorem q46 (a b : q6) : q44 (a + b) = q44 a + q44 b := by
  apply Subtype.ext
  change a + b - MonoidAlgebra.single 1 (q11 q0 (a + b)) =
    (a - MonoidAlgebra.single 1 (q11 q0 a)) + (b - MonoidAlgebra.single 1 (q11 q0 b))
  rw [map_add, MonoidAlgebra.single_add]
  abel

theorem q47 (q : ℚ) (b : q6) :
    q44 (q • b) = (MonoidAlgebra.single (1 : q0) q : q6) • q44 b := by
  have halg : (algebraMap ℚ q6 q) = MonoidAlgebra.single 1 q := rfl
  have hsm (a : q6) : q • a = MonoidAlgebra.single (1 : q0) q * a := by
    rw [Algebra.smul_def, halg]
  apply Subtype.ext
  change q • b - MonoidAlgebra.single 1 (q11 q0 (q • b)) =
    MonoidAlgebra.single 1 q * (b - MonoidAlgebra.single 1 (q11 q0 b))
  rw [hsm b, map_mul, augmentation_single, mul_sub, MonoidAlgebra.single_mul_single, one_mul]

theorem q48 (f : ModuleCat.of q6 q36 ⟶ q12 q0) : f = 0 := by
  have hm (g h : q0) :
      f (q42 (g * h)) = f (q42 h) + f (q42 g) := by
    rw [q43, map_add, map_smul]
    congr 1
    change q11 q0 (q40 g) * (show ℚ from f (q42 h)) = _
    rw [q41, one_mul]
  have hs (i : ZMod 0) : f (q42 (sr i)) = 0 := by
    have h := hm (sr i) (sr i)
    rw [sr_mul_self] at h
    have h0 : q42 (1 : q0) = 0 := by
      apply Subtype.ext
      change q40 1 - 1 = 0
      rw [map_one, sub_self]
    rw [h0, map_zero] at h
    change (0 : ℚ) = (show ℚ from f (q42 (sr i))) +
      (show ℚ from f (q42 (sr i))) at h
    change (show ℚ from f (q42 (sr i))) = 0
    linarith only [h]
  have hdisp (g : q0) : f (q42 g) = 0 := by
    cases g with
    | sr i => exact hs i
    | r i =>
      have he : sr (0 : ZMod 0) * sr i = r i := by simp
      rw [← he, hm, hs, hs, add_zero]
  have hall (b : q6) : f (q44 b) = 0 := by
    induction b using MonoidAlgebra.induction_on with
    | of g => rw [q45]; exact hdisp g
    | add a b ha hb => rw [q46, map_add, ha, hb, add_zero]
    | smul q b hb => rw [q47, map_smul, hb, smul_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have h : q44 a.val = a := by
    apply Subtype.ext
    have ha : q11 q0 a.val = 0 := a.property
    change a.val - MonoidAlgebra.single 1 (q11 q0 a.val) = a.val
    simp [ha]
  change f a = 0
  simpa only [h] using hall a.val

theorem q49 : Subsingleton (Ext (q12 q0) (q12 q0) 1) := by
  suffices ∀ e : Ext (q12 q0) (q12 q0) 1, e = 0 from
    ⟨fun a b => (this a).trans (this b).symm⟩
  intro e
  haveI : Projective q38.X₂ :=
    show Projective q34 by infer_instance
  obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ q39
    (q12 q0) e ((Ext.subsingleton_of_projective _ _ 0).elim _ _) (show 1 + 0 = 1 by decide)
  have he : Ext.homEquiv₀ v = 0 := q48 _
  rw [← Ext.mk₀_homEquiv₀_apply v, he, Ext.mk₀_zero, Ext.comp_zero] at hv
  exact hv.symm

end DihedralSelfExt

namespace DihedralSelfExt

abbrev q50.{v} := ULift.{v} q0
abbrev q51.{u} := ULift.{u} ℚ

def q52.{v} : q50.{v} →* Multiplicative (ZMod 2) :=
  q1.comp (MulEquiv.ulift : q50.{v} ≃* q0).toMonoidHom

abbrev q53.{v} := q52.{v}.ker

instance liftedSubgroup_index.{v} : q53.{v}.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_ker]
  exact Nat.card_pos.ne'

def q54.{v} : q53.{v} ≃* q2 where
  toFun x := ⟨x.val.down, x.property⟩
  invFun x := ⟨ULift.up x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

abbrev q55.{u, v} := MonoidAlgebra q51.{u} q53.{v}
abbrev q56.{u, v} := MonoidAlgebra q51.{u} q50.{v}

def q57.{u, v} {K : Type} [Monoid K] {q13 : Type v} [Monoid q13] (e : q13 ≃* K) :
    MonoidAlgebra q51.{u} q13 ≃+* MonoidAlgebra ℚ K :=
  (MonoidAlgebra.mapDomainRingEquiv q51.{u} e).trans
    (MonoidAlgebra.mapRingEquiv K ULift.ringEquiv)

@[simp] theorem groupAlgebraEquiv_single.{u, v} {K : Type} [Monoid K] {q13 : Type v} [Monoid q13]
    (e : q13 ≃* K) (g : q13) (q : q51.{u}) :
    q57 e (MonoidAlgebra.single g q) = MonoidAlgebra.single (e g) q.down := by
  simp [q57] <;> rfl

abbrev q58.{u, v} : q55.{u, v} ≃+* q5 :=
  q57 q54

abbrev q59.{u, v} : q56.{u, v} ≃+* q6 :=
  q57 MulEquiv.ulift

abbrev q60.{u, v} : q55.{u, v} →+* q56.{u, v} :=
  MonoidAlgebra.mapDomainRingHom q51.{u} q53.{v}.subtype

theorem q61.{u, v} :
    (q59.{u, v}.toRingHom.comp q60) =
      q9.comp q58.{u, v}.toRingHom := by
  apply MonoidAlgebra.ringHom_ext <;> intro x
  · simp [q9]
  · simp [q9, q54, MulEquiv.ulift] <;> rfl

abbrev q62.{s, t} {R : Type} [Ring R] {S : Type s} [Ring S] (e : S ≃+* R) :
    ModuleCat.{0} R ⥤ ModuleCat.{max s t} S :=
  ModuleCat.uliftFunctor.{max s t, 0} R ⋙ ModuleCat.restrictScalars e.toRingHom

theorem q63.{s, t} {R : Type} [Ring R] {S : Type s} [Ring S]
    (e : S ≃+* R) (M : ModuleCat.{0} R) (i : ℕ) :
    Subsingleton (Ext ((q62.{s, t} e).obj M) ((q62.{s, t} e).obj M) i) ↔
      Subsingleton (Ext M M i) := by
  let F := q62.{s, t} e
  have h : Function.Bijective (F.mapExtAddHom M M i) :=
    Functor.mapExt_bijective_of_preservesProjectiveObjects F M M i
  exact ⟨fun _ => h.injective.subsingleton, fun _ => h.surjective.subsingleton⟩

abbrev q64.{u, v, w} : ModuleCat.{max u v w} q56.{u, v} :=
  (q62.{max u v, w} q59).obj (q12 q0)

abbrev q65.{u, v, w} : ModuleCat.{max u v w} q55.{u, v} :=
  (q62.{max u v, w} q58).obj (q12 q2)

theorem q66.{u, v, w} :
    Module.Finite q56.{u, v} q64.{u, v, w} := by
  let e : q64.{u, v, w} := ULift.up (1 : ℚ)
  refine Module.Finite.of_fg_top ⟨{e}, ?_⟩
  rw [Finset.coe_singleton]
  apply top_unique
  intro q _
  have h1 : e ∈ Submodule.span q56.{u, v} {e} :=
    Submodule.subset_span (Set.mem_singleton e)
  let q₀ : ℚ := (show ULift.{max u v w} ℚ from q).down
  let a := q59.{u, v}.symm (MonoidAlgebra.single (1 : q0) q₀)
  have ha := Submodule.smul_mem _ a h1
  have he : a • e = q := by
    apply ULift.ext
    change q11 q0 (q59 a) * (1 : ℚ) = q₀
    rw [RingEquiv.apply_symm_apply, augmentation_single, mul_one]
  rwa [he] at ha

def q67.{u, v, w} :
    (ModuleCat.restrictScalars q60.{u, v}).obj q64.{u, v, w} ≅
      q65.{u, v, w} := by
  let X := (ModuleCat.restrictScalars q60.{u, v}).obj q64.{u, v, w}
  let Y := q65.{u, v, w}
  let e : X ≃ₗ[q55.{u, v}] Y :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        apply ULift.ext
        let q := (show ULift.{max u v w} ℚ from x).down
        change q11 q0 (q59 (q60 a)) * q =
          q11 q2 (q58 a) * q
        have h₁ := DFunLike.congr_fun q61.{u, v} a
        change q59 (q60 a) = q9 (q58 a) at h₁
        rw [h₁]
        have h₂ : (q11 q0).comp q9 = q11 q2 := by
          apply MonoidAlgebra.ringHom_ext <;> intro g <;> simp [q9]
        exact congrArg (fun y => y * q) (DFunLike.congr_fun h₂ _) }
  exact e.toModuleIso

theorem q68 {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y : C}
    (e : X ≅ Y) (n : ℕ) (h : Subsingleton (Ext X X n)) : Subsingleton (Ext Y Y n) := by
  suffices ∀ x : Ext Y Y n, x = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro x
  let y := (Ext.mk₀ e.hom).comp x (zero_add n)
  have hy : y.comp (Ext.mk₀ e.inv) (add_zero n) = 0 := h.elim _ _
  have hy0 : y = 0 := by
    calc
      y = (y.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) := by
        rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
      _ = 0 := by rw [hy, Ext.zero_comp]
  calc
    x = (Ext.mk₀ e.inv).comp y (zero_add n) := by
      dsimp only [y]
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]
    _ = 0 := by rw [hy0, Ext.comp_zero]

theorem q69 (i : ℕ) (hi : 1 ≤ i) :
    Subsingleton (Ext (q12 q0) (q12 q0) i) := by
  have : HasProjectiveDimensionLT (q12 q0) 2 := q32
  by_cases he : i = 1
  · subst i
    exact q49
  · exact HasProjectiveDimensionLT.subsingleton (q12 q0) 2 i (by omega) (q12 q0)

theorem q70.{u, v, w} : ¬ (type_of% @OMA.S_mo_416063.main.{u, v, w}) := by
  intro h
  have : IsNoetherianRing q6 := q10
  have : IsNoetherianRing q56.{u, v} :=
    isNoetherianRing_of_ringEquiv q6 q59.{u, v}.symm
  have : Module.Finite q56.{u, v} q64.{u, v, w} := q66
  have hv (i : ℕ) (hi : 1 ≤ i) : Subsingleton (Ext q64.{u, v, w} q64.{u, v, w} i) :=
    (q63.{max u v, w} q59 (q12 q0) i).mpr (q69 i hi)
  have he := h q51.{u} q50.{v} q53.{v} q64.{u, v, w} hv 1 (by decide)
  have hh := q68 q67.{u, v, w} 1 he
  exact q33
    ((q63.{max u v, w} q58 (q12 q2) 1).mp hh)

end DihedralSelfExt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416063.main) :=
  DihedralSelfExt.q70
