import OMAStatements.S_mo_330390

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial
universe u
namespace OMA.S_mo_330390

lemma principal_twice {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U)
    (f : X.presheaf.obj (op U)) (g : X.presheaf.obj (op (X.basicOpen f))) :
    ∃ a : X.presheaf.obj (op U), X.basicOpen a = X.basicOpen g := by
  let := X.algebra_section_section_basicOpen f
  let := hU.isLocalization_basicOpen f
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (Submonoid.powers f) g
  refine ⟨a * f, ?_⟩
  rw [X.basicOpen_mul, inf_comm, ← X.basicOpen_res a (homOfLE (X.basicOpen_le f)).op]
  change X.basicOpen (algebraMap _ _ a) = _
  rw [← he]
  have hb := IsLocalization.map_units (X.presheaf.obj (op (X.basicOpen f))) b
  rw [X.basicOpen_mul, X.basicOpen_of_isUnit hb, inf_eq_left.mpr (X.basicOpen_le g)]
lemma principal_common {X : Scheme} {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : U) (hx : (x : X) ∈ V) :
    ∃ a : X.presheaf.obj (op U), ∃ b : X.presheaf.obj (op V),
      (x : X) ∈ X.basicOpen a ∧ X.basicOpen a = X.basicOpen b := by
  obtain ⟨f, hfv, hxf⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hx⟩ x.property
  obtain ⟨b, hbf, hxb⟩ := hV.exists_basicOpen_le (V := X.basicOpen f) ⟨x, hxf⟩ hx
  have he := X.basicOpen_res b (homOfLE hfv).op
  rw [inf_eq_right.mpr hbf] at he
  obtain ⟨a, ha⟩ := principal_twice hU f _
  exact ⟨a, b, (ha.trans he).symm ▸ hxb, ha.trans he⟩
lemma fin_compact_subcover {X : Scheme} {W : X.Opens} (hc : IsCompact (W : Set X))
    {ι : Type*} (U : ι → X.Opens) (h : W ≤ ⨆ i, U i) :
    ∃ (n : ℕ) (v : Fin n → ι), W ≤ ⨆ j, U (v j) := by
  classical
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun i => (U i : Set X)) (fun i => (U i).isOpen)
    (by rw [← Opens.coe_iSup]; exact h)
  let e := Fintype.equivFin (↥s)
  refine ⟨_, fun i => (e.symm i).val, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Opens.mem_iSup.mpr ⟨e ⟨i, hi⟩, by simpa using hxi⟩
lemma cover_at {X : Scheme} {n : ℕ} {U : Fin n → X.Opens} (hU : IsAffineCover X U) (x : X) :
    ∃ i, x ∈ U i := Opens.mem_iSup.mp (hU.1.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial))
lemma criterion_aux (X : Scheme) (k : ℕ) (V : Fin k → X.Opens)
    (hn : IsNoetherian X) (hi : IsIntegral X) (hc : IsAffineCover X V) :
    (∃ m : ℕ, HasIsomorphicAffineCover X m) ↔ SatisfiesPrincipalOpenCriterion X V := by
  classical
  constructor
  · rintro ⟨m, U, hU, hiso⟩
    obtain ⟨i₀, -⟩ := cover_at hU (Classical.choice (inferInstance : Nonempty X))
    refine ⟨X.presheaf.obj (op (U i₀)), fun x => ?_⟩
    obtain ⟨i, hxi⟩ := cover_at hU x
    have h (y : U i) : ∃ v : Fin k, ∃ a : X.presheaf.obj (op (U i)),
        ∃ b : X.presheaf.obj (op (V v)), (y : X) ∈ X.basicOpen a ∧ X.basicOpen a = X.basicOpen b := by
      obtain ⟨v, hv⟩ := cover_at hc y
      obtain ⟨a, b, hy, he⟩ := principal_common (hU.2 i) (hc.2 v) y hv
      exact ⟨v, a, b, hy, he⟩
    choose v a b hy he using h
    obtain ⟨r, w, hw⟩ := fin_compact_subcover (hU.2 i).isCompact (fun y => X.basicOpen (a y))
      (fun y hy' => Opens.mem_iSup.mpr ⟨⟨y, hy'⟩, hy ⟨y, hy'⟩⟩)
    let W := ⨆ j, X.basicOpen (b (w j))
    have hW : W = U i := by
      change (⨆ j, X.basicOpen (b (w j))) = U i
      simp_rw [← he]
      exact le_antisymm (iSup_le fun j => X.basicOpen_le _) hw
    have hiso' : Nonempty (X.presheaf.obj (op (U i)) ≅ X.presheaf.obj (op (U i₀))) := by
      obtain ⟨e⟩ := hiso i i₀
      exact ⟨(U i).topIso.symm ≪≫ Scheme.Γ.mapIso e.symm.op ≪≫ (U i₀).topIso⟩
    have hf : ∃ f : Fin r → X.presheaf.obj (op W),
        Ideal.span (Set.range f) = ⊤ ∧ ∀ j, X.basicOpen (f j) = X.basicOpen (b (w j)) := by
      rw [hW]
      refine ⟨fun j => a (w j), (hU.2 i).self_le_iSup_basicOpen_iff.mp ?_, fun j => he (w j)⟩
      intro y hy'
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hw hy')
      exact Opens.mem_iSup.mpr ⟨⟨a (w j), ⟨j, rfl⟩⟩, hj⟩
    refine ⟨r, v ∘ w, fun j => b (w j), ?_, ?_, hf⟩
    · change x ∈ W
      rwa [hW]
    · change Nonempty (X.presheaf.obj (op W) ≅ _)
      rwa [hW]
  · rintro ⟨R, h⟩
    have h' (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
        Nonempty (X.presheaf.obj (op U) ≅ R) := by
      obtain ⟨r, v, g, hx, hr, f, hf, hf'⟩ := h x
      refine ⟨_, hx, isAffineOpen_of_isAffineOpen_basicOpen _ _ hf ?_, hr⟩
      rintro _ ⟨j, rfl⟩
      rw [hf' j]
      exact (hc.2 (v j)).basicOpen (g j)
    choose U hU hA hR using h'
    have hs : (⊤ : X.Opens) ≤ ⨆ x, U x := fun x _ => Opens.mem_iSup.mpr ⟨x, hU x⟩
    obtain ⟨m, v, hv⟩ := fin_compact_subcover isCompact_univ U hs
    refine ⟨m, U ∘ v, ⟨top_le_iff.mp hv, fun j => hA (v j)⟩, fun i j => ?_⟩
    obtain ⟨e⟩ := hR (v i)
    obtain ⟨f⟩ := hR (v j)
    exact ⟨(hA (v i)).isoSpec ≪≫ Scheme.Spec.mapIso (f ≪≫ e.symm).op ≪≫ (hA (v j)).isoSpec.symm⟩

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev FF := ZMod 3
abbrev KK := ULift.{u} (GaloisField 3 2)
abbrev FT := ULift.{u} FF
abbrev PP := Polynomial KK
abbrev FP := Polynomial FF
noncomputable def pc (i : FF) : KK.{u} := algebraMap FF KK i
noncomputable def PS : Subring PP.{u} :=
  ⨅ i : FF, (RingHom.range (algebraMap FF KK)).comap (Polynomial.evalRingHom (pc i))
abbrev BB := ↥PS.{u}
lemma mem_PS {p : PP.{u}} : p ∈ PS ↔ ∀ i : FF, ∃ a : FF, pc a = p.eval (pc i) := by
  simp [PS, pc, Subring.mem_iInf]
noncomputable def bp : FP →+* BB.{u} :=
  (Polynomial.mapRingHom (algebraMap FF KK)).codRestrict PS (fun p => mem_PS.mpr fun i =>
    ⟨p.eval i, by simp [pc, Polynomial.eval_map]⟩)
noncomputable instance : Algebra FP BB.{u} := bp.toAlgebra
noncomputable instance : Algebra FP PP.{u} := (Polynomial.mapRingHom (algebraMap FF KK)).toAlgebra
lemma finite_PP : Module.Finite FP PP.{u} := by
  constructor
  refine ⟨(Set.finite_range (Polynomial.C : KK.{u} →+* PP.{u})).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply top_unique
  intro p _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact Submodule.add_mem _ (hp (by simp)) (hq (by simp))
  | monomial n k =>
    have hh := (Submodule.span FP (Set.range (Polynomial.C : KK.{u} →+* PP.{u}))).smul_mem
      ((Polynomial.X : FP)^n) (Submodule.subset_span ⟨k, rfl⟩)
    convert hh using 1
    change _ = Polynomial.map (algebraMap FF KK) ((Polynomial.X : FP)^n) * Polynomial.C k
    rw [Polynomial.map_pow, Polynomial.map_X, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
lemma noetherian_BB : IsNoetherianRing BB.{u} := by
  let := finite_PP.{u}
  let f : BB.{u} →ₗ[FP] PP.{u} := { PS.subtype.toAddMonoidHom with map_smul' := fun _ _ => rfl }
  let : IsNoetherian FP BB.{u} := isNoetherian_of_injective f Subtype.val_injective
  exact IsNoetherianRing.of_finite FP BB
noncomputable def bx (i : FF) : BB.{u} := bp (Polynomial.X - C i)
noncomputable def bq (i : FF) : BB.{u} := 1 - bx i ^ 2
noncomputable def bd : BB.{u} := bp (Polynomial.X - Polynomial.X ^ 3)
lemma cube_FF (i : FF) : i ^ 3 = i := by simpa [ZMod.card] using FiniteField.pow_card i
lemma mul_bx_bq (i : FF) : bx.{u} i * bq i = bd := by
  rw [bq, mul_sub, mul_one, ← pow_succ', bx, bd, ← map_pow, ← map_sub]
  congr 1
  rw [sub_pow_char (Polynomial.X : FP) (C i), ← map_pow, cube_FF]
  ring
lemma bd_ne : (bd : PP.{u}) ≠ 0 := by
  intro h
  have he := congrArg (fun p : PP.{u} => p.coeff 1) h
  simp [bd, bp, Polynomial.coeff_X_pow] at he
lemma bd_eval (i : FF) : (bd : PP.{u}).eval (pc i) = 0 := by
  change (Polynomial.map (algebraMap FF KK) (Polynomial.X - Polynomial.X ^ 3)).eval (pc i) = 0
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_pow, pc, ← map_pow, cube_FF, sub_self]
lemma inj_away {R : Type u} [CommRing R] [IsDomain R] {r : R} (hr : r ≠ 0) :
    Function.Injective (algebraMap R (Localization.Away r)) := by
  apply IsLocalization.injective (M := Submonoid.powers r)
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hr)
noncomputable abbrev LL := Localization.Away (bd : PP.{u})
noncomputable abbrev AA : Scheme.{u} := Spec (CommRingCat.of PP.{u})
noncomputable abbrev CC : Scheme.{u} := Spec (CommRingCat.of BB.{u})
noncomputable abbrev DD : Scheme.{u} := Spec (CommRingCat.of LL.{u})
noncomputable def inc : AA.{u} ⟶ CC.{u} := Spec.map (CommRingCat.ofHom PS.subtype)
noncomputable def mA : DD.{u} ⟶ AA.{u} := Spec.map (CommRingCat.ofHom (algebraMap PP LL))
noncomputable def mB : DD.{u} ⟶ CC.{u} := mA ≫ inc
noncomputable instance : Algebra BB.{u} LL.{u} := ((algebraMap PP LL).comp PS.subtype).toAlgebra
instance instBaway : IsLocalization.Away bd.{u} LL.{u} := by
  constructor
  constructor
  · rintro ⟨_, n, rfl⟩
    exact IsLocalization.map_units LL (⟨(bd : PP)^n, n, rfl⟩ : Submonoid.powers (bd : PP.{u}))
  · intro z
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (bd : PP.{u})) z
    have hpd : (bd : PP.{u}) * p ∈ PS := mem_PS.mpr fun i => ⟨0, by
      rw [Polynomial.eval_mul, bd_eval, zero_mul, pc, map_zero]⟩
    refine ⟨(⟨(bd : PP) * p, hpd⟩, ⟨bd ^ (n+1), n+1, rfl⟩), ?_⟩
    change z * (algebraMap PP LL) ((bd : PP) ^ (n+1)) = (algebraMap PP LL) ((bd : PP) * p)
    change z * (algebraMap PP LL) ((bd : PP) ^ n) = (algebraMap PP LL) p at hp
    rw [pow_succ, map_mul, ← mul_assoc, hp, mul_comm, ← map_mul]
  · intro x y h
    have he : (x : PP.{u}) = (y : PP.{u}) := inj_away bd_ne h
    exact ⟨1, by simp [show x = y from Subtype.ext he]⟩
lemma mB_eq : mB.{u} = Spec.map (CommRingCat.ofHom (algebraMap BB LL)) := by
  rw [mB, mA, inc, ← Spec.map_comp]
  rfl
instance : IsOpenImmersion mA.{u} := by unfold mA; infer_instance
instance : IsOpenImmersion mB.{u} := by rw [mB_eq]; exact IsOpenImmersion.of_isLocalization (S := LL) bd
instance span_open {A B D : Scheme} (a : D ⟶ A) (b : D ⟶ B) [ha : IsOpenImmersion a]
    [hb : IsOpenImmersion b] {i j : WalkingSpan} (f : i ⟶ j) : IsOpenImmersion ((span a b).map f) := by
  change WalkingSpan.Hom i j at f
  obtain - | k := f
  · exact inferInstanceAs (IsOpenImmersion (𝟙 ((span a b).obj i)))
  · cases k
    · exact ha
    · exact hb
noncomputable abbrev XX : Scheme.{u} := pushout mA.{u} mB.{u}
noncomputable abbrev jA : AA.{u} ⟶ XX.{u} := pushout.inl mA.{u} mB.{u}
noncomputable abbrev jB : CC.{u} ⟶ XX.{u} := pushout.inr mA.{u} mB.{u}
instance : IsOpenImmersion jA.{u} := inferInstanceAs (IsOpenImmersion (colimit.ι (span mA.{u} mB.{u}) .left))
instance : IsOpenImmersion jB.{u} := inferInstanceAs (IsOpenImmersion (colimit.ι (span mA.{u} mB.{u}) .right))
lemma glued_eq : mA.{u} ≫ jA = mB ≫ jB := pushout.condition (f := mA.{u}) (g := mB.{u})
lemma j_eq (x : AA.{u}) (y : CC.{u}) : jA x = jB y ↔ ∃ z : DD.{u}, mA z = x ∧ mB z = y := by
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (span mA.{u} mB.{u}) (i := .left) (j := .right)
    (xi := x) (xj := y)).trans ?_
  constructor
  · rintro ⟨k, fi, fj, z, h1, h2⟩
    obtain - | k := fi
    · obtain - | - := fj
    · obtain - | - := fj
      exact ⟨z, h1, h2⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, h1, h2⟩
lemma j_cover (p : XX.{u}) : (∃ x, jA x = p) ∨ (∃ y, jB y = p) := by
  obtain ⟨i, x, h⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span mA.{u} mB.{u}) p
  obtain - | i := i
  · left
    refine ⟨mA x, ?_⟩
    rw [← h]
    change (colimit.ι (span mA.{u} mB.{u}) .left) (((span mA.{u} mB.{u}).map WalkingSpan.Hom.fst) x) = _
    rw [← Scheme.Hom.comp_apply, colimit.w]
  · cases i with
    | left => exact Or.inl ⟨x, h⟩
    | right => exact Or.inr ⟨x, h⟩
noncomputable def proj : XX.{u} ⟶ CC := pushout.desc (f := mA.{u}) (g := mB.{u}) inc (𝟙 _) (by simp [mB])
lemma projA : jA.{u} ≫ proj = inc := pushout.inl_desc ..
lemma projB : jB.{u} ≫ proj = 𝟙 _ := pushout.inr_desc ..
lemma range_mA : Set.range mA.{u} = (↑(PrimeSpectrum.basicOpen (bd : PP.{u})) : Set (PrimeSpectrum PP)) :=
  PrimeSpectrum.localization_away_comap_range LL _
lemma range_mB : Set.range mB.{u} = (↑(PrimeSpectrum.basicOpen bd) : Set (PrimeSpectrum BB.{u})) := by
  rw [mB_eq]
  exact PrimeSpectrum.localization_away_comap_range LL _
noncomputable def GC : Bool → Scheme.{u} | false => AA | true => CC
noncomputable def GM (i : Bool) : GC.{u} i ⟶ XX := Bool.rec (motive := fun i => GC i ⟶ XX) jA jB i
instance (i : Bool) : IsOpenImmersion (GM.{u} i) := by
  cases i
  · exact inferInstanceAs (IsOpenImmersion jA.{u})
  · exact inferInstanceAs (IsOpenImmersion jB.{u})
noncomputable def gc : XX.{u}.OpenCover where
  I₀ := Bool
  X := GC
  f := GM
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain (⟨y, hy⟩ | ⟨y, hy⟩) := j_cover x
    · exact ⟨false, y, hy⟩
    · exact ⟨true, y, hy⟩
lemma xx_noeth : IsNoetherian XX.{u} := by
  let : Finite gc.{u}.I₀ := inferInstanceAs (Finite Bool)
  let : ∀ i, IsAffine (gc.{u}.X i) := fun i => by
    change IsAffine (GC.{u} i)
    cases i
    · exact inferInstanceAs (IsAffine AA.{u})
    · exact inferInstanceAs (IsAffine CC.{u})
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := gc.{u})).mpr
  intro i
  change IsNoetherianRing ((GC.{u} i).presheaf.obj (op ⊤))
  cases i
  · exact isNoetherianRing_of_ringEquiv PP.{u} (Scheme.ΓSpecIso (CommRingCat.of PP.{u})).symm.commRingCatIsoToRingEquiv
  · let := noetherian_BB.{u}
    exact isNoetherianRing_of_ringEquiv BB.{u} (Scheme.ΓSpecIso (CommRingCat.of BB.{u})).symm.commRingCatIsoToRingEquiv
lemma spec_bot {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) : PrimeSpectrum.comap f ⊥ = ⊥ := by
  ext x
  change f x ∈ (⊥ : Ideal S) ↔ x ∈ (⊥ : Ideal R)
  simpa only [Ideal.mem_bot] using map_eq_zero_iff f hf
lemma xx_integral : IsIntegral XX.{u} := by
  let : IsDomain LL.{u} := IsLocalization.isDomain_of_le_nonZeroDivisors LL.{u}
    (M := Submonoid.powers (bd : PP.{u})) (by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n bd_ne))
  let z : DD.{u} := (⊥ : PrimeSpectrum LL.{u})
  have hA : mA z = (⊥ : PrimeSpectrum PP.{u}) := spec_bot _ (inj_away bd_ne.{u})
  have hB : mB z = (⊥ : PrimeSpectrum BB.{u}) := by
    rw [mB_eq]
    exact spec_bot _ ((inj_away bd_ne.{u}).comp Subtype.val_injective)
  have h : closure ({jA (mA z)} : Set XX.{u}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    rw [← specializes_iff_mem_closure]
    obtain (⟨x, rfl⟩ | ⟨y, rfl⟩) := j_cover p
    · apply Specializes.map _ jA.{u}.continuous
      rw [hA]
      exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
    · rw [(j_eq _ _).2 ⟨z, rfl, rfl⟩]
      apply Specializes.map _ jB.{u}.continuous
      rw [hB]
      exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  have hi : IsIrreducible (Set.univ : Set XX.{u}) := h ▸ isIrreducible_singleton.closure
  let : PreirreducibleSpace XX.{u} := ⟨hi.2⟩
  let : IrreducibleSpace XX.{u} := ⟨⟨jA (mA z)⟩⟩
  let : AlgebraicGeometry.IsReduced XX.{u} := by
    apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ gc.{u}).mpr
    intro i
    change AlgebraicGeometry.IsReduced (GC.{u} i)
    cases i
    · exact inferInstanceAs (AlgebraicGeometry.IsReduced AA.{u})
    · exact inferInstanceAs (AlgebraicGeometry.IsReduced CC.{u})
  exact isIntegral_of_irreducibleSpace_of_isReduced _

noncomputable def mix (i : FF) : XX.{u}.Opens :=
  (jA ''ᵁ PrimeSpectrum.basicOpen (bx i : PP)) ⊔ (jB ''ᵁ PrimeSpectrum.basicOpen (bq i))
lemma mix_left (i : FF) : mix.{u} i ⊓ proj ⁻¹ᵁ (PrimeSpectrum.basicOpen (bx i)) =
    jA ''ᵁ PrimeSpectrum.basicOpen (bx i : PP) := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    obtain (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) := hx
    · exact ⟨a, ha, rfl⟩
    · change proj (jB b) ∈ PrimeSpectrum.basicOpen (bx i) at hp
      rw [← Scheme.Hom.comp_apply, projB] at hp
      have hd : b ∈ Set.range mB.{u} := by
        rw [range_mB, ← mul_bx_bq i, PrimeSpectrum.basicOpen_mul]
        exact ⟨hp, hb⟩
      obtain ⟨z, rfl⟩ := hd
      refine ⟨mA z, ?_, (j_eq _ _).2 ⟨z, rfl, rfl⟩⟩
      have hz : (mA z : PrimeSpectrum PP.{u}) ∈ (↑(PrimeSpectrum.basicOpen (bd : PP.{u})) : Set (PrimeSpectrum PP.{u})) := by
        rw [← range_mA]; exact Set.mem_range_self z
      rw [← mul_bx_bq i, Subring.coe_mul, PrimeSpectrum.basicOpen_mul] at hz
      exact hz.1
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Or.inl ⟨a, ha, rfl⟩, ?_⟩
    change proj (jA a) ∈ PrimeSpectrum.basicOpen _
    rw [← Scheme.Hom.comp_apply, projA]
    exact ha
lemma mix_right (i : FF) : mix.{u} i ⊓ proj ⁻¹ᵁ (PrimeSpectrum.basicOpen (bq i)) =
    jB ''ᵁ PrimeSpectrum.basicOpen (bq i) := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    obtain (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) := hx
    · change proj (jA a) ∈ PrimeSpectrum.basicOpen (bq i) at hp
      rw [← Scheme.Hom.comp_apply, projA] at hp
      have hd : a ∈ Set.range mA.{u} := by
        rw [range_mA, ← mul_bx_bq i, Subring.coe_mul, PrimeSpectrum.basicOpen_mul]
        exact ⟨ha, hp⟩
      obtain ⟨z, rfl⟩ := hd
      refine ⟨mB z, ?_, ((j_eq _ _).2 ⟨z, rfl, rfl⟩).symm⟩
      have hz : (mB z : PrimeSpectrum BB.{u}) ∈ (↑(PrimeSpectrum.basicOpen bd) : Set (PrimeSpectrum BB.{u})) := by
        rw [← range_mB]; exact Set.mem_range_self z
      rw [← mul_bx_bq i, PrimeSpectrum.basicOpen_mul] at hz
      exact hz.2
    · exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨Or.inr ⟨b, hb, rfl⟩, ?_⟩
    change proj (jB b) ∈ PrimeSpectrum.basicOpen _
    rw [← Scheme.Hom.comp_apply, projB]
    exact hb
lemma mix_affine (i : FF) : IsAffineOpen (mix.{u} i) := by
  have hle : mix i ≤ proj ⁻¹ᵁ (⊤ : CC.{u}.Opens) := by simp
  let φ := (Scheme.ΓSpecIso (CommRingCat.of BB.{u})).inv ≫ proj.appLE ⊤ (mix i) hle
  let f := φ (bx i)
  let g := φ (bq i)
  apply isAffineOpen_of_isAffineOpen_basicOpen _ {f,g}
  · apply (Ideal.eq_top_iff_one _).mpr
    have hf : f ∈ Ideal.span ({f,g} : Set (XX.{u}.presheaf.obj (op (mix i)))) := Ideal.subset_span (by simp)
    have hg : g ∈ Ideal.span ({f,g} : Set (XX.{u}.presheaf.obj (op (mix i)))) := Ideal.subset_span (by simp)
    have he : f * f + g = 1 := by
      change φ (bx i) * φ (bx i) + φ (bq i) = 1
      rw [← map_mul φ.hom, ← map_add φ.hom]
      simp [bq, pow_two]
    rw [← he]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf) hg
  · have hh (s : BB.{u}) : XX.{u}.basicOpen (φ s) = mix i ⊓ proj ⁻¹ᵁ (PrimeSpectrum.basicOpen s) := by
      change XX.{u}.basicOpen (proj.appLE ⊤ (mix i) hle ((Scheme.ΓSpecIso _).inv s)) = _
      rw [Scheme.basicOpen_appLE, basicOpen_eq_of_affine]
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · show IsAffineOpen (XX.{u}.basicOpen (φ (bx i)))
      rw [hh, mix_left]
      exact (IsAffineOpen.Spec_basicOpen _).image_of_isOpenImmersion jA
    · show IsAffineOpen (XX.{u}.basicOpen (φ (bq i)))
      rw [hh, mix_right]
      exact (IsAffineOpen.Spec_basicOpen _).image_of_isOpenImmersion jB
lemma mix_cover (x : XX.{u}) : ∃ i : FF, x ∈ mix i := by
  obtain (⟨a, rfl⟩ | ⟨b, rfl⟩) := j_cover x
  · by_contra! h
    have h0 : (bx 0 : PP.{u}) ∈ a.asIdeal := by
      by_contra hn; exact h 0 (Or.inl ⟨a, hn, rfl⟩)
    have h1 : (bx 1 : PP.{u}) ∈ a.asIdeal := by
      by_contra hn; exact h 1 (Or.inl ⟨a, hn, rfl⟩)
    have hs := a.asIdeal.sub_mem h0 h1
    have he : (bx 0 : PP.{u}) - (bx 1 : PP.{u}) = 1 := by simp [bx, bp]
    rw [he] at hs
    exact a.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs)
  · by_contra! h
    have hq (i : FF) : bq i ∈ b.asIdeal := by
      by_contra hn; exact h i (Or.inr ⟨b, hn, rfl⟩)
    have hs := b.asIdeal.add_mem (b.asIdeal.add_mem (hq 0) (hq 1)) (hq (-1))
    have he : bq.{u} 0 + bq 1 + bq (-1) = 1 := by
      simp only [bq, bx, ← map_one bp, ← map_pow, ← map_sub, ← map_add, C_0, C_1, map_neg, sub_zero, sub_neg_eq_add]
      congr 1
      have h3 : (3 : FP) = 0 := CharP.cast_eq_zero FP 3
      linear_combination -(Polynomial.X : FP)^2 * h3
    rw [he] at hs
    exact b.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs)

noncomputable def τ (a : FF) : PP.{u} →+* PP.{u} := Polynomial.eval₂RingHom C (Polynomial.X + C (pc a))
lemma τ_apply (a : FF) (p : PP.{u}) : τ a p = p.taylor (pc a) := rfl
lemma τ_mem (a : FF) (p : BB.{u}) : τ a p ∈ PS := by
  rw [τ_apply, mem_PS]
  intro i
  rw [Polynomial.taylor_eval, ← show pc.{u} (i+a) = pc i + pc a from map_add (algebraMap FF KK) _ _]
  exact mem_PS.mp p.property (i+a)
noncomputable def τB (a : FF) : BB.{u} →+* BB.{u} := ((τ a).comp PS.subtype).codRestrict PS (τ_mem a)
lemma τ_add (a b : FF) (p : PP.{u}) : τ a (τ b p) = τ (a+b) p := by
  simp only [τ_apply, Polynomial.taylor_taylor, show pc.{u} (a+b) = pc a + pc b from map_add (algebraMap FF KK) _ _]
lemma τ_zero (p : PP.{u}) : τ 0 p = p := by simp [τ_apply, pc]
lemma τ_bx (a i : FF) : τB.{u} a (bx i) = bx (i-a) := by
  apply Subtype.ext
  change τ a ((bx i : PP)) = (bx (i-a) : PP)
  simp [bx, bp, τ_apply, pc]
  ring
lemma τ_bq (a i : FF) : τB.{u} a (bq i) = bq (i-a) := by simp [bq, τ_bx]
lemma τ_bd (a : FF) : τ a (bd : PP.{u}) = (bd : PP.{u}) := by
  have h : (Polynomial.X - Polynomial.X ^ 3 : FP).taylor a = Polynomial.X - Polynomial.X ^ 3 := by
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_X_pow, add_pow_char, ← C_pow, cube_FF]
    ring
  rw [τ_apply]
  change (Polynomial.map (algebraMap FF KK.{u}) _).taylor ((algebraMap FF KK.{u}) a) = Polynomial.map (algebraMap FF KK.{u}) _
  rw [← Polynomial.map_taylor, h]
noncomputable def tA (s : FF) : AA.{u} ⟶ AA := Spec.map (CommRingCat.ofHom (τ s))
noncomputable def tB (s : FF) : CC.{u} ⟶ CC := Spec.map (CommRingCat.ofHom (τB s))
lemma tAi (s : FF) : tA.{u} s ≫ tA (-s) = 𝟙 _ := by
  rw [tA, tA, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply ConcreteCategory.hom_ext
  intro p
  exact (τ_add s (-s) p).trans (by rw [add_neg_cancel, τ_zero]; rfl)
lemma tBi (s : FF) : tB.{u} s ≫ tB (-s) = 𝟙 _ := by
  rw [tB, tB, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply ConcreteCategory.hom_ext
  intro p
  apply Subtype.ext
  exact (τ_add s (-s) p).trans (by rw [add_neg_cancel, τ_zero]; rfl)
instance (s : FF) : IsIso (tA.{u} s) := ⟨⟨tA (-s), tAi s, by simpa only [neg_neg] using tAi (-s)⟩⟩
instance (s : FF) : IsIso (tB.{u} s) := ⟨⟨tB (-s), tBi s, by simpa only [neg_neg] using tBi (-s)⟩⟩
lemma tc (s : FF) : inc.{u} ≫ tB s = tA s ≫ inc := by
  rw [inc, tA, tB, ← Spec.map_comp, ← Spec.map_comp]
  rfl
lemma tArange (s : FF) : Set.range (mA.{u} ≫ tA s) ⊆ Set.range mA := by
  rintro _ ⟨z, rfl⟩
  have hz : mA z ∈ Set.range mA.{u} := Set.mem_range_self z
  rw [range_mA] at hz ⊢
  change (τ s (bd : PP.{u}) ∉ (mA z).asIdeal)
  rwa [τ_bd]
noncomputable def tD (s : FF) : DD.{u} ⟶ DD := IsOpenImmersion.lift mA (mA ≫ tA s) (tArange s)
lemma tdA (s : FF) : tD.{u} s ≫ mA = mA ≫ tA s := IsOpenImmersion.lift_fac ..
lemma tdB (s : FF) : tD.{u} s ≫ mB = mB ≫ tB s := by
  change tD.{u} s ≫ (mA ≫ inc) = (mA ≫ inc) ≫ tB s
  rw [← Category.assoc, tdA, Category.assoc, ← tc, Category.assoc]
noncomputable def tx (s : FF) : XX.{u} ⟶ XX.{u} := pushout.desc (f := mA.{u}) (g := mB.{u}) (tA s ≫ jA) (tB s ≫ jB) (by
  calc
    _ = tD.{u} s ≫ (mA ≫ jA) := by simp only [← Category.assoc, tdA]
    _ = tD.{u} s ≫ (mB ≫ jB) := by rw [glued_eq]
    _ = _ := by simp only [← Category.assoc, tdB])
lemma txA (s : FF) : jA.{u} ≫ tx s = tA s ≫ jA := pushout.inl_desc ..
lemma txB (s : FF) : jB.{u} ≫ tx s = tB s ≫ jB := pushout.inr_desc ..
lemma txi (s : FF) : tx.{u} s ≫ tx (-s) = 𝟙 _ := by
  apply pushout.hom_ext
  · change jA.{u} ≫ tx s ≫ tx (-s) = jA ≫ 𝟙 _
    rw [← Category.assoc, txA, Category.assoc, txA, ← Category.assoc, tAi]; simp
  · change jB.{u} ≫ tx s ≫ tx (-s) = jB ≫ 𝟙 _
    rw [← Category.assoc, txB, Category.assoc, txB, ← Category.assoc, tBi]; simp
instance (s : FF) : IsIso (tx.{u} s) := ⟨⟨tx (-s), txi s, by simpa only [neg_neg] using txi (-s)⟩⟩
lemma img2 {X A B : Scheme} {l : A ⟶ X} {r : B ⟶ X} [IsOpenImmersion l] [IsOpenImmersion r]
    {s : X ⟶ X} [IsIso s] {t : A ⟶ A} [IsIso t] {u : B ⟶ B} [IsIso u]
    (ht : l ≫ s = t ≫ l) (hu : r ≫ s = u ≫ r) (U : A.Opens) (V : B.Opens) :
    s ''ᵁ ((l ''ᵁ (t ⁻¹ᵁ U)) ⊔ (r ''ᵁ (u ⁻¹ᵁ V))) = (l ''ᵁ U) ⊔ (r ''ᵁ V) := by
  apply Opens.ext
  change s '' (l '' (t ⁻¹' (U : Set A)) ∪ r '' (u ⁻¹' (V : Set B))) = l '' (U : Set A) ∪ r '' (V : Set B)
  have htl (y : A) : s (l y) = l (t y) := by rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply]
  have hur (y : B) : s (r y) = r (u y) := by rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply]
  ext x
  constructor
  · rintro ⟨_, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩
    · exact Or.inl ⟨t y, hy, (htl y).symm⟩
    · exact Or.inr ⟨u y, hy, (hur y).symm⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨z, rfl⟩ := t.homeomorph.surjective y
      exact ⟨l z, Or.inl ⟨z, hy, rfl⟩, htl z⟩
    · obtain ⟨z, rfl⟩ := u.homeomorph.surjective y
      exact ⟨r z, Or.inr ⟨z, hy, rfl⟩, hur z⟩
lemma mix_iso (i j : FF) : Nonempty ((mix.{u} i : Scheme) ≅ (mix j : Scheme)) := by
  let s := j-i
  have h : j - s = i := by dsimp [s]; ring
  have ha : tA.{u} s ⁻¹ᵁ (PrimeSpectrum.basicOpen (bx j : PP)) = PrimeSpectrum.basicOpen (bx i : PP) := by
    apply Opens.ext
    ext x
    change τ s (bx j : PP) ∉ x.asIdeal ↔ (bx i : PP) ∉ x.asIdeal
    have he := congrArg Subtype.val (τ_bx.{u} s j)
    rw [h] at he
    rw [show τ s (bx j : PP) = (bx i : PP) from he]
  have hb : tB.{u} s ⁻¹ᵁ (PrimeSpectrum.basicOpen (bq j)) = PrimeSpectrum.basicOpen (bq i) := by
    apply Opens.ext
    ext x
    change τB s (bq j) ∉ x.asIdeal ↔ bq i ∉ x.asIdeal
    rw [τ_bq, h]
  have he := img2 (txA.{u} s) (txB s) (PrimeSpectrum.basicOpen (bx j : PP)) (PrimeSpectrum.basicOpen (bq j))
  rw [ha, hb] at he
  exact ⟨(tx s).isoImage (mix i) ≪≫ XX.isoOfEq he⟩

noncomputable def pe : FF ≃+* (algebraMap FF KK.{u}).range :=
  RingEquiv.ofBijective (algebraMap FF KK).rangeRestrict ⟨fun _ _ h =>
    (algebraMap FF KK).injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
noncomputable def ev (i : FF) : BB.{u} →+* FF := pe.symm.toRingHom.comp
  (((Polynomial.evalRingHom (pc i)).comp PS.subtype).codRestrict _ (fun p => mem_PS.mp p.property i))
lemma ev_val (i : FF) (p : BB.{u}) : pc (ev i p) = (p : PP).eval (pc i) := by
  exact congrArg Subtype.val (pe.apply_symm_apply ⟨_, mem_PS.mp p.property i⟩)
lemma ev_bp (i : FF) (p : FP) : ev.{u} i (bp p) = p.eval i := by
  apply (algebraMap FF KK.{u}).injective
  change pc (ev i (bp p)) = pc (p.eval i)
  rw [ev_val]
  simp [bp, pc, Polynomial.eval_map]
lemma hom_ev (f : BB.{u} →+* FF) : f = ev (f (bp Polynomial.X)) := by
  let i := f (bp Polynomial.X)
  have hc (a : FF) : f (bp (C a)) = a := by
    exact congrArg (fun g : FF →+* FF => g a) (RingHom.ext_zmod ((f.comp bp).comp C) (RingHom.id FF))
  have hxi : f (bx i) = 0 := by simp [bx, hc, i]
  have hker (p : BB.{u}) (hp : ev i p = 0) : f p = 0 := by
    have hpx : (bx i : PP.{u}) = Polynomial.X - C (pc i) := by simp [bx, bp, pc]
    have hzero : (p : PP).eval (pc i) = 0 := by rw [← ev_val, hp, pc, map_zero]
    obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot).mpr hzero
    have hmem : (p : PP) * q ∈ PS := by
      rw [mem_PS]
      intro j
      by_cases hj : j = i
      · subst j
        refine ⟨0, ?_⟩
        rw [Polynomial.eval_mul, hzero, zero_mul, pc, map_zero]
      · have hqj := congrArg (Polynomial.eval (pc j)) hq
        have hdelta : pc.{u} (j-i) ≠ 0 := fun h => sub_ne_zero.mpr hj ((map_eq_zero_iff _ (algebraMap FF KK.{u}).injective).mp h)
        have heq : pc (j-i) * q.eval (pc j) = (p : PP).eval (pc j) := by simpa [pc] using hqj.symm
        refine ⟨ev j p * (ev j p / (j-i)), ?_⟩
        have hqeq : pc (ev j p / (j-i)) = q.eval (pc j) := by
          apply mul_left_cancel₀ hdelta
          rw [heq, ← ev_val]
          change (algebraMap FF KK) (j-i) * (algebraMap FF KK) (ev j p / (j-i)) = (algebraMap FF KK) (ev j p)
          rw [← map_mul, mul_comm (j-i), div_mul_cancel₀ _ (sub_ne_zero.mpr hj)]
        rw [Polynomial.eval_mul, ← ev_val, ← hqeq]
        exact map_mul (algebraMap FF KK) _ _
    have hp2 : p * p = bx i * (⟨(p : PP) * q, hmem⟩ : BB) := by
      apply Subtype.ext
      change (p : PP) * (p : PP) = (bx i : PP) * ((p : PP) * q)
      rw [hpx, mul_left_comm, ← hq]
    have hh := congrArg f hp2
    simp [hxi] at hh
    exact hh
  ext p
  have hk : ev i (p - bp (C (ev i p))) = 0 := by simp [ev_bp]
  simpa [hc, sub_eq_zero] using hker _ hk
lemma no_hom_KK : IsEmpty (KK.{u} →+* FF) := by
  constructor
  intro f
  let g : GaloisField 3 2 →+* FF := f.comp ULift.ringEquiv.symm.toRingHom
  have h := Nat.card_le_card_of_injective g g.injective
  rw [GaloisField.card 3 2 (by decide), Nat.card_eq_fintype_card, ZMod.card] at h
  norm_num at h
noncomputable abbrev TT : Scheme.{u} := Spec (CommRingCat.of FT.{u})
noncomputable def evup (i : FF) : BB.{u} →+* FT.{u} := ULift.ringEquiv.symm.toRingHom.comp (ev i)
noncomputable def rpoint (i : FF) : TT.{u} ⟶ XX := Spec.map (CommRingCat.ofHom (evup i)) ≫ jB
lemma rpoint_surj (f : TT.{u} ⟶ XX) : ∃ i, rpoint i = f := by
  let p : TT.{u} := (⊥ : PrimeSpectrum FT.{u})
  obtain (⟨a, ha⟩ | ⟨b, hb⟩) := j_cover (f p)
  · have hh : Set.range f ⊆ Set.range jA.{u} := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x p]
      exact ⟨a, ha⟩
    obtain ⟨g, -⟩ := Spec.map_surjective (IsOpenImmersion.lift jA f hh)
    exact False.elim (no_hom_KK.false (ULift.ringEquiv.toRingHom.comp (g.hom.comp C)))
  · have hh : Set.range f ⊆ Set.range jB.{u} := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x p]
      exact ⟨b, hb⟩
    obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift jB f hh)
    let q : BB.{u} →+* FF := ULift.ringEquiv.toRingHom.comp g.hom
    refine ⟨q (bp Polynomial.X), ?_⟩
    have he : CommRingCat.ofHom (evup (q (bp Polynomial.X))) = g := by
      apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      exact congrArg (fun w : BB.{u} →+* FF => w x) (hom_ev q).symm
    rw [rpoint, he, hg, IsOpenImmersion.lift_fac]
lemma rpoint_inj : Function.Injective rpoint.{u} := by
  intro i j h
  have he := Spec.map_injective ((cancel_mono jB.{u}).mp h)
  have hx := congrArg (fun f : CommRingCat.of BB.{u} ⟶ CommRingCat.of FT.{u} => (f (bp Polynomial.X)).down) he
  change ev i (bp Polynomial.X) = ev j (bp Polynomial.X) at hx
  simpa [ev_bp] using hx
lemma rpoint_card : Nat.card (TT.{u} ⟶ XX) = 3 := by
  rw [← Nat.card_congr (Equiv.ofBijective rpoint.{u} ⟨rpoint_inj, rpoint_surj⟩), Nat.card_eq_fintype_card, ZMod.card]

lemma loc_factor {R : Type u} [CommRing R] [IsDomain R] (p : PrimeSpectrum R) {d : R} (hd : d ≠ 0) :
    ∃ (g : Localization.AtPrime p.asIdeal →+* FractionRing R)
      (v : Localization.Away d →+* FractionRing R),
      Function.Injective g ∧ g.comp (algebraMap R _) = v.comp (algebraMap R _) := by
  let g : Localization.AtPrime p.asIdeal →+* FractionRing R :=
    IsLocalization.lift (M := p.asIdeal.primeCompl) (g := algebraMap R (FractionRing R))
      (fun s => isUnit_iff_ne_zero.mpr (fun h => s.property (((map_eq_zero_iff _ (IsFractionRing.injective R _)).mp h) ▸ p.asIdeal.zero_mem)))
  let v : Localization.Away d →+* FractionRing R :=
    IsLocalization.Away.lift (S := Localization.Away d) (g := algebraMap R (FractionRing R)) d
      (isUnit_iff_ne_zero.mpr (fun h => hd ((map_eq_zero_iff _ (IsFractionRing.injective R _)).mp h)))
  have hg : g.comp (algebraMap R (Localization.AtPrime p.asIdeal)) = algebraMap R (FractionRing R) := IsLocalization.lift_comp ..
  have hv : v.comp (algebraMap R (Localization.Away d)) = algebraMap R (FractionRing R) := IsLocalization.lift_comp ..
  refine ⟨g, v, ?_, hg.trans hv.symm⟩
  apply IsLocalization.injective_of_map_algebraMap_zero (M := p.asIdeal.primeCompl)
  intro x hx
  have he : (algebraMap R (FractionRing R)) x = 0 := by
    change (g.comp (algebraMap R (Localization.AtPrime p.asIdeal))) x = 0 at hx
    simpa only [hg] using hx
  rw [(map_eq_zero_iff _ (IsFractionRing.injective R _)).mp he, map_zero]
lemma spec_inj {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (hg : Function.Injective g) :
    Function.Injective (Spec.map (CommRingCat.ofHom g)).appTop := by
  intro x y hxy
  apply (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
  apply hg
  change g ((Scheme.ΓSpecIso (CommRingCat.of R)).hom x) = g ((Scheme.ΓSpecIso (CommRingCat.of R)).hom y)
  have hh := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g)
  have hh' (z : _) : (Scheme.ΓSpecIso (CommRingCat.of S)).hom ((Spec.map (CommRingCat.ofHom g)).appTop z) =
      g ((Scheme.ΓSpecIso (CommRingCat.of R)).hom z) := congrArg (fun f => f z) hh
  rw [← hh' x, ← hh' y, hxy]
lemma fac_at_closed {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    {U : X.Opens} (f : Spec (CommRingCat.of R) ⟶ X) (h : f (IsLocalRing.closedPoint R) ∈ U) :
    Set.range f ⊆ Set.range U.ι := by
  have ht : (f ⁻¹ᵁ U) = ⊤ := (IsLocalRing.closedPoint_mem_iff _).mp h
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ f ⁻¹ᵁ U := by rw [ht]; trivial
  exact ⟨⟨f x, hx⟩, rfl⟩
lemma not_both {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] {X : Scheme.{u}}
    (g : R →+* S) (hg : Function.Injective g) {U : X.Opens} (hU : IsAffineOpen U)
    (f f' : Spec (CommRingCat.of R) ⟶ X) (hn : f ≠ f')
    (he : Spec.map (CommRingCat.ofHom g) ≫ f = Spec.map (CommRingCat.ofHom g) ≫ f') :
    ¬ (f (IsLocalRing.closedPoint R) ∈ U ∧ f' (IsLocalRing.closedPoint R) ∈ U) := by
  rintro ⟨h, h'⟩
  let u := IsOpenImmersion.lift U.ι f (fac_at_closed f h)
  let v := IsOpenImmersion.lift U.ι f' (fac_at_closed f' h')
  have hu : u ≫ U.ι = f := IsOpenImmersion.lift_fac ..
  have hv : v ≫ U.ι = f' := IsOpenImmersion.lift_fac ..
  have he' : Spec.map (CommRingCat.ofHom g) ≫ u = Spec.map (CommRingCat.ofHom g) ≫ v := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hu, hv, he]
  have hAff : IsAffine (U : Scheme) := hU
  apply hn
  rw [← hu, ← hv]
  congr 1
  apply ext_of_isAffine
  have hr := congrArg Scheme.Hom.appTop he'
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hr
  exact ConcreteCategory.hom_ext _ _ fun x => spec_inj g hg (congrArg (fun f => f x) hr)
noncomputable def ptA (i : FF) : AA.{u} := PrimeSpectrum.comap (Polynomial.evalRingHom (pc i)) ⊥
lemma pt_inc (i : FF) : inc (ptA.{u} i) = (Spec.map (CommRingCat.ofHom (evup i))) (⊥ : PrimeSpectrum FT.{u}) := by
  apply PrimeSpectrum.ext
  ext x
  change (x : PP).eval (pc i) ∈ (⊥ : Ideal KK) ↔ evup i x ∈ (⊥ : Ideal FT)
  rw [Ideal.mem_bot, Ideal.mem_bot, ← ev_val]
  change (algebraMap FF KK) (ev i x) = 0 ↔ ULift.up (ev i x) = (0 : FT)
  rw [map_eq_zero_iff _ (algebraMap FF KK).injective]
  exact ⟨fun h => congrArg ULift.up h, fun h => congrArg ULift.down h⟩
lemma excl_pair (i : FF) {U : XX.{u}.Opens} (hU : IsAffineOpen U) :
    ¬ (jA (ptA i) ∈ U ∧ rpoint i (⊥ : PrimeSpectrum FT.{u}) ∈ U) := by
  let p : PrimeSpectrum PP.{u} := ptA i
  let R := Localization.AtPrime p.asIdeal
  let f : Spec (CommRingCat.of R) ⟶ AA.{u} := Spec.map (CommRingCat.ofHom (algebraMap PP R))
  have hf : f (IsLocalRing.closedPoint R) = p := by
    apply PrimeSpectrum.ext
    ext x
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _
  obtain ⟨g, v, hg, hv⟩ := loc_factor p bd_ne.{u}
  have hcomp : Spec.map (CommRingCat.ofHom g) ≫ f = Spec.map (CommRingCat.ofHom v) ≫ mA.{u} := by
    rw [mA]
    change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap PP R)) = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun w : PP.{u} →+* FractionRing PP.{u} => Spec.map (CommRingCat.ofHom w)) hv
  have hne : f ≫ jA ≠ f ≫ inc ≫ jB := by
    intro he
    have hp : jA (f (IsLocalRing.closedPoint R)) = jB (inc (f (IsLocalRing.closedPoint R))) :=
      congrArg (fun w => w (IsLocalRing.closedPoint R)) he
    rw [hf] at hp
    obtain ⟨z, hz, -⟩ := (j_eq _ _).mp hp
    have hmem : p ∈ Set.range mA.{u} := ⟨z, hz⟩
    rw [range_mA] at hmem
    exact hmem (show (bd : PP.{u}).eval (pc i) ∈ (⊥ : Ideal KK) from Ideal.mem_bot.mpr (bd_eval i))
  have he : Spec.map (CommRingCat.ofHom g) ≫ (f ≫ jA) =
      Spec.map (CommRingCat.ofHom g) ≫ (f ≫ inc ≫ jB) := by
    calc
      _ = Spec.map (CommRingCat.ofHom v) ≫ mA.{u} ≫ jA := by rw [← Category.assoc, hcomp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom v) ≫ mB.{u} ≫ jB := by rw [glued_eq]
      _ = _ := by
        change Spec.map (CommRingCat.ofHom v) ≫ (mA.{u} ≫ inc) ≫ jB = _
        rw [Category.assoc mA.{u}, ← Category.assoc, ← hcomp, Category.assoc]
  have hn := not_both g hg hU (f ≫ jA) (f ≫ inc ≫ jB) hne he
  change ¬ (jA (f (IsLocalRing.closedPoint R)) ∈ U ∧ jB (inc (f (IsLocalRing.closedPoint R))) ∈ U) at hn
  rw [hf, show p = ptA i from rfl, pt_inc] at hn
  exact hn

lemma excl_card {X T : Scheme} (t : T) [Subsingleton T] (hcard : Nat.card (T ⟶ X) = 3)
    (P : Fin 2 → X.Opens) (hcover : ∀ x : X, ∃ k, x ∈ P k)
    (hexcl : ∀ f : T ⟶ X, ¬ (f t ∈ P 0 ∧ f t ∈ P 1)) :
    ¬ Nonempty ((P 0 : Scheme) ≅ (P 1 : Scheme)) := by
  rintro ⟨e⟩
  let F : (T ⟶ (P 0 : Scheme)) ⊕ (T ⟶ (P 1 : Scheme)) → (T ⟶ X) :=
    Sum.elim (fun g => g ≫ (P 0).ι) (fun g => g ≫ (P 1).ι)
  have hF : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl ((cancel_mono (P 0).ι).mp hab)
        | inr b =>
          have ha : (F (.inl a)) t ∈ P 0 := (a t).property
          have hb : (F (.inr b)) t ∈ P 1 := (b t).property
          exact False.elim (hexcl _ ⟨ha, hab.symm ▸ hb⟩)
      | inr a =>
        cases b with
        | inl b =>
          have ha : (F (.inr a)) t ∈ P 1 := (a t).property
          have hb : (F (.inl b)) t ∈ P 0 := (b t).property
          exact False.elim (hexcl _ ⟨hab.symm ▸ hb, ha⟩)
        | inr b => exact congrArg Sum.inr ((cancel_mono (P 1).ι).mp hab)
    · intro f
      obtain ⟨k, hk⟩ := hcover (f t)
      have hsub : Set.range f ⊆ Set.range (P k).ι := by
        rintro _ ⟨s, rfl⟩
        rw [Subsingleton.elim s t]
        exact ⟨⟨f t, hk⟩, rfl⟩
      have hg := IsOpenImmersion.lift_fac (P k).ι f hsub
      have ke : k = 0 ∨ k = 1 := by omega
      rcases ke with rfl | rfl
      · exact ⟨.inl _, hg⟩
      · exact ⟨.inr _, hg⟩
  have ht : Finite (T ⟶ X) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have hs : Finite ((T ⟶ (P 0 : Scheme)) ⊕ (T ⟶ (P 1 : Scheme))) := Finite.of_injective F hF.1
  have h₀ : Finite (T ⟶ (P 0 : Scheme)) := Finite.of_injective (Sum.inl (β := T ⟶ (P 1 : Scheme))) Sum.inl_injective
  have h₁ : Finite (T ⟶ (P 1 : Scheme)) := Finite.of_injective (Sum.inr (α := T ⟶ (P 0 : Scheme))) Sum.inr_injective
  have hq := Nat.card_congr (Equiv.ofBijective F hF)
  rw [Nat.card_sum, hcard] at hq
  let e' : (T ⟶ (P 0 : Scheme)) ≃ (T ⟶ (P 1 : Scheme)) :=
    { toFun := fun f => f ≫ e.hom
      invFun := fun f => f ≫ e.inv
      left_inv := by intro f; simp
      right_inv := by intro f; simp }
  have he := Nat.card_congr e'
  omega
lemma example_aux : ∃ (X : Scheme.{u}) (n : ℕ), IsNoetherian X ∧ IsIntegral X ∧
    (∃ U : Fin n → X.Opens, IsAffineCover X U) ∧
    (∃ m : ℕ, HasIsomorphicAffineCover X m) ∧ ¬ HasIsomorphicAffineCover X n := by
  refine ⟨XX.{u}, 2, xx_noeth, xx_integral, ?_, ?_, ?_⟩
  · let U : Fin 2 → XX.{u}.Opens := ![jA.opensRange, jB.opensRange]
    refine ⟨U, top_le_iff.mp (fun x _ => ?_), ?_⟩
    · obtain (⟨a, ha⟩ | ⟨b, hb⟩) := j_cover x
      · exact Opens.mem_iSup.mpr ⟨0, ⟨a, ha⟩⟩
      · exact Opens.mem_iSup.mpr ⟨1, ⟨b, hb⟩⟩
    · intro i
      fin_cases i
      · exact isAffineOpen_opensRange jA.{u}
      · exact isAffineOpen_opensRange jB.{u}
  · let e := (ZMod.finEquiv 3).toEquiv
    refine ⟨3, mix ∘ e, ⟨top_le_iff.mp (fun x _ => ?_), fun i => mix_affine (e i)⟩, fun i j => mix_iso (e i) (e j)⟩
    obtain ⟨i, hi⟩ := mix_cover x
    exact Opens.mem_iSup.mpr ⟨e.symm i, by simpa using hi⟩
  · rintro ⟨P, hp, hiso⟩
    apply excl_card (⊥ : PrimeSpectrum FT.{u}) rpoint_card P (cover_at hp) _ (hiso 0 1)
    intro f hf
    obtain ⟨i, rfl⟩ := rpoint_surj f
    obtain ⟨k, hk⟩ := cover_at hp (jA (ptA i))
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl
    · exact excl_pair i (hp.2 0) ⟨hk, hf.1⟩
    · exact excl_pair i (hp.2 1) ⟨hk, hf.2⟩
end OMA.S_mo_330390

theorem OMA.solution : type_of% @OMA.S_mo_330390.main := by
  exact ⟨OMA.S_mo_330390.criterion_aux, OMA.S_mo_330390.example_aux⟩
