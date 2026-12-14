import OMAStatements.S_mo_301880

open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_301880
open AlgebraicGeometry
open scoped BigOperators Pointwise

universe u

private theorem diagonal_injective (R : Type u) [CommRing R] [IsReduced R] :
    Function.Injective (diagonal R) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hzero : diagonal R x = 0 := LinearMap.mem_ker.mp hx
  have hmem : x ∈ sInf (minimalPrimes R) := by
    rw [Ideal.mem_sInf]
    intro p hp
    have h := congrFun hzero ⟨p, hp⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Submodule.mem_bot] at hmem

private theorem components_exact (R : Type u) [CommRing R] [IsReduced R] :
    (componentSequence R).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (diagonal_injective R)
    (Submodule.mkQ_surjective _)
  exact (LinearMap.exact_iff (f := diagonal R) (g := (LinearMap.range (diagonal R)).mkQ)).mpr
    (Submodule.ker_mkQ _)

private theorem depth_iff (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (d : ℕ) :
    (∃ rs : List R, rs.length = d ∧ (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R rs) ↔
      ∀ i < d, Subsingleton (Ext (residue R) (ModuleCat.of R R) i) := by
  let m := IsLocalRing.maximalIdeal R
  let N := residue R
  let M := ModuleCat.of R R
  have hN : Module.support R N = PrimeSpectrum.zeroLocus m := by
    change Module.support R (R ⧸ m) = _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hm : m • (⊤ : Submodule R M) < ⊤ := by
    change m * ⊤ < ⊤
    rw [Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top.lt_top
  constructor
  · rintro ⟨rs, rfl, hmem, hreg⟩
    exact ModuleCat.subsingleton_ext_of_exists_isRegular m N hN.subset M hm rs hmem hreg
  · exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext m d M hm N hN

private theorem quotient_depth_iff (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) (d : ℕ) :
    depthOfQuotient R I hI d ↔
      ∀ i < d, Subsingleton (Ext (residue R) (ModuleCat.of R (R ⧸ I)) i) := by
  let Q := R ⧸ I
  let : IsLocalRing Q := quotientLocal R I hI
  let m := IsLocalRing.maximalIdeal R
  let N := residue R
  let M := ModuleCat.of R Q
  have hN : Module.support R N = PrimeSpectrum.zeroLocus m := by
    change Module.support R (R ⧸ m) = _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hm : m • (⊤ : Submodule R M) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    exact (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator R M))).symm
  let f := Ideal.Quotient.mk I
  have hloc : ∀ r, f r ∈ IsLocalRing.maximalIdeal Q ↔ r ∈ m := by
    intro r
    have key : (IsLocalRing.maximalIdeal Q).comap f = m :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f
        (K := IsLocalRing.maximalIdeal Q) Ideal.Quotient.mk_surjective)
    change r ∈ (IsLocalRing.maximalIdeal Q).comap f ↔ r ∈ m
    rw [key]
  have lift (xs : List Q) : ∃ ys : List R, ys.map f = xs := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := I) x
      obtain ⟨ys, hys⟩ := ih
      exact ⟨y :: ys, by simp [f, hy, hys]⟩
  have regular (ys : List R) (hy : ∀ r ∈ ys, r ∈ m) :
      RingTheory.Sequence.IsRegular Q (ys.map f) ↔ RingTheory.Sequence.IsRegular Q ys := by
    have hy' : ∀ r ∈ ys.map f, r ∈ IsLocalRing.maximalIdeal Q := by
      intro r hr
      obtain ⟨y, hy₀, rfl⟩ := List.mem_map.mp hr
      exact (hloc y).mpr (hy y hy₀)
    rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hy',
      IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hy]
    exact RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := R) Q Q ys
  change DepthAtLeast Q d ↔ _
  constructor
  · rintro ⟨xs, hlen, hmem, hreg⟩
    obtain ⟨ys, rfl⟩ := lift xs
    have hy : ∀ r ∈ ys, r ∈ m :=
      fun r hr => (hloc r).mp (hmem (f r) (List.mem_map.mpr ⟨r, hr, rfl⟩))
    have h := ModuleCat.subsingleton_ext_of_exists_isRegular m N hN.subset M hm ys hy
      ((regular ys hy).mp hreg)
    simp only [List.length_map] at hlen
    simpa only [hlen] using h
  · intro h
    obtain ⟨ys, hlen, hmem, hreg⟩ :=
      ModuleCat.exists_isRegular_of_exists_subsingleton_ext m d M hm N hN h
    exact ⟨ys.map f, by simpa using hlen,
      fun r hr => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
        exact (hloc y).mpr (hmem y hy),
      (regular ys hmem).mpr hreg⟩

private theorem ext_criterion {C : Type*} [Category C] [Abelian C] [HasExt C]
    (X : C) (S : ShortComplex C) (hS : S.ShortExact) (d : ℕ) :
    (∀ i < d, Subsingleton (Ext X S.X₁ i)) ↔
      (∀ i < d, Function.Injective ((Ext.mk₀ S.g).postcomp X (add_zero i))) ∧
      (∀ i : ℕ, i + 1 < d → Function.Surjective ((Ext.mk₀ S.g).postcomp X (add_zero i))) := by
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro x hx
      obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₂ X hS x hx
      let := h i hi
      rw [Subsingleton.elim a 0, Ext.zero_comp]
    · intro i hi b
      let := h (i + 1) hi
      exact Ext.covariant_sequence_exact₃ X hS b rfl (Subsingleton.elim _ _)
  · rintro ⟨hinj, hsurj⟩ i hi
    apply subsingleton_of_forall_eq 0
    intro a
    let f := (Ext.mk₀ S.f).postcomp X (add_zero i)
    let g := (Ext.mk₀ S.g).postcomp X (add_zero i)
    have hfg : g (f a) = 0 := by
      change (a.comp (Ext.mk₀ S.f) (add_zero i)).comp (Ext.mk₀ S.g) (add_zero i) = 0
      simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero,
        Ext.comp_zero]
    have ha : f a = 0 := (hinj i hi) (hfg.trans g.map_zero.symm)
    cases i with
    | zero =>
      let := hS.mono_f
      exact Ext.postcomp_mk₀_injective_of_mono X S.f (ha.trans f.map_zero.symm)
    | succ j =>
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ X hS a ha (n₀ := j) rfl
      obtain ⟨c, hc⟩ := hsurj j hi b
      rw [← hb, ← hc]
      change (c.comp (Ext.mk₀ S.g) (add_zero j)).comp hS.extClass rfl = 0
      simp only [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

private theorem components_ext_vanishes (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (i : ℕ)
    (h : ∀ p : minimalPrimes R, Subsingleton (Ext (residue R) (ModuleCat.of R (R ⧸ p.1)) i)) :
    Subsingleton (Ext (residue R) (componentSequence R).X₂ i) := by
  classical
  let := (minimalPrimes.finite_of_isNoetherianRing (R := R)).fintype
  let B := ModuleCat.of R (Components R)
  let Q (p : minimalPrimes R) := R ⧸ p.1
  let π (p : minimalPrimes R) : B ⟶ ModuleCat.of R (Q p) :=
    ModuleCat.ofHom (LinearMap.proj p)
  let ι (p : minimalPrimes R) : ModuleCat.of R (Q p) ⟶ B :=
    ModuleCat.ofHom (LinearMap.single R Q p)
  have hid : ∑ p, π p ≫ ι p = 𝟙 B := by
    apply ModuleCat.hom_ext
    ext x
    simp only [ModuleCat.hom_sum, ModuleCat.hom_id, LinearMap.id_apply,
      LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact LinearMap.sum_single_apply (φ := Q) x
  change Subsingleton (Ext (residue R) B i)
  apply subsingleton_of_forall_eq 0
  intro a
  calc
    a = a.comp (Ext.mk₀ (𝟙 B)) (add_zero i) := (Ext.comp_mk₀_id a).symm
    _ = ∑ p, (a.comp (Ext.mk₀ (π p)) (add_zero i)).comp (Ext.mk₀ (ι p)) (add_zero i) := by
      rw [← hid, Ext.mk₀_sum, Ext.comp_sum]
      simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      let := h p
      rw [Subsingleton.elim (a.comp (Ext.mk₀ (π p)) (add_zero i)) 0, Ext.zero_comp]

private theorem intersection_kernel (R : Type u) [CommRing R]
    (p q : minimalPrimes R) (hall : ∀ r : minimalPrimes R, r = p ∨ r = q) :
    LinearMap.ker (intersectionDifference R p q) = LinearMap.range (diagonal R) := by
  ext x
  change intersectionDifference R p q x = 0 ↔ ∃ a, diagonal R a = x
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := p.1) (x p)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := q.1) (x q)
    change Submodule.factor le_sup_left (x p) - Submodule.factor le_sup_right (x q) = 0 at h
    rw [← ha, ← hb] at h
    change Ideal.Quotient.mk (p.1 ⊔ q.1) a - Ideal.Quotient.mk (p.1 ⊔ q.1) b = 0 at h
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨s, hs, t, ht, hab⟩ := Submodule.mem_sup.mp h
    refine ⟨a - s, funext fun r => ?_⟩
    rcases hall r with h | h <;> subst r
    · change Ideal.Quotient.mk p.1 (a - s) = x p
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hs, sub_zero, ha]
    · have he : a - s = b + t := by
        calc
          a - s = b + ((a - b) - s) := by abel
          _ = b + t := by rw [← hab]; abel
      change Ideal.Quotient.mk q.1 (a - s) = x q
      rw [he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero, hb]
  · rintro ⟨a, rfl⟩
    change Ideal.Quotient.mk (p.1 ⊔ q.1) a - Ideal.Quotient.mk (p.1 ⊔ q.1) a = 0
    exact sub_self _

private theorem intersection_surjective (R : Type u) [CommRing R]
    (p q : minimalPrimes R) (hpq : p ≠ q) :
    Function.Surjective (intersectionDifference R p q) := by
  classical
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := p.1 ⊔ q.1) z
  let x : Components R := LinearMap.single R (fun r : minimalPrimes R => R ⧸ r.1)
    p (Ideal.Quotient.mk p.1 a)
  refine ⟨x, ?_⟩
  change Submodule.factor le_sup_left (x p) - Submodule.factor le_sup_right (x q) = _
  have hp : x p = Ideal.Quotient.mk p.1 a := by simp [x]
  have hq : x q = 0 := by simp [x, Ne.symm hpq]
  rw [hp, hq, map_zero, sub_zero]
  rfl

private theorem ext_vanishes_of_linearEquiv (R : Type u) [CommRing R] [IsLocalRing R]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (i : ℕ) :
    Subsingleton (Ext (residue R) (ModuleCat.of R M) i) ↔
      Subsingleton (Ext (residue R) (ModuleCat.of R N) i) := by
  let f := ModuleCat.ofHom e.toLinearMap
  let g := ModuleCat.ofHom e.symm.toLinearMap
  have hfg : f ≫ g = 𝟙 _ := ModuleCat.hom_ext <| LinearMap.ext e.symm_apply_apply
  have hgf : g ≫ f = 𝟙 _ := ModuleCat.hom_ext <| LinearMap.ext e.apply_symm_apply
  have transfer {A B : ModuleCat.{u} R} {a : A ⟶ B} {b : B ⟶ A} (h : a ≫ b = 𝟙 A)
      (s : Subsingleton (Ext (residue R) B i)) : Subsingleton (Ext (residue R) A i) := by
    apply subsingleton_of_forall_eq 0
    intro z
    calc
      z = (z.comp (Ext.mk₀ a) (add_zero i)).comp (Ext.mk₀ b) (add_zero i) := by
        rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.comp_mk₀_id]
      _ = 0 := by rw [s.elim (z.comp (Ext.mk₀ a) (add_zero i)) 0, Ext.zero_comp]
  exact ⟨transfer hgf, transfer hfg⟩

private theorem local_criterion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsReduced R] (d : ℕ) (hd : ringKrullDim R = (d : WithBot ℕ∞)) :
    (IsCohenMacaulayLocal R ↔
      (∀ i < d, Function.Injective (componentExtMap R i)) ∧
      (∀ i : ℕ, i + 1 < d → Function.Surjective (componentExtMap R i))) ∧
    ((∀ (p : minimalPrimes R) (i : ℕ), i < d →
        Subsingleton (Ext (residue R) (ModuleCat.of R (R ⧸ p.1)) i)) →
      (IsCohenMacaulayLocal R ↔
        ∀ i : ℕ, i + 1 < d → Subsingleton (Ext (residue R) (componentSequence R).X₃ i))) := by
  have hr : IsCohenMacaulayLocal R ↔
      (∀ i < d, Subsingleton (Ext (residue R) (ModuleCat.of R R) i)) := by
    unfold IsCohenMacaulayLocal
    rw [hd]
    refine Iff.trans (exists_congr fun rs => and_congr_left' ?_) (depth_iff R d)
    exact ⟨fun h => by exact_mod_cast h, fun h => by rw [h]⟩
  have criterion := hr.trans (ext_criterion (residue R) (componentSequence R)
    (components_exact R) d)
  refine ⟨criterion, ?_⟩
  intro h
  rw [criterion]
  have hB (i : ℕ) (hi : i < d) :=
    components_ext_vanishes R i (fun p => h p i hi)
  constructor
  · intro hc i hi
    let := hB i (by omega)
    apply subsingleton_of_forall_eq 0
    intro c
    obtain ⟨b, rfl⟩ := hc.2 i hi c
    rw [Subsingleton.elim b 0, map_zero]
  · intro hC
    refine ⟨fun i hi _ _ _ => (hB i hi).elim _ _, ?_⟩
    intro i hi c
    let := hC i hi
    exact ⟨0, Subsingleton.elim _ _⟩

private theorem solve_local : LocalCriterion.{u} := by
  intro R _ _ _ _ d hd
  obtain ⟨hgeneral, hvanish⟩ := local_criterion R d hd
  refine ⟨hgeneral, hvanish, ?_⟩
  intro p q hpq hall
  let e := (LinearMap.quotKerEquivOfSurjective (intersectionDifference R p q)
    (intersection_surjective R p q hpq))
  let e' := (Submodule.quotEquivOfEq _ _ (intersection_kernel R p q hall).symm).trans e
  refine ⟨e', ?_, ?_⟩
  · intro x
    rfl
  · intro hI hp hq hpd hqd
    have comp (r : minimalPrimes R) (hr : componentCM R r)
        (hrd : ringKrullDim (R ⧸ r.1) = (d : WithBot ℕ∞)) :
        ∀ i < d, Subsingleton (Ext (residue R) (ModuleCat.of R (R ⧸ r.1)) i) := by
      apply (quotient_depth_iff R r.1 r.2.isPrime.ne_top d).mp
      obtain ⟨rs, hl, hm, hreg⟩ := hr
      rw [hrd] at hl
      exact ⟨rs, by exact_mod_cast hl, hm, hreg⟩
    have hc := hvanish (fun r => by
      rcases hall r with h | h <;> subst r
      · exact comp p hp hpd
      · exact comp q hq hqd)
    rw [hc, quotient_depth_iff R (p.1 ⊔ q.1) hI (d - 1)]
    exact forall_congr' fun i => by
      rw [show i + 1 < d ↔ i < d - 1 by omega]
      exact imp_congr_right fun _ => ext_vanishes_of_linearEquiv R e' i

private theorem cm_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    IsCohenMacaulayLocal R ↔ IsCohenMacaulayLocal S := by
  have transfer {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (e : A ≃+* B) (h : IsCohenMacaulayLocal A) : IsCohenMacaulayLocal B := by
    obtain ⟨rs, hlen, hmem, hreg⟩ := h
    refine ⟨rs.map e, ?_, ?_, ?_⟩
    · simpa only [List.length_map, ← ringKrullDim_eq_of_ringEquiv e] using hlen
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
      exact Ideal.mem_map_of_mem e (hmem a ha)
    · apply (e.toAddEquiv.isRegular_congr (as := rs) (bs := rs.map e) ?_).mp hreg
      exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun a _ b => map_mul e a b))
  exact ⟨transfer e, transfer e.symm⟩

private theorem finite_local_dimension (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := IsLocalRing.maximalIdeal R))
  exact ⟨d, IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm.trans (congrArg _ hd.symm)⟩

private theorem component_support (X : Scheme.{u}) (Z : irreducibleComponents X) :
    Set.range (componentIdeal X Z).subschemeι = Z.1 := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  let C : TopologicalSpace.Closeds X := ⟨Z.1, isClosed_of_mem_irreducibleComponents _ Z.2⟩
  change ((Scheme.IdealSheafData.vanishingIdeal C).support : Set X) = C
  apply subset_antisymm
  · intro x hx
    by_contra hn
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hsub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hn
      C.isClosed.isOpen_compl
    let V : X.affineOpens := ⟨U, hU⟩
    have hu : IsAffineOpen U := hU
    have hempty : (show PrimeSpectrum Γ(X, U) → X from hu.fromSpec) ⁻¹' (C : Set X) =
        (∅ : Set (PrimeSpectrum Γ(X, U))) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyU : hu.fromSpec y ∈ U := by
        change hu.fromSpec y ∈ (U : Set X)
        rw [← IsAffineOpen.range_fromSpec hu]
        exact ⟨y, rfl⟩
      exact hsub hyU hy
    have htop : (Scheme.IdealSheafData.vanishingIdeal C).ideal V = ⊤ := by
      change PrimeSpectrum.vanishingIdeal (hu.fromSpec ⁻¹' (C : Set X)) = ⊤
      exact congrArg PrimeSpectrum.vanishingIdeal hempty |>.trans (by simp)
    have hh := (Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := Scheme.IdealSheafData.vanishingIdeal C) (U := V) hxU).mp hx
    rw [htop] at hh
    exact (show x ∉ V.1 by simpa using hh) hxU
  · exact (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal
      (I := Scheme.IdealSheafData.vanishingIdeal C) (Z := C)).mpr le_rfl

private theorem component_reduced (X : Scheme.{u}) (Z : irreducibleComponents X) :
    AlgebraicGeometry.IsReduced (componentIdeal X Z).subscheme := by
  let I := componentIdeal X Z
  let C := I.subschemeCover.openCover
  have (i : C.I₀) : AlgebraicGeometry.IsReduced (C.X i) := by
    change X.affineOpens at i
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, (i : X.Opens)) ⧸ I.ideal i)))
    have : _root_.IsReduced (Γ(X, (i : X.Opens)) ⧸ I.ideal i) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
    infer_instance
  exact AlgebraicGeometry.IsReduced.of_openCover _ C

private theorem component_kernel_generic (X : Scheme.{u}) (Z : irreducibleComponents X)
    (z : (componentIdeal X Z).subscheme) :
    ∃ p : PrimeSpectrum (X.presheaf.stalk ((componentIdeal X Z).subschemeι z)),
      p.asIdeal = componentStalkIdeal X Z z ∧
        IsGenericPoint (X.fromSpecStalk ((componentIdeal X Z).subschemeι z) p) Z.1 := by
  let I := componentIdeal X Z
  let Y := I.subscheme
  let f := I.subschemeι
  have : AlgebraicGeometry.IsReduced Y := component_reduced X Z
  have : IrreducibleSpace Y := by
    change IrreducibleSpace I.support
    apply Subtype.irreducibleSpace
    rw [← I.range_subschemeι, component_support]
    exact Z.2.1
  let η := genericPoint Y
  have hη : IsGenericPoint η (Set.univ : Set Y) := genericPoint_spec _
  have sp : η ⤳ z := genericPoint_specializes z
  obtain ⟨q, hq⟩ : η ∈ Set.range (Y.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]
    exact sp
  have hInt : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsDomain (Y.presheaf.stalk z) := inferInstance
  let b : PrimeSpectrum (Y.presheaf.stalk z) := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot : b ≤ q := bot_le (a := q.asIdeal)
  have hy : Y.fromSpecStalk z b = η := by
    have h : Y.fromSpecStalk z b ⤳ η := by
      rw [← hq]
      exact ((PrimeSpectrum.le_iff_specializes b q).mp hbot).map (Y.fromSpecStalk z).continuous
    have hb : IsGenericPoint (Y.fromSpecStalk z b) (Set.univ : Set Y) :=
      Set.eq_univ_of_univ_subset (hη.def ▸ specializes_iff_closure_subset.mp h)
    exact hb.eq hη
  let p := PrimeSpectrum.comap (f.stalkMap z).hom b
  refine ⟨p, rfl, ?_⟩
  have eq : X.fromSpecStalk (f z) p = f η := by
    have h := congrArg (fun g : Spec (Y.presheaf.stalk z) ⟶ X => g b)
      (Scheme.SpecMap_stalkMap_fromSpecStalk (f := f) (x := z))
    change X.fromSpecStalk (f z) p = f (Y.fromSpecStalk z b) at h
    rw [hy] at h
    exact h
  rw [eq]
  have h := hη.image f.continuous
  rw [Set.image_univ, show Set.range f = Z.1 from component_support X Z,
    (isClosed_of_mem_irreducibleComponents _ Z.2).closure_eq] at h
  exact h

private theorem component_kernel_minimal (X : Scheme.{u}) (Z : irreducibleComponents X)
    (z : (componentIdeal X Z).subscheme) :
    componentStalkIdeal X Z z ∈ minimalPrimes
      (X.presheaf.stalk ((componentIdeal X Z).subschemeι z)) := by
  obtain ⟨p, hp, hg⟩ :=
    component_kernel_generic X Z z
  let x := (componentIdeal X Z).subschemeι z
  rw [← hp]
  refine ⟨⟨p.isPrime, bot_le⟩, ?_⟩
  intro q hq hqp
  let q' : PrimeSpectrum (X.presheaf.stalk x) := ⟨q, hq.1⟩
  have hspec : X.fromSpecStalk x q' ⤳ X.fromSpecStalk x p :=
    ((PrimeSpectrum.le_iff_specializes q' p).mp hqp).map (X.fromSpecStalk x).continuous
  have hsub : Z.1 ⊆ closure {X.fromSpecStalk x q'} := by
    rw [← hg.def]
    exact specializes_iff_closure_subset.mp hspec
  have heq : closure {X.fromSpecStalk x q'} = Z.1 :=
    subset_antisymm (Z.2.2 (isIrreducible_singleton.closure) hsub) hsub
  have hpoint : q' = p := (X.fromSpecStalk x).isEmbedding.injective
    ((show IsGenericPoint _ Z.1 from heq).eq hg)
  exact le_of_eq (congrArg PrimeSpectrum.asIdeal hpoint.symm)

private theorem scheme_component_stalks (X : Scheme.{u}) : ComponentStalks X := by
  refine ⟨component_kernel_minimal X, ?_⟩
  intro x p
  let p' : PrimeSpectrum (X.presheaf.stalk x) := ⟨p.1, p.2.isPrime⟩
  let y := X.fromSpecStalk x p'
  let Z : irreducibleComponents X :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  have hy : y ∈ Z.1 := mem_irreducibleComponent
  have hyx : y ⤳ x := by
    have hr : y ∈ Set.range (X.fromSpecStalk x) := ⟨p', rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact hr
  have hx : x ∈ Z.1 :=
    (closure_minimal (Set.singleton_subset_iff.mpr hy)
      (isClosed_of_mem_irreducibleComponents _ Z.2)) (specializes_iff_mem_closure.mp hyx)
  have hx' : x ∈ (componentIdeal X Z).support := by
    change x ∈ ((componentIdeal X Z).support : Set X)
    rw [← Scheme.IdealSheafData.range_subschemeι, component_support]
    exact hx
  let z : (componentIdeal X Z).subscheme := ⟨x, hx'⟩
  obtain ⟨q, hq, hg⟩ := component_kernel_generic X Z z
  have hqp : q ≤ p' := (PrimeSpectrum.le_iff_specializes _ _).mpr
    ((X.fromSpecStalk _).isEmbedding.isInducing.specializes_iff.mp (hg.specializes_iff_mem.mpr hy))
  have hpq : p.1 ≤ q.asIdeal := p.2.2 ⟨q.isPrime, bot_le⟩ hqp
  have hk : componentStalkIdeal X Z z = p.1 := hq.symm.trans (le_antisymm hqp hpq)
  refine ⟨Z, hx', hk, ⟨?_⟩⟩
  let f := (componentIdeal X Z).subschemeι
  let f' : (X.presheaf.stalk x : Type u) →+* ((componentIdeal X Z).subscheme.presheaf.stalk z : Type u) :=
    (f.stalkMap z).hom
  have hk' : RingHom.ker f' = p.1 := hk
  let e := RingHom.quotientKerEquivOfSurjective (f := f') (f.stalkMap_surjective z)
  exact (Ideal.quotEquivOfEq hk'.symm).trans e

private theorem solve_scheme : SchemeCriterion.{u} := by
  intro K _ X f _ _ _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hstalks := scheme_component_stalks X
  refine ⟨hstalks, ?_, ?_⟩
  · constructor
    · intro h x d hd
      exact (local_criterion _ d hd).1.mp (h x)
    · intro h x
      obtain ⟨d, hd⟩ := finite_local_dimension (X.presheaf.stalk x)
      exact (local_criterion _ d hd).1.mpr (h x d hd)
  · intro hCM x d hd p q hpq hall hpd hqd hI
    have hcomponent (r : minimalPrimes (X.presheaf.stalk x)) :
        componentCM (X.presheaf.stalk x) r := by
      obtain ⟨Z, hx, _, ⟨e⟩⟩ := hstalks.2 x r
      let z : (componentIdeal X Z).subscheme := ⟨x, hx⟩
      let : IsLocalRing (X.presheaf.stalk x ⧸ r.1) := quotientLocal _ _ r.2.isPrime.ne_top
      have hl : IsLocalRing ((componentIdeal X Z).subscheme.presheaf.stalk z) := inferInstance
      change (X.presheaf.stalk x ⧸ r.1) ≃+* ((componentIdeal X Z).subscheme.presheaf.stalk z) at e
      exact (cm_ringEquiv e).mpr (hCM Z z)
    obtain ⟨_, _, h⟩ := solve_local (X.presheaf.stalk x) d hd
    obtain ⟨_, _, ht⟩ := h p q hpq hall
    exact ht hI (hcomponent p) (hcomponent q) hpd hqd


private theorem cm_ufd_dim_le_two (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (hR : ringKrullDim R ≤ 2) : IsCohenMacaulayLocal R := by
  obtain ⟨d, hd⟩ := finite_local_dimension R
  have hd2 : d ≤ 2 := by rw [hd] at hR; exact_mod_cast hR
  let m := IsLocalRing.maximalIdeal R
  have hmheight : m.height = (d : ℕ∞) :=
    WithBot.coe_inj.mp ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)).trans hd)
  by_cases hzero : d = 0
  · exact ⟨[], by simp [hd, hzero], by simp, RingTheory.Sequence.IsRegular.nil R R⟩
  have hm : m ≠ ⊥ := by
    intro hm
    rw [hm, Ideal.height_bot] at hmheight
    exact hzero (by exact_mod_cast hmheight.symm)
  obtain ⟨a, ham, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨b, hb, hba⟩ := WfDvdMonoid.exists_irreducible_factor
    (show ¬ IsUnit a from ham) ha
  have hbm : b ∈ m := hb.not_isUnit
  have hbreg : IsSMulRegular R b := IsSMulRegular.of_ne_zero hb.ne_zero
  by_cases h1 : d = 1
  · have mem : ∀ r ∈ [b], r ∈ m := fun r hr => (List.mem_singleton.mp hr).symm ▸ hbm
    exact ⟨[b], by simp [hd, h1], mem,
      RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
        mem ((RingTheory.Sequence.isWeaklyRegular_singleton_iff R b).mpr hbreg)⟩
  have h2 : d = 2 := by omega
  let J : Ideal R := Ideal.span {b}
  have hJprime : J.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro he
      have h : (1 : R) ∈ J := he.symm ▸ Submodule.mem_top
      exact hb.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h))
    · intro a c hc
      exact (hb.prime.dvd_mul.mp (Ideal.mem_span_singleton.mp hc)).imp
        Ideal.mem_span_singleton.mpr Ideal.mem_span_singleton.mpr
  have hJle : J ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbm)
  have hJne : J ≠ m := by
    intro he
    let : J.IsPrime := hJprime
    have hmin : J ∈ J.minimalPrimes := ⟨⟨hJprime, le_rfl⟩, fun _ h _ => h.2⟩
    have hsmall := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J J hmin
    rw [he, hmheight, h2] at hsmall
    norm_num at hsmall
  obtain ⟨c, hcm, hcJ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hJle hJne)
  refine ⟨[b, c], by simp [hd, h2], ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with (rfl | hr)
    · exact hbm
    · exact (List.mem_singleton.mp hr).symm ▸ hcm
  · have mem : ∀ r ∈ [b, c], r ∈ m := fun r hr => by
      rcases List.mem_cons.mp hr with (rfl | hr)
      · exact hbm
      · exact (List.mem_singleton.mp hr).symm ▸ hcm
    apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R mem
    apply (RingTheory.Sequence.isWeaklyRegular_cons_iff R b [c]).mpr
    refine ⟨hbreg, ?_⟩
    let : J.IsPrime := hJprime
    have : IsDomain (R ⧸ J) := inferInstance
    have hj : b • (⊤ : Submodule R R) = J := by
      rw [← Submodule.ideal_span_singleton_smul]
      exact Ideal.mul_top J
    let e : QuotSMulTop b R ≃ₗ[R] R ⧸ J := Submodule.quotEquivOfEq _ _ hj
    apply (e.isWeaklyRegular_congr [c]).mpr
    apply (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
    intro a a' h
    change Ideal.Quotient.mk J c * a = Ideal.Quotient.mk J c * a' at h
    exact mul_left_cancel₀ (fun hc => hcJ (Ideal.Quotient.eq_zero_iff_mem.mp hc)) h

private theorem plane_cm (K : Type u) [Field K] :
    IsCohenMacaulayScheme (Spec (CommRingCat.of (Plane K))) := by
  intro x
  have : x.asIdeal.IsPrime := x.isPrime
  let R := Localization.AtPrime x.asIdeal
  have hdim : ringKrullDim (Plane K) = 2 := by
    simp [Plane, MvPolynomial.ringKrullDim_of_isNoetherianRing]
  have hR : ringKrullDim R ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal R, ← hdim]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  exact (cm_ringEquiv (Spec.stalkIso _ x).commRingCatIsoToRingEquiv).mpr
    (cm_ufd_dim_le_two R hR)

private theorem plane_surjections (K : Type u) [Field K] :
    Function.Surjective (leftPlane K) ∧ Function.Surjective (rightPlane K) := by
  have hl : (leftPlane K).comp (MvPolynomial.rename Sum.inl) = AlgHom.id K (Plane K) := by
    ext i
    simp [leftPlane]
  have hr : (rightPlane K).comp (MvPolynomial.rename Sum.inr) = AlgHom.id K (Plane K) := by
    ext i
    simp [rightPlane]
  exact ⟨fun x => ⟨MvPolynomial.rename Sum.inl x, DFunLike.congr_fun hl x⟩,
    fun x => ⟨MvPolynomial.rename Sum.inr x, DFunLike.congr_fun hr x⟩⟩

private theorem origin_restriction (K : Type u) [Field K] :
    ((MvPolynomial.constantCoeff : Plane K →+* K).comp (leftPlane K).toRingHom =
      (MvPolynomial.constantCoeff : Ambient K →+* K)) ∧
    ((MvPolynomial.constantCoeff : Plane K →+* K).comp (rightPlane K).toRingHom =
      (MvPolynomial.constantCoeff : Ambient K →+* K)) := by
  constructor <;> apply MvPolynomial.ringHom_ext
  · intro a; simp [leftPlane]
  · rintro (i | i) <;> simp [leftPlane]
  · intro a; simp [rightPlane]
  · rintro (i | i) <;> simp [rightPlane]

private theorem plane_intersection (K : Type u) [Field K] :
    RingHom.ker (leftPlane K).toRingHom ⊔ RingHom.ker (rightPlane K).toRingHom =
      RingHom.ker (MvPolynomial.constantCoeff : Ambient K →+* K) := by
  let J := RingHom.ker (leftPlane K).toRingHom ⊔ RingHom.ker (rightPlane K).toRingHom
  obtain ⟨hl, hr⟩ := origin_restriction K
  apply le_antisymm
  · apply sup_le
    · intro a ha
      change MvPolynomial.constantCoeff a = (0 : K)
      rw [← hl, RingHom.comp_apply, show (leftPlane K).toRingHom a = 0 from ha, map_zero]
    · intro a ha
      change MvPolynomial.constantCoeff a = (0 : K)
      rw [← hr, RingHom.comp_apply, show (rightPlane K).toRingHom a = 0 from ha, map_zero]
  · have h : Ideal.Quotient.mk J =
        ((Ideal.Quotient.mk J).comp MvPolynomial.C).comp MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rcases i with i | i
        · apply (show RingHom.ker (rightPlane K).toRingHom ≤ J from le_sup_right)
          change rightPlane K (MvPolynomial.X (.inl i)) = 0
          simp [rightPlane]
        · apply (show RingHom.ker (leftPlane K).toRingHom ≤ J from le_sup_left)
          change leftPlane K (MvPolynomial.X (.inr i)) = 0
          simp [leftPlane]
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [h, RingHom.comp_apply, show MvPolynomial.constantCoeff a = (0 : K) from ha, map_zero]

private theorem local_map_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (I : Ideal A) (J : Ideal B) [I.IsPrime] [J.IsPrime] (h : I = J.comap f) :
    Function.Surjective (Localization.localRingHom I J f h) := by
  intro w
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl w
  obtain ⟨x, hx⟩ := hf a
  obtain ⟨y, hy⟩ := hf b
  have hy' : y ∈ I.primeCompl := by
    change y ∉ I
    rw [h]
    change f y ∉ J
    rw [hy]
    exact b.2
  refine ⟨IsLocalization.mk' _ x ⟨y, hy'⟩, ?_⟩
  rw [Localization.localRingHom_mk', hx]
  congr

private theorem local_map_mk_eq_zero {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain B] (f : A →+* B)
    (I : Ideal A) (J : Ideal B) [I.IsPrime] [J.IsPrime] (h : I = J.comap f)
    (a : A) (s : I.primeCompl) :
    Localization.localRingHom I J f h (IsLocalization.mk' _ a s) = 0 ↔ f a = 0 := by
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff]
  exact ⟨fun ⟨t, ht⟩ => (mul_eq_zero.mp ht).resolve_left (fun ht0 => t.2 (ht0 ▸ J.zero_mem)),
    fun ha => ⟨1, by simp [ha]⟩⟩

private theorem min_primes_two {R : Type u} [CommRing R] (p q : Ideal R)
    (hp : p.IsPrime) (hq : q.IsPrime) (hpq : ¬ p ≤ q) (hqp : ¬ q ≤ p)
    (I : Ideal R) (hi : p ⊓ q = I) :
    I.minimalPrimes = {p, q} := by
  have hip : I ≤ p := hi.symm.le.trans inf_le_left
  have hiq : I ≤ q := hi.symm.le.trans inf_le_right
  have cover (r : Ideal R) (hr : r.IsPrime) (hir : I ≤ r) : p ≤ r ∨ q ≤ r :=
    hr.mul_le.mp (Ideal.mul_le_inf.trans (hi.le.trans hir))
  have hpm : p ∈ I.minimalPrimes :=
    ⟨⟨hp, hip⟩, fun r hr h => (cover r hr.1 hr.2).resolve_right (fun h' => hqp (h'.trans h))⟩
  have hqm : q ∈ I.minimalPrimes :=
    ⟨⟨hq, hiq⟩, fun r hr h => (cover r hr.1 hr.2).resolve_left (fun h' => hpq (h'.trans h))⟩
  ext r
  constructor
  · intro hr
    rcases cover r hr.isPrime hr.le with h | h
    · exact Or.inl (le_antisymm (hr.2 ⟨hp, hip⟩ h) h)
    · exact Or.inr (le_antisymm (hr.2 ⟨hq, hiq⟩ h) h)
  · intro hr
    rcases hr with (rfl | rfl)
    · exact hpm
    · exact hqm

private theorem plane_origin_height (K : Type u) [Field K] :
    (2 : ℕ∞) ≤ (RingHom.ker (MvPolynomial.constantCoeff : Plane K →+* K)).height := by
  let f : Plane K →ₐ[K] MvPolynomial Unit K :=
    MvPolynomial.aeval (fun i => if i = 0 then MvPolynomial.X () else 0)
  let m := RingHom.ker (MvPolynomial.constantCoeff : Plane K →+* K)
  let P := RingHom.ker f.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hcomp : (MvPolynomial.constantCoeff : MvPolynomial Unit K →+* K).comp f.toRingHom =
      (MvPolynomial.constantCoeff : Plane K →+* K) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f]
    · intro i; by_cases h : i = 0 <;> simp [f, h]
  have hP : P < m := by
    apply lt_of_le_of_ne
    · intro a ha
      change MvPolynomial.constantCoeff a = (0 : K)
      rw [← hcomp, RingHom.comp_apply, show f.toRingHom a = 0 from ha, map_zero]
    · intro he
      have h : MvPolynomial.X (0 : Fin 2) ∈ P := he ▸ (show MvPolynomial.X (0 : Fin 2) ∈ m from by
        change MvPolynomial.constantCoeff (MvPolynomial.X (0 : Fin 2)) = (0 : K)
        simp)
      change f (MvPolynomial.X (0 : Fin 2)) = 0 at h
      simp [f] at h
  have hbot : (⊥ : Ideal (Plane K)) < P := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have h : MvPolynomial.X (1 : Fin 2) ∈ P := by
      change f (MvPolynomial.X (1 : Fin 2)) = 0
      simp [f]
    rw [he, Submodule.mem_bot] at h
    exact MvPolynomial.X_ne_zero _ h
  have h1 : (1 : ℕ∞) ≤ P.height := by
    apply (ENat.add_one_le_iff (m := 0) (by simp)).mpr
    simpa [Ideal.height_bot] using Ideal.height_strict_mono_of_isPrime hbot
  have h2 : (1 : ℕ∞) < m.height := h1.trans_lt (Ideal.height_strict_mono_of_isPrime hP)
  exact (ENat.add_one_le_iff (m := 1) (by simp)).mpr h2

private theorem nonzero_quotient_depth (R : Type u) [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I.IsPrime) (hnot : I ≠ IsLocalRing.maximalIdeal R) :
    depthOfQuotient R I hI.ne_top 1 := by
  let Q := R ⧸ I
  let : IsLocalRing Q := quotientLocal R I hI.ne_top
  let : I.IsPrime := hI
  let m := IsLocalRing.maximalIdeal R
  have hle : I ≤ m := IsLocalRing.le_maximalIdeal hI.ne_top
  obtain ⟨x, hx, hxI⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hnot)
  have hm : Ideal.Quotient.mk I x ∈ IsLocalRing.maximalIdeal Q := by
    change ¬ IsUnit (Ideal.Quotient.mk I x)
    intro hu
    have he : (IsLocalRing.maximalIdeal Q).comap (Ideal.Quotient.mk I) = m :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ (K := IsLocalRing.maximalIdeal Q)
        Ideal.Quotient.mk_surjective)
    have hmem : x ∈ (IsLocalRing.maximalIdeal Q).comap (Ideal.Quotient.mk I) := he.symm ▸ hx
    exact hmem hu
  have hreg : IsSMulRegular Q (Ideal.Quotient.mk I x) :=
    IsSMulRegular.of_ne_zero (fun h => hxI (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have mem : ∀ r ∈ [Ideal.Quotient.mk I x], r ∈ IsLocalRing.maximalIdeal Q :=
    fun r hr => (List.mem_singleton.mp hr).symm ▸ hm
  exact ⟨[Ideal.Quotient.mk I x], rfl, mem,
    RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal Q
      mem ((RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr hreg)⟩

private theorem ker_ne_max_of_dim {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] (f : R →+* S) (hf : Function.Surjective f)
    (hS : (2 : WithBot ℕ∞) ≤ ringKrullDim S) :
    RingHom.ker f ≠ IsLocalRing.maximalIdeal R := by
  intro he
  have h := ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := f) hf)
  rw [he] at h
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  have : ringKrullDim (R ⧸ IsLocalRing.maximalIdeal R) = 0 := by simp
  rw [this] at h
  norm_num [← h] at hS

private theorem two_branch_nonCM (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsReduced R] (P Q : Ideal R)
    (hP : P.IsPrime) (hQ : Q.IsPrime) (hneP : P ≠ IsLocalRing.maximalIdeal R)
    (hneQ : Q ≠ IsLocalRing.maximalIdeal R) (hPQ : P ⊓ Q = ⊥)
    (hsum : P ⊔ Q = IsLocalRing.maximalIdeal R)
    (hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim R) :
    ¬ IsCohenMacaulayLocal R := by
  have hmin : minimalPrimes R = {P, Q} := min_primes_two (R := R) P Q hP hQ
    (fun h => hneQ ((sup_eq_right.mpr h).symm.trans hsum))
    (fun h => hneP ((sup_eq_left.mpr h).symm.trans hsum)) ⊥ hPQ
  let p : minimalPrimes R := ⟨P, hmin.symm ▸ (show P ∈ ({P, Q} : Set (Ideal R)) from by simp)⟩
  let q : minimalPrimes R := ⟨Q, hmin.symm ▸ (show Q ∈ ({P, Q} : Set (Ideal R)) from by simp)⟩
  have hne : p ≠ q := by
    intro h
    have he : P = Q := congrArg Subtype.val h
    exact hneQ (by simpa only [he, sup_idem] using hsum)
  have hall (r : minimalPrimes R) : r = p ∨ r = q := by
    have hr := (Set.ext_iff.mp hmin r.1).mp r.2
    rcases Set.mem_insert_iff.mp hr with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h))
  have hB : Subsingleton (Ext (residue R) (componentSequence R).X₂ 0) := by
    apply components_ext_vanishes
    intro r
    rcases hall r with h | h <;> subst r
    · exact (quotient_depth_iff R P hP.ne_top 1).mp (nonzero_quotient_depth R P hP hneP) 0 (by omega)
    · exact (quotient_depth_iff R Q hQ.ne_top 1).mp (nonzero_quotient_depth R Q hQ hneQ) 0 (by omega)
  obtain ⟨d, hd⟩ := finite_local_dimension R
  have hd2 : 1 < d := by
    rw [hd] at hdim
    have : 2 ≤ d := by exact_mod_cast hdim
    omega
  intro hcm
  have hsurj := ((local_criterion R d hd).1.mp hcm).2 0 hd2
  have hC : Subsingleton (Ext (residue R) (componentSequence R).X₃ 0) := by
    apply subsingleton_of_forall_eq 0
    intro c
    obtain ⟨b, rfl⟩ := hsurj c
    rw [hB.elim b 0, map_zero]
  let e := (Submodule.quotEquivOfEq _ _ (intersection_kernel R p q hall).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (intersection_surjective R p q hne))
  have hE := (ext_vanishes_of_linearEquiv R e 0).mp hC
  change Subsingleton (Ext (residue R) (ModuleCat.of R (R ⧸ (P ⊔ Q))) 0) at hE
  rw [hsum] at hE
  have hid : Ext.mk₀ (𝟙 (residue R)) = 0 := hE.elim _ _
  have he : (𝟙 (residue R)) = 0 := (Ext.mk₀_eq_zero_iff _).mp hid
  exact one_ne_zero (congrArg (fun f : residue R ⟶ residue R => f (1 : R ⧸ IsLocalRing.maximalIdeal R)) he)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem union_not_cm (K : Type u) [Field K] :
    ¬ IsCohenMacaulayScheme (Spec (CommRingCat.of (Ambient K ⧸ planeUnionIdeal K))) := by
  let A := Ambient K
  let B := Plane K
  let J := planeUnionIdeal K
  let T := A ⧸ J
  let f := Ideal.Quotient.lift J (leftPlane K).toRingHom fun _ ha => ha.1
  let g := Ideal.Quotient.lift J (rightPlane K).toRingHom fun _ ha => ha.2
  let D := (MvPolynomial.constantCoeff : B →+* K)
  let m := RingHom.ker (D.comp f)
  let n := RingHom.ker D
  have hf : Function.Surjective f :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ (plane_surjections K).1
  have hg : Function.Surjective g :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ (plane_surjections K).2
  have hfg : D.comp f = D.comp g := by
    apply RingHom.ext
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) a
    change (D.comp (leftPlane K).toRingHom) a = (D.comp (rightPlane K).toRingHom) a
    rw [(origin_restriction K).1, (origin_restriction K).2]
  have : m.IsPrime := RingHom.ker_isPrime _
  have : n.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime m
  let S := Localization.AtPrime n
  let : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime m))
  let : CommRing S := inferInstanceAs (CommRing (Localization.AtPrime n))
  have : IsLocalRing R := inferInstanceAs (IsLocalRing (Localization.AtPrime m))
  have : IsLocalRing S := inferInstanceAs (IsLocalRing (Localization.AtPrime n))
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Localization.AtPrime m))
  have : IsDomain S := inferInstanceAs (IsDomain (Localization.AtPrime n))
  have hm_f : m = n.comap f := rfl
  have hm_g : m = n.comap g := congrArg RingHom.ker hfg
  let F : R →+* S := Localization.localRingHom m n f hm_f
  let G : R →+* S := Localization.localRingHom m n g hm_g
  have Fs : Function.Surjective F := local_map_surjective f hf m n hm_f
  have Gs : Function.Surjective G := local_map_surjective g hg m n hm_g
  let P := RingHom.ker F
  let Q := RingHom.ker G
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have hPQ : P ⊓ Q = ⊥ := by
    apply bot_unique
    rintro a ⟨ha, hb⟩
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl a
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) t
    have ht : Ideal.Quotient.mk J u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      ⟨(local_map_mk_eq_zero f m n hm_f _ s).mp ha,
        (local_map_mk_eq_zero g m n hm_g _ s).mp hb⟩
    change IsLocalization.mk' R (Ideal.Quotient.mk J u) s = 0
    rw [ht, IsLocalization.mk'_zero]
  have rred : _root_.IsReduced R := by
    refine ⟨fun a ha => ?_⟩
    have ham : a ∈ P ⊓ Q := ⟨(ha.map F).eq_zero, (ha.map G).eq_zero⟩
    rwa [hPQ, Submodule.mem_bot] at ham
  have hsum : P ⊔ Q = IsLocalRing.maximalIdeal R := by
    apply le_antisymm (sup_le (IsLocalRing.le_maximalIdeal hP.ne_top)
      (IsLocalRing.le_maximalIdeal hQ.ne_top))
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m R, Ideal.map_le_iff_le_comap]
    intro t ht
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) t
    have hu : u ∈ RingHom.ker (MvPolynomial.constantCoeff : A →+* K) := by
      change (D.comp f) (Ideal.Quotient.mk J u) = 0 at ht
      change (D.comp (leftPlane K).toRingHom) u = 0 at ht
      rwa [(origin_restriction K).1] at ht
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ((plane_intersection K).symm ▸ hu)
    change algebraMap T R (Ideal.Quotient.mk J (a + b)) ∈ P ⊔ Q
    rw [(Ideal.Quotient.mk J).map_add, (algebraMap T R).map_add]
    apply Submodule.mem_sup.mpr
    refine ⟨_, ?_, _, ?_, rfl⟩
    · change F (algebraMap T R (Ideal.Quotient.mk J a)) = 0
      exact (Localization.localRingHom_to_map m n f hm_f (Ideal.Quotient.mk J a)).trans
        (by rw [show f (Ideal.Quotient.mk J a) = 0 from ha, map_zero])
    · change G (algebraMap T R (Ideal.Quotient.mk J b)) = 0
      exact (Localization.localRingHom_to_map m n g hm_g (Ideal.Quotient.mk J b)).trans
        (by rw [show g (Ideal.Quotient.mk J b) = 0 from hb, map_zero])
  have hS : (2 : WithBot ℕ∞) ≤ ringKrullDim S := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height n S]
    change ((2 : ℕ∞) : WithBot ℕ∞) ≤ (n.height : WithBot ℕ∞)
    exact WithBot.coe_le_coe.mpr (plane_origin_height K)
  have hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim R := hS.trans
    (ringKrullDim_le_of_surjective F Fs)
  intro hc
  let x : Spec (CommRingCat.of T) := ⟨m, inferInstance⟩
  have hcm : IsCohenMacaulayLocal R :=
    (cm_ringEquiv (Spec.stalkIso _ x).commRingCatIsoToRingEquiv).mp (hc x)
  exact two_branch_nonCM R P Q hP hQ (ker_ne_max_of_dim F Fs hS) (ker_ne_max_of_dim G Gs hS)
    hPQ hsum hdim hcm

private theorem planes_transverse (K : Type u) [Field K] :
    Function.Bijective (fun v : (Fin 2 → K) × (Fin 2 → K) =>
      planeTangent K (leftPlane K) v.1 + planeTangent K (rightPlane K) v.2) := by
  have ev (v : (Fin 2 → K) × (Fin 2 → K)) :
      planeTangent K (leftPlane K) v.1 + planeTangent K (rightPlane K) v.2 =
        Sum.elim v.1 v.2 := by
    funext i
    rcases i with (i | i) <;> simp [planeTangent, leftPlane, rightPlane]
  constructor
  · intro v w h
    change planeTangent K (leftPlane K) v.1 + planeTangent K (rightPlane K) v.2 =
      planeTangent K (leftPlane K) w.1 + planeTangent K (rightPlane K) w.2 at h
    rw [ev, ev] at h
    exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))
  · intro t
    refine ⟨(t ∘ Sum.inl, t ∘ Sum.inr), ?_⟩
    calc
      _ = Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) := ev (t ∘ Sum.inl, t ∘ Sum.inr)
      _ = t := by funext i; cases i <;> rfl

private theorem coordinate_minimal_primes (K : Type u) [Field K] :
    (planeUnionIdeal K).minimalPrimes =
      {RingHom.ker (leftPlane K).toRingHom, RingHom.ker (rightPlane K).toRingHom} := by
  refine min_primes_two _ _ (RingHom.ker_isPrime _) (RingHom.ker_isPrime _) ?_ ?_ _ rfl
  · intro h
    have hh := h (show MvPolynomial.X (.inr (0 : Fin 2)) ∈
        RingHom.ker (leftPlane K).toRingHom by change leftPlane K _ = 0; simp [leftPlane])
    change rightPlane K (MvPolynomial.X (.inr (0 : Fin 2))) = 0 at hh
    simp [rightPlane] at hh
  · intro h
    have hh := h (show MvPolynomial.X (.inl (0 : Fin 2)) ∈
        RingHom.ker (rightPlane K).toRingHom by change rightPlane K _ = 0; simp [rightPlane])
    change leftPlane K (MvPolynomial.X (.inl (0 : Fin 2))) = 0 at hh
    simp [leftPlane] at hh

private theorem solve_transverse : TransverseExample.{u} := by
  intro K _
  obtain ⟨hl, hr⟩ := plane_surjections K
  have : _root_.IsReduced (Ambient K ⧸ planeUnionIdeal K) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp
      ((RingHom.ker_isPrime (leftPlane K).toRingHom).isRadical.inf
        (RingHom.ker_isPrime (rightPlane K).toRingHom).isRadical)
  exact ⟨hl, hr, planes_transverse K, plane_intersection K, coordinate_minimal_primes K, plane_cm K, inferInstance, union_not_cm K⟩

theorem OMA.solution : type_of% @OMA.S_mo_301880.main := by
  exact ⟨solve_local, solve_scheme, solve_transverse⟩
