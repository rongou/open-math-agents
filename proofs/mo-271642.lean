import OMAStatements.S_mo_271642

/- Crux. For every commutative ring R that is both regular and local, every ideal I of R,
   and every natural number n, if I.spanFinrank ≤ n and (n : ℕ∞) ≤ I.height,
   then for every ideal p of R that is an associated prime of the R-module R ⧸ I,
   p.height ≤ (n : ℕ∞). -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OMA.S_mo_271642

private lemma goodPointOnComponent {Z : Type*} [TopologicalSpace Z] [JacobsonSpace Z]
    {good : Z → Prop} (W : IrreducibleCloseds Z) (hW : IsMax W)
    (hcodim : ∀ T : IrreducibleCloseds Z,
      (T : Set Z) ⊆ closure {p | IsClosed ({p} : Set Z) ∧ ¬ good p} → 2 ≤ Order.coheight T)
    {U : Set Z} (hU : IsOpen U) (hWU : ((W : Set Z) ∩ U).Nonempty) :
    ∃ p ∈ (W : Set Z) ∩ U, IsClosed ({p} : Set Z) ∧ good p := by
  classical
  let bad : Set Z := {p | IsClosed ({p} : Set Z) ∧ ¬ good p}
  have hnot : ¬ (W : Set Z) ⊆ closure bad := by
    intro h
    have := hcodim W h
    rw [Order.coheight_eq_zero.mpr hW] at this
    norm_num at this
  obtain ⟨p, hpW, hpbad⟩ := Set.not_subset.mp hnot
  have hopen : IsOpen (closure bad)ᶜ := isClosed_closure.isOpen_compl
  have hne : ((W : Set Z) ∩ (U ∩ (closure bad)ᶜ)).Nonempty :=
    W.isIrreducible.isPreirreducible U _ hU hopen hWU ⟨p, hpW, hpbad⟩
  obtain ⟨q, hq, hclosed⟩ := nonempty_inter_closedPoints hne
    (W.isClosed.isLocallyClosed.inter (hU.inter hopen).isLocallyClosed)
  refine ⟨q, ⟨hq.1, hq.2.1⟩, hclosed, ?_⟩
  by_contra hqbad
  exact hq.2.2 (subset_closure ⟨hclosed, hqbad⟩)

private lemma supportJacobs {X : Scheme} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [Smooth π] (I : X.IdealSheafData) : JacobsonSpace I.supportSet := by
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace π
  exact JacobsonSpace.of_isClosedEmbedding I.isClosed_supportSet.isClosedEmbedding_subtypeVal

open IsLocalRing Ideal

private lemma regularQuotientSingleton {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) ∧
      ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) + 1 ≤ ringKrullDim R := by
  classical
  let m := maximalIdeal R
  let k := ResidueField R
  let S := R ⧸ Ideal.span ({x} : Set R)
  haveI : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  haveI : IsLocalRing S := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  let y : CotangentSpace R := m.toCotangent ⟨x, hx⟩
  have hy : y ≠ 0 := by simpa [y, Ideal.toCotangent_eq_zero] using hx2
  have hind : LinearIndepOn k id ({y} : Set (CotangentSpace R)) := by
    exact LinearIndepOn.singleton hy
  let b := Module.Basis.extend hind
  obtain ⟨i, hi⟩ : y ∈ Set.range b := by
    rw [Module.Basis.range_extend]
    exact Module.Basis.subset_extend hind (by simp)
  choose a ha using fun j ↦ m.toCotangent_surjective (b j)
  let a' (j : _) : R := if j = i then x else (a j).1
  let aM (j : _) : m := if j = i then ⟨x, hx⟩ else a j
  have haM (j : _) : m.toCotangent (aM j) = b j := by
    by_cases h : j = i
    · subst j
      simpa [aM, y] using hi.symm
    · simpa [aM, h] using ha j
  have hspan' : Submodule.span R (Set.range aM) = ⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, show m.toCotangent ∘ aM = ⇑b from funext haM]
    exact b.span_eq
  have hm : Ideal.span (Set.range a') = m := by
    have e := congrArg (Submodule.map m.subtype) hspan'
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at e
    convert e using 1
    congr 1
    exact congrArg Set.range (funext fun j => by
      by_cases h : j = i <;> simp [a', aM, h, Function.comp_def])
  let f : R →+* S := Ideal.Quotient.mk _
  have hf : (maximalIdeal S) = Ideal.span (Set.range (f ∘ a')) := by
    rw [Set.range_comp, ← Ideal.map_span, hm]
    exact (IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective).symm
  let c (j : {j // j ≠ i}) : S := f (a' j.1)
  have hfc : Ideal.span (Set.range (f ∘ a')) = Ideal.span (Set.range c) := by
    apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono ?_)
    · rintro _ ⟨j, rfl⟩
      by_cases h : j = i
      · subst j
        have : f (a' i) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          simpa [a'] using (Ideal.subset_span (Set.mem_singleton x))
        simp [this]
      · exact Ideal.subset_span ⟨⟨j, h⟩, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
  haveI := Module.Finite.finite_basis b
  letI : Fintype (hind.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have hgen : (maximalIdeal S).spanFinrank ≤ Fintype.card {j // j ≠ i} := by
    rw [hf, hfc]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range c)).trans
      (by simpa [Set.image_univ] using (Set.ncard_image_le (f := c) (s := Set.univ)))
  have hd : ringKrullDim R = (Fintype.card (hind.extend (Set.subset_univ _)) : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    norm_cast
    exact Module.finrank_eq_card_basis b
  have hdim := Ideal.height_le_ringKrullDim_quotient_add_one (p := m) hx
  rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hdim
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hgen
  have hpos : 0 < Fintype.card (hind.extend (Set.subset_univ _)) := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard : Fintype.card (hind.extend (Set.subset_univ _)) - 1 + 1 = _ :=
    Nat.sub_add_cancel hpos
  let d := Fintype.card (hind.extend (Set.subset_univ _)) - 1
  have hd' : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by rw [hd, hcard]
  have hds : (d : WithBot ℕ∞) ≤ ringKrullDim S := by
    have hdle : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S + 1 := hd' ▸ hdim
    cases hS : ringKrullDim S with
    | bot => exact (ringKrullDim_ne_bot hS).elim
    | coe e =>
      have hv : ((d : ℕ∞) + 1) ≤ e + 1 := by
        change (↑((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ _ at hdle
        rw [hS] at hdle
        simpa only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe,
          Nat.cast_add, Nat.cast_one] using hdle
      exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right (by simp)).mp hv)
  have hreg : IsRegularLocalRing S := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S
    ((show ((maximalIdeal S).spanFinrank : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) by exact_mod_cast hgen).trans hds)
  refine ⟨hreg, ?_⟩
  letI := hreg
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hd']
  exact_mod_cast (Nat.add_le_add_right hgen 1)

private lemma regularLocalDomainOfRank (n : ℕ) (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (hn : (maximalIdeal R).spanFinrank = n) : IsDomain R := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    let m := maximalIdeal R
    by_cases hnz : n = 0
    · have hm : m = ⊥ := (Submodule.spanFinrank_eq_zero_iff_eq_bot
        m.fg_of_isNoetherianRing).mp (hn.trans hnz)
      exact IsField.isDomain ((IsLocalRing.isField_iff_maximalIdeal_eq (R := R)).mpr hm)
    have hmne : m ≠ ⊥ := by
      intro he
      exact hnz (hn.symm.trans ((Submodule.spanFinrank_eq_zero_iff_eq_bot
        m.fg_of_isNoetherianRing).mpr he))
    have hm2 : ¬ m ≤ m ^ 2 := by
      intro h
      apply hmne
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m m.fg_of_isNoetherianRing
      · simpa [pow_two, Ideal.smul_eq_mul] using h
      · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    have hmin : m ∉ minimalPrimes R := by
      intro h
      have he : ((maximalIdeal R).height : WithBot ℕ∞) = 0 := by
        exact_mod_cast (Ideal.height_eq_zero_iff.mpr h)
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsRegularLocalRing.spanFinrank_maximalIdeal,
        hn] at he
      exact hnz (by exact_mod_cast he)
    let E := insert (m ^ 2) (minimalPrimes R)
    have hE : E.Finite := (minimalPrimes.finite_of_isNoetherianRing R).insert _
    have havoid : ¬ (m : Set R) ⊆ ⋃ p ∈ E, (p : Set R) := by
      intro h
      obtain ⟨p, hp, hmp⟩ := (Ideal.subset_union_prime_finite (f := id) hE
        (m ^ 2) (m ^ 2) (by
          intro p hp hne _
          exact (show p ∈ minimalPrimes R from (Set.mem_insert_iff.mp hp).resolve_left hne).isPrime)).mp h
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact hm2 hmp
      · exact hmin ((le_antisymm hmp
          (IsLocalRing.le_maximalIdeal hp.isPrime.ne_top)) ▸ hp)
    obtain ⟨x, hx, hxa⟩ := Set.not_subset.mp havoid
    have hxa' (p : Ideal R) (hp : p ∈ E) : x ∉ p := by
      intro hh
      exact hxa (Set.mem_iUnion₂.mpr ⟨p, hp, hh⟩)
    have hx₂ : x ∉ m ^ 2 := hxa' _ (Set.mem_insert _ _)
    let J := Ideal.span ({x} : Set R)
    obtain ⟨hS, hdS⟩ := regularQuotientSingleton hx hx₂
    letI : IsRegularLocalRing (R ⧸ J) := hS
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ J),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn] at hdS
    have hlt : (maximalIdeal (R ⧸ J)).spanFinrank < n := by
      exact Nat.lt_of_succ_le (by exact_mod_cast hdS)
    letI : IsDomain (R ⧸ J) := ih _ hlt (R ⧸ J) rfl
    letI : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
    obtain ⟨p, hp, hpJ⟩ := Ideal.exists_minimalPrimes_le (J := J) bot_le
    have hxp : x ∉ p := hxa' p (Set.mem_insert_of_mem _ hp)
    have hpbot : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J p p.fg_of_isNoetherianRing
      · intro y hy
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hpJ hy)
        have hz' : x * z = y := hz.symm
        have hzm : z ∈ p := (hp.isPrime.mem_or_mem (hz' ▸ hy)).resolve_left hxp
        rw [Ideal.smul_eq_mul]
        exact Ideal.mem_span_singleton_mul.mpr ⟨z, hzm, hz'⟩
      · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
        exact (m.span_singleton_le_iff_mem).mpr hx
    letI : (⊥ : Ideal R).IsPrime := hpbot ▸ hp.isPrime
    exact IsDomain.of_bot_isPrime R

open RingTheory.Sequence Pointwise

private lemma regularLocalSequenceOfRank (n : ℕ) (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (hn : (maximalIdeal R).spanFinrank = n) :
    ∃ rs : List R, rs.length = n ∧ (∀ x ∈ rs, x ∈ maximalIdeal R) ∧
      IsRegular R rs := by
  haveI := regularLocalDomainOfRank n R hn
  have hw : ∃ rs : List R, rs.length = n ∧ (∀ x ∈ rs, x ∈ maximalIdeal R) ∧
      IsWeaklyRegular R rs := by
    clear this
    induction n using Nat.strong_induction_on generalizing R with
    | h n ih =>
      by_cases hnz : n = 0
      · exact ⟨[], hnz.symm, by simp, IsWeaklyRegular.nil R R⟩
      let m := maximalIdeal R
      have hmne : m ≠ ⊥ := by
        intro he
        exact hnz (hn.symm.trans ((Submodule.spanFinrank_eq_zero_iff_eq_bot
          m.fg_of_isNoetherianRing).mpr he))
      have hm2 : ¬ m ≤ m ^ 2 := by
        intro h
        apply hmne
        apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m m.fg_of_isNoetherianRing
        · simpa [pow_two, Ideal.smul_eq_mul] using h
        · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
      obtain ⟨x, hx, hx₂⟩ := Set.not_subset.mp hm2
      let J := Ideal.span ({x} : Set R)
      let S := R ⧸ J
      obtain ⟨hS, hdS⟩ := regularQuotientSingleton hx hx₂
      letI : IsRegularLocalRing S := hS
      have hmS : (maximalIdeal S).spanFinrank + 1 = n := by
        apply le_antisymm
        · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S),
            ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn] at hdS
          exact_mod_cast hdS
        · have e := Ideal.height_le_ringKrullDim_quotient_add_one (p := maximalIdeal R) hx
          rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
            ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S),
            ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn] at e
          exact_mod_cast e
      obtain ⟨rs, hlen, hmem, hrs⟩ := ih _ (by omega) S rfl
      let f := Ideal.Quotient.mk J
      let lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
      have hlift : ∀ y, f (lift y) = y :=
        Function.rightInverse_surjInv (Ideal.Quotient.mk_surjective (I := J))
      let ls := rs.map lift
      have hls : ls.map f = rs := by simp [ls, List.map_map, Function.comp_def, hlift]
      refine ⟨x :: ls, by simp [ls, hlen, hmS], ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        have hcomap : (maximalIdeal S).comap f = m :=
          haveI := IsLocalHom.of_surjective f (Ideal.Quotient.mk_surjective (I := J))
          IsLocalRing.maximalIdeal_comap f
        change lift z ∈ m
        rw [← hcomap, Ideal.mem_comap, hlift]
        exact hmem z hz
      · apply (isWeaklyRegular_cons_iff R x ls).mpr
        haveI := regularLocalDomainOfRank n R hn
        refine ⟨?_, ?_⟩
        · exact (isSMulRegular_iff_right_eq_zero_of_smul).mpr fun y hy =>
            (mul_eq_zero.mp hy).resolve_left (fun h => hx₂ (h ▸ (m ^ 2).zero_mem))
        · have e : QuotSMulTop x R ≃ₗ[R] S :=
            Submodule.quotEquivOfEq _ _ (by
              rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
          apply (e.isWeaklyRegular_congr ls).mpr
          exact (isWeaklyRegular_map_algebraMap_iff S S ls).mp (hls.symm ▸ hrs)
  obtain ⟨rs, hl, hm, hr⟩ := hw
  refine ⟨rs, hl, hm, hr, fun h ↦ (maximalIdeal.isMaximal R).ne_top ?_⟩
  have hp : Ideal.ofList rs ≤ maximalIdeal R := Ideal.span_le.mpr hm
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  exact top_le_iff.mp (h ▸ hp)

open Ideal Module

private lemma radical_of_associated_localizations {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R)
    (h : ∀ p : Ideal R, ∀ hp : p ∈ associatedPrimes R (R ⧸ I),
      letI : p.IsPrime := hp.isPrime
      (I.map (algebraMap R (Localization.AtPrime p))).IsRadical) : I.IsRadical := by
  intro x hx
  obtain ⟨n, hx⟩ := hx
  by_contra hxi
  have hq : Ideal.Quotient.mk I x ≠ 0 := fun hq ↦ hxi (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  obtain ⟨p, hp, hxsub⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing R (Ideal.Quotient.mk I x) hq
  letI : p.IsPrime := hp.isPrime
  let f := algebraMap R (Localization.AtPrime p)
  have hx' : f x ∈ I.map f := (h p hp) (show f x ∈ (I.map f).radical from ⟨n, by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem f hx⟩)
  obtain ⟨s, hsp, hs⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl
    (Localization.AtPrime p) I x).mp hx'
  exact hsp (hxsub (by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk I (s * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs))

open Ideal IsLocalRing

private lemma smoothQuotient_conormal {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (m I : Ideal R) (hI : I ≤ m) [Algebra.FormallySmooth k (R ⧸ I)] :
    I ⊓ m ^ 2 = m * I := by
  let K := m * I
  have hKI : K ≤ I := Ideal.mul_le_right
  let f := Ideal.Quotient.mkₐ k K
  let g := Ideal.Quotient.mkₐ k I
  let q := Ideal.Quotient.factorₐ k hKI
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hKI
  have hker : RingHom.ker q = I.map f := Ideal.Quotient.factor_ker hKI
  have hkernil : IsNilpotent (RingHom.ker q) := by
    refine ⟨2, ?_⟩
    rw [hker, ← Ideal.map_pow]
    exact le_antisymm ((Ideal.map_le_iff_le_comap).mpr
      (by
        change I ^ 2 ≤ Ideal.comap (Ideal.Quotient.mk K) ⊥
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, pow_two]
        exact Ideal.mul_mono hI le_rfl)) bot_le
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k _) q hq hkernil
  have hqs (a : R ⧸ I) : q (s a) = a :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) q hq hkernil a
  have diff (a : R) : f a - s (g a) ∈ I.map f := by
    rw [← hker, RingHom.mem_ker, map_sub, hqs]
    exact sub_self _
  have annihilate (a b : R ⧸ K) (ha : a ∈ m.map f) (hb : b ∈ I.map f) : a * b = 0 := by
    have e : m.map f * I.map f = (⊥ : Ideal (R ⧸ K)) := by
      rw [← Ideal.map_mul]
      exact le_antisymm ((Ideal.map_le_iff_le_comap).mpr
        (by
          change K ≤ Ideal.comap (Ideal.Quotient.mk K) ⊥
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker])) bot_le
    have hm := Ideal.mul_mem_mul ha hb
    rwa [e, Ideal.mem_bot] at hm
  have agree (a : R) (ha : a ∈ m ^ 2) : f a = s (g a) := by
    rw [pow_two] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb
      have hfa : f a ∈ m.map f := Ideal.mem_map_of_mem f ha
      have hfb : f b ∈ m.map f := Ideal.mem_map_of_mem f hb
      have hsa : s (g a) ∈ m.map f := by
        rw [show s (g a) = f a - (f a - s (g a)) by ring]
        exact (m.map f).sub_mem hfa (Ideal.map_mono hI (diff a))
      have e₁ := annihilate (f b) (f a - s (g a)) hfb (diff a)
      have e₂ := annihilate (s (g a)) (f b - s (g b)) hsa (diff b)
      simp only [map_mul]
      linear_combination e₁ + e₂
    · intro a b ha hb
      simp [map_add, ha, hb]
  apply le_antisymm
  · intro a ha
    have hs := agree a ha.2
    change f a = s (g a) at hs
    rw [show g a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha.1, map_zero] at hs
    exact Ideal.Quotient.eq_zero_iff_mem.mp hs
  · exact le_inf Ideal.mul_le_right (by rw [pow_two]; exact Ideal.mul_mono le_rfl hI)

private lemma sum_conormal {R : Type*} [CommRing R] (m I J : Ideal R)
    (hI : I ⊓ m ^ 2 = m * I) (hJ : J ⊓ m ^ 2 = m * J)
    (htrans : (I ⊔ m ^ 2) ⊓ (J ⊔ m ^ 2) = m ^ 2) :
    (I ⊔ J) ⊓ m ^ 2 = m * (I ⊔ J) := by
  rw [Ideal.mul_sup]
  apply le_antisymm
  · intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha.1
    have hx₂ : x ∈ m ^ 2 := by
      rw [← htrans]
      exact ⟨(le_sup_left : I ≤ I ⊔ m ^ 2) hx, Submodule.mem_sup.mpr ⟨-y, J.neg_mem hy, x + y, ha.2, by ring⟩⟩
    have hy₂ : y ∈ m ^ 2 := by
      rw [show y = x + y - x by ring]
      exact (m ^ 2).sub_mem ha.2 hx₂
    refine Submodule.mem_sup.mpr ⟨x, ?_, y, ?_, rfl⟩
    · rw [← hI]; exact ⟨hx, hx₂⟩
    · rw [← hJ]; exact ⟨hy, hy₂⟩
  · rw [← hI, ← hJ]
    exact sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)

open CategoryTheory Abelian RingTheory.Sequence Ideal LinearMap TensorProduct IsLocalRing
open Module


private lemma vanishingAfterRegular {R : Type*} [CommRing R]
    (N M : ModuleCat R) (x : R) (hx : IsSMulRegular M x) (d : ℕ)
    (h : ∀ i < d + 1, Subsingleton (Ext N M i)) :
    ∀ i < d, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i) := by
  intro i hi
  have zero₁ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h i (by omega))
  have zero₂ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h (i + 1) (by omega))
  exact AddCommGrpCat.subsingleton_of_isZero <|
    ShortComplex.Exact.isZero_of_both_zeros
      (Ext.covariant_sequence_exact₃' N hx.smulShortComplex_shortExact i (i + 1) rfl)
      (zero₁.eq_zero_of_src _) (zero₂.eq_zero_of_tgt _)

private lemma subsingletonExtTransfer {R : Type*} [CommRing R]
    {N M M' : ModuleCat R} (e : M ≅ M') (i : ℕ)
    (h : Subsingleton (Ext N M' i)) : Subsingleton (Ext N M i) := by
  refine ⟨fun a b => ?_⟩
  have h' := h.elim (a.comp (Ext.mk₀ e.hom) (Nat.add_zero i))
    (b.comp (Ext.mk₀ e.hom) (Nat.add_zero i))
  have hh := congrArg (fun c : Ext N M' i => c.comp (Ext.mk₀ e.inv) (Nat.add_zero i)) h'
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
    Ext.comp_mk₀_id] using hh

private lemma vanishingAfterSequence {R : Type*} [CommRing R]
    (N M : ModuleCat R) (rs : List R) (hreg : IsWeaklyRegular M rs) (d : ℕ)
    (h : ∀ i < d + rs.length, Subsingleton (Ext N M i)) :
    ∀ i < d, Subsingleton (Ext N (ModuleCat.of R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M))) i) := by
  induction rs generalizing M with
  | nil =>
    intro i hi
    have e : (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M)) ≃ₗ[R] M :=
      Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])
    exact subsingletonExtTransfer e.toModuleIso i (h i (by simpa using hi))
  | cons x rs ih =>
    obtain ⟨hx, hrs⟩ := (isWeaklyRegular_cons_iff M x rs).mp hreg
    have h' : ∀ i < d + rs.length,
        Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i) :=
      vanishingAfterRegular N M x hx (d + rs.length) (by simpa [Nat.add_assoc] using h)
    intro i hi
    exact subsingletonExtTransfer
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs).toModuleIso i
      (ih _ hrs h' i hi)

private lemma weaklyRegularAtPrime {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (rs : List R) (h : IsWeaklyRegular R rs) :
    IsWeaklyRegular (Localization.AtPrime p) (rs.map (algebraMap R (Localization.AtPrime p))) := by
  let S := Localization.AtPrime p
  haveI : Module.Flat R S := IsLocalization.flat (S := S) p.primeCompl
  rw [isWeaklyRegular_map_algebraMap_iff S]
  exact ((TensorProduct.rid R S).isWeaklyRegular_congr rs).mp (h.isWeaklyRegular_lTensor (M₂ := S))

private lemma localizedQuotientAssoc {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I p : Ideal R) (hp : p ∈ associatedPrimes R (R ⧸ I)) :
    letI : p.IsPrime := hp.isPrime
    let S := Localization.AtPrime p
    ∃ f : IsLocalRing.ResidueField S →ₗ[S] (S ⧸ I.map (algebraMap R S)), Function.Injective f := by
  letI : p.IsPrime := hp.isPrime
  let S := Localization.AtPrime p
  let P := p.primeCompl
  have hass := Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hp
  obtain ⟨f, hf⟩ := ((isAssociatedPrime_iff_exists_injective_linearMap
    (maximalIdeal S) (LocalizedModule.AtPrime p (R ⧸ I))).mp hass).2
  let e := LocalizedModule.equivTensorProduct P (R ⧸ I) ≪≫ₗ
    (Ideal.qoutMapEquivTensorQout (I := I) S).symm
  exact ⟨e.toLinearMap.comp f, e.injective.comp hf⟩


private lemma conormal_quotient {R : Type*} [CommRing R] [IsLocalRing R] (I J : Ideal R)
    (hI : I ≤ maximalIdeal R) (hJ : J ≤ I)
    (hcon : I ⊓ (maximalIdeal R) ^ 2 = maximalIdeal R * I) :
    let f := Ideal.Quotient.mk J
    letI : Nontrivial (R ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (hJ.trans hI))
    letI : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
    I.map f ⊓ (maximalIdeal (R ⧸ J)) ^ 2 = maximalIdeal (R ⧸ J) * I.map f := by
  dsimp only
  let f := Ideal.Quotient.mk J
  let m := maximalIdeal R
  letI : Nontrivial (R ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (hJ.trans hI))
  letI : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, ← Ideal.map_mul]
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxi : x ∈ I := by simpa [f, Ideal.comap_map_mk hJ] using
      (show x ∈ (I.map f).comap f from hy.1)
    have hxj : x ∈ J ⊔ m ^ 2 := by simpa [f] using
      (show x ∈ ((m ^ 2).map f).comap f from hy.2)
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hxj
    have hbi : b ∈ I := by
      rw [show b = x - a by rw [← he]; ring]
      exact I.sub_mem hxi (hJ ha)
    have hb' : b ∈ m * I := hcon ▸ (show b ∈ I ⊓ m ^ 2 from ⟨hbi, hb⟩)
    rw [← he, map_add, show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    exact Ideal.mem_map_of_mem f hb'
  · rw [← hcon]
    exact le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)

private lemma regularQuotientOfConormal (n : ℕ) (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (hn : (maximalIdeal R).spanFinrank = n) (I : Ideal R)
    (hI : I ≤ maximalIdeal R) (hcon : I ⊓ (maximalIdeal R) ^ 2 = maximalIdeal R * I) :
    IsRegularLocalRing (R ⧸ I) ∧ ∃ rs : List R, Ideal.ofList rs = I ∧ IsWeaklyRegular R rs := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hbot : I = ⊥
    · subst I
      exact ⟨IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot R).symm, [],
        Ideal.ofList_nil, IsWeaklyRegular.nil R R⟩
    have hsmall : ¬ I ≤ (maximalIdeal R) ^ 2 := by
      intro h
      apply hbot
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) I I.fg_of_isNoetherianRing
      · rw [Ideal.smul_eq_mul, ← hcon, inf_eq_left.mpr h]
      · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    obtain ⟨x, hx, hx₂⟩ := Set.not_subset.mp hsmall
    have hxM := hI hx
    let J := Ideal.span ({x} : Set R)
    let S := R ⧸ J
    let f := Ideal.Quotient.mk J
    let K : Ideal S := I.map f
    have hJI : J ≤ I := (I.span_singleton_le_iff_mem).mpr hx
    obtain ⟨hS, hdS⟩ := regularQuotientSingleton hxM hx₂
    letI : IsRegularLocalRing S := hS
    have hlt : (maximalIdeal S).spanFinrank < n := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S),
        ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn] at hdS
      exact Nat.lt_of_succ_le (by exact_mod_cast hdS)
    have hK : K ≤ maximalIdeal S := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective]
      exact Ideal.map_mono hI
    have hconi : K ⊓ (maximalIdeal S) ^ 2 = maximalIdeal S * K :=
      conormal_quotient I J hI hJI hcon
    obtain ⟨hQ, rs, hspan, hreg⟩ := ih _ hlt S rfl K hK hconi
    letI := hQ
    refine ⟨IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJI), ?_⟩
    let lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
    have hlift : ∀ y, f (lift y) = y :=
      Function.rightInverse_surjInv (Ideal.Quotient.mk_surjective (I := J))
    let ls := rs.map lift
    have hls : ls.map f = rs := by simp [ls, List.map_map, Function.comp_def, hlift]
    refine ⟨x :: ls, ?_, ?_⟩
    · have hmap : (Ideal.ofList (x :: ls)).map f = I.map f := by
        rw [Ideal.map_ofList, List.map_cons, hls, Ideal.ofList_cons]
        have hx0 : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (show x ∈ J from Ideal.subset_span (Set.mem_singleton x))
        rw [hx0, Ideal.span_singleton_zero, bot_sup_eq]
        exact hspan
      have he := congrArg (Ideal.comap f) hmap
      rw [Ideal.comap_map_mk hJI, Ideal.comap_map_mk (by
        rw [Ideal.ofList_cons]; exact le_sup_left)] at he
      exact he
    · apply (isWeaklyRegular_cons_iff R x ls).mpr
      haveI := regularLocalDomainOfRank n R hn
      refine ⟨?_, ?_⟩
      · exact (isSMulRegular_iff_right_eq_zero_of_smul).mpr fun y hy =>
          (mul_eq_zero.mp hy).resolve_left (fun h => hx₂ (h ▸ ((maximalIdeal R) ^ 2).zero_mem))
      · have e : QuotSMulTop x R ≃ₗ[R] S :=
          Submodule.quotEquivOfEq _ _ (by
            rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
        apply (e.isWeaklyRegular_congr ls).mpr
        exact (isWeaklyRegular_map_algebraMap_iff S S ls).mp (hls.symm ▸ hreg)


private lemma associated_height_of_sequence {R : Type*} [CommRing R] [IsRegularRing R]
    (sequences : ∀ (p : Ideal R) [p.IsPrime],
      ∃ ts : List (Localization.AtPrime p),
        ts.length = (maximalIdeal (Localization.AtPrime p)).spanFinrank ∧
        (∀ t ∈ ts, t ∈ maximalIdeal (Localization.AtPrime p)) ∧
        IsRegular (Localization.AtPrime p) ts)
    (rs : List R) (hreg : IsWeaklyRegular R rs)
    (p : Ideal R) (hp : p ∈ associatedPrimes R (R ⧸ Ideal.ofList rs)) :
    p.height ≤ rs.length := by
  letI : p.IsPrime := hp.isPrime
  let S := Localization.AtPrime p
  let m := maximalIdeal S
  let k := ResidueField S
  let N := ModuleCat.of S k
  obtain ⟨f, hf⟩ := localizedQuotientAssoc (Ideal.ofList rs) p hp
  obtain ⟨ts, ht, hm, hts⟩ := sequences p
  have hheight : (p.height : WithBot ℕ∞) = (ts.length : WithBot ℕ∞) := by
    rw [ht, IsRegularLocalRing.spanFinrank_maximalIdeal,
      IsLocalization.AtPrime.ringKrullDim_eq_height p S]
  by_contra! hb
  have hb' : rs.length < ts.length := by
    have hcast : (rs.length : WithBot ℕ∞) < (ts.length : WithBot ℕ∞) := by
      rw [← hheight]
      exact WithBot.coe_lt_coe.mpr hb
    exact_mod_cast hcast
  let rs' := rs.map (algebraMap R S)
  have hreg' : IsWeaklyRegular S rs' := weaklyRegularAtPrime p rs hreg
  have hsupp : Module.support S k ⊆ PrimeSpectrum.zeroLocus m := by
    change Module.support S (S ⧸ m) ⊆ _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hlt : m • (⊤ : Submodule S S) < ⊤ := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (maximalIdeal.isMaximal S).lt_top
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular m N hsupp
    (ModuleCat.of S S) hlt ts hm hts
  have hsmall : ∀ i < 1 + rs'.length, Subsingleton (Ext N (ModuleCat.of S S) i) :=
    fun i hi => hext i (by simp [rs'] at hi; omega)
  have hvan := vanishingAfterSequence N (ModuleCat.of S S) rs' hreg' 1 hsmall 0 Nat.zero_lt_one
  have e : (S ⧸ (Ideal.ofList rs).map (algebraMap R S)) ≃ₗ[S]
      (S ⧸ (Ideal.ofList rs' • ⊤ : Submodule S S)) :=
    Submodule.quotEquivOfEq _ _ (by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.map_ofList])
  have hvan' := subsingletonExtTransfer (N := N) e.toModuleIso 0 hvan
  have hs := Ext.addEquiv₀.subsingleton_congr.mp hvan'
  let g := ModuleCat.ofHom f
  have hg : g = 0 := hs.elim g 0
  have hf0 : f 1 = 0 := by exact congrArg (fun h : N ⟶ _ => h.hom 1) hg
  exact one_ne_zero (hf (hf0.trans (map_zero f).symm))


private lemma spanFinrank_lt_of_killing_generator {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] (I : Ideal R) (hfin : I.FG) (f : R →+* S)
    {x : R} (hx : x ∈ I) (hxm : x ∉ maximalIdeal R * I) (hf : f x = 0) :
    (I.map f).spanFinrank < I.spanFinrank := by
  classical
  obtain ⟨s, hsc, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (p := I) hfin
  change Ideal.span (s : Set R) = I at hs
  obtain ⟨c, _, hc⟩ := (Submodule.mem_span_finset (R := R)).mp
    (show x ∈ Ideal.span (s : Set R) from hs ▸ hx)
  simp only [smul_eq_mul] at hc
  have hmem (a : R) (ha : a ∈ s) : a ∈ I := hs ▸ Ideal.subset_span ha
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ s, c a ∉ maximalIdeal R := by
    by_contra! h
    apply hxm
    rw [← hc]
    exact (maximalIdeal R * I).sum_mem fun b hb => Ideal.mul_mem_mul (h b hb) (hmem b hb)
  let t := s.erase a
  let K := Ideal.span (f '' (t : Set R))
  have hm' (b : R) (hb : b ∈ t) : f b ∈ K := Ideal.subset_span ⟨b, hb, rfl⟩
  have hsum : ∑ b ∈ t, f (c b) * f b ∈ K :=
    K.sum_mem fun b hb => K.mul_mem_left _ (hm' b hb)
  have heq : f (c a) * f a + ∑ b ∈ t, f (c b) * f b = 0 := by
    rw [add_comm, Finset.sum_erase_add _ _ ha]
    simp_rw [← map_mul]
    rw [← map_sum, hc, hf]
  have hfa : f a ∈ K := (K.unit_mul_mem_iff_mem ((notMem_maximalIdeal.mp hca).map f)).mp (by
    rw [eq_neg_of_add_eq_zero_left heq]
    exact K.neg_mem hsum)
  have hK : I.map f = K := by
    rw [← hs, Ideal.map_span]
    apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono ?_)
    · rintro _ ⟨b, hb, rfl⟩
      by_cases h : b = a
      · simpa [h] using hfa
      · exact hm' b (Finset.mem_erase.mpr ⟨h, hb⟩)
    · exact Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  rw [hK, ← hsc]
  refine lt_of_le_of_lt (Submodule.spanFinrank_span_le_ncard_of_finite (t.finite_toSet.image f)) ?_
  refine lt_of_le_of_lt Set.ncard_image_le ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_erase_lt_of_mem ha

private lemma regularGeneratorsOfHeight {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (heightBound : ∀ rs : List R, IsWeaklyRegular R rs → ∀ p ∈ associatedPrimes R (R ⧸ Ideal.ofList rs),
      p.height ≤ rs.length)
    (I : Ideal R) (hI : I ≠ ⊤) (n : ℕ) (hn : I.spanFinrank ≤ n) (hheight : (n : ℕ∞) ≤ I.height) :
    ∃ rs : List R, Ideal.ofList rs = I ∧ IsWeaklyRegular R rs ∧ rs.length ≤ n := by
  classical
  suffices step : ∀ d (rs : List R), IsWeaklyRegular R rs → ∀ hJ : Ideal.ofList rs ≤ I,
      (I.map (Ideal.Quotient.mk (Ideal.ofList rs))).spanFinrank = d →
      rs.length + d ≤ n →
      ∃ ts : List R, Ideal.ofList ts = I ∧ IsWeaklyRegular R ts ∧ ts.length ≤ n by
    exact step _ [] (IsWeaklyRegular.nil R R) (by simp) rfl
      (by simpa using (Ideal.spanFinrank_map_le_of_fg (Ideal.Quotient.mk (Ideal.ofList ([] : List R)))
        I.fg_of_isNoetherianRing).trans hn)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro rs hreg hJ hd hlen
    let J := Ideal.ofList rs
    let f := Ideal.Quotient.mk J
    let S := R ⧸ J
    let K : Ideal S := I.map f
    by_cases hJI : J = I
    · exact ⟨rs, hJI, hreg, by omega⟩
    have hK : K ≠ ⊥ := by
      intro h
      apply hJI
      exact le_antisymm hJ (by
        simpa [f] using (Ideal.map_eq_bot_iff_le_ker f).mp h)
    have hdpos : 0 < d := by
      refine Nat.pos_of_ne_zero fun h => hK ?_
      exact (Submodule.spanFinrank_eq_zero_iff_eq_bot K.fg_of_isNoetherianRing).mp (hd.trans h)
    haveI : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hI hJ)
    haveI : IsLocalRing S := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
    let E := (maximalIdeal S * K).comap f
    have hIE : ¬ I ≤ E := by
      intro h
      apply hK
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) K K.fg_of_isNoetherianRing
      · rw [Ideal.smul_eq_mul]
        exact (Ideal.map_le_iff_le_comap).mpr h
      · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top]
    have hass : ∀ p ∈ associatedPrimes R S, ¬ I ≤ p := by
      intro p hp hIp
      have he := hheight.trans ((Ideal.height_mono hIp).trans (heightBound rs hreg p hp))
      exact (not_le_of_gt (show (rs.length : ℕ∞) < n by exact_mod_cast (show rs.length < n by omega))) he
    let B := insert E (associatedPrimes R S)
    have hB : B.Finite := (associatedPrimes.finite R S).insert _
    have havoid : ¬ (I : Set R) ⊆ ⋃ p ∈ B, (p : Set R) := by
      intro h
      obtain ⟨p, hp, hIp⟩ := (Ideal.subset_union_prime_finite (f := id) hB E E (by
        intro p hp hne _
        exact (show p ∈ associatedPrimes R S from (Set.mem_insert_iff.mp hp).resolve_left hne).isPrime)).mp h
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact hIE hIp
      · exact hass p hp hIp
    obtain ⟨x, hx, hxa⟩ := Set.not_subset.mp havoid
    have hxa' (p : Ideal R) (hp : p ∈ B) : x ∉ p := by
      intro h
      exact hxa (Set.mem_iUnion₂.mpr ⟨p, hp, h⟩)
    have hxreg : IsSMulRegular S x := by
      by_contra h
      have h' : x ∈ ⋃ p ∈ associatedPrimes R S, (p : Set R) := by
        rwa [biUnion_associatedPrimes_eq_compl_regular]
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp h'
      exact hxa' p (Set.mem_insert_of_mem _ hp) hxp
    let rs' := rs ++ [x]
    let J' := Ideal.ofList rs'
    have hJJ' : J ≤ J' := by simp [J, J', rs']
    have hJ'I : J' ≤ I := by
      simp [J', rs', hJ, (I.span_singleton_le_iff_mem).mpr hx]
    let q := Ideal.Quotient.factor hJJ'
    have hxq : q (f x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simp only [J', rs', Ideal.ofList_append, Ideal.ofList_singleton]
      exact (le_sup_right : Ideal.span {x} ≤ J ⊔ Ideal.span {x}) (Ideal.subset_span (by simp)))
    have hmap : K.map q = I.map (Ideal.Quotient.mk J') := by
      rw [Ideal.map_map, Ideal.Quotient.factor_comp_mk]
    have hd' := spanFinrank_lt_of_killing_generator K K.fg_of_isNoetherianRing q
      (Ideal.mem_map_of_mem f hx) (hxa' E (Set.mem_insert _ _)) hxq
    rw [hmap, hd] at hd'
    have hreg' : IsWeaklyRegular R rs' := by
      apply (isWeaklyRegular_append_iff R rs [x]).mpr
      refine ⟨hreg, ?_⟩
      have e : S ≃ₗ[R] (R ⧸ (J • ⊤ : Submodule R R)) :=
        Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])
      exact (e.isWeaklyRegular_congr [x]).mp ((IsWeaklyRegular.nil R (QuotSMulTop x S)).cons hxreg)
    exact ih _ hd' rs' hreg' hJ'I rfl (by simp [rs']; omega)


private lemma associatedHeightOfExpectedHeight {R : Type*} [CommRing R]
    [IsRegularRing R] [IsLocalRing R] (I : Ideal R) (n : ℕ)
    (hn : I.spanFinrank ≤ n) (hh : (n : ℕ∞) ≤ I.height)
    (p : Ideal R) (hp : p ∈ associatedPrimes R (R ⧸ I)) :
    p.height ≤ (n : ℕ∞) := by
  have hIp : I ≤ p := by
    have h := hp.annihilator_le
    rw [Submodule.annihilator_top (R := R) (M := R ⧸ I), Ideal.annihilator_quotient] at h
    exact h
  have hb := associated_height_of_sequence (R := R) (fun q _ =>
    regularLocalSequenceOfRank _ (Localization.AtPrime q) rfl)
  obtain ⟨rs, hspan, hreg, hlen⟩ := regularGeneratorsOfHeight hb I
    (ne_top_of_le_ne_top hp.isPrime.ne_top hIp) n hn hh
  have hp' : p ∈ associatedPrimes R (R ⧸ Ideal.ofList rs) := hspan.symm ▸ hp
  exact (hb rs hreg p hp').trans (by exact_mod_cast hlen)

private noncomputable def complexSections {X : Scheme} (π : X ⟶ Spec (CommRingCat.of ℂ))
    (U : X.affineOpens) : ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appLE ⊤ U.1 (by simp)).hom

private lemma complexSections_smooth {X : Scheme} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [Smooth π] (U : X.affineOpens) : (complexSections π U).Smooth := by
  have h : (π.appLE ⊤ U.1 (by simp)).hom.Smooth :=
    π.smooth_appLE (isAffineOpen_top _) U.2 (by simp)
  exact (RingHom.Smooth.of_bijective
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.bijective).comp h

private lemma complexSections_quotient_smooth {X : Scheme} (π : X ⟶ Spec (CommRingCat.of ℂ))
    (I : X.IdealSheafData) [Smooth (I.subschemeι ≫ π)] (U : X.affineOpens) :
    ((Ideal.Quotient.mk (I.ideal U)).comp (complexSections π U)).Smooth := by
  let V : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ U.1, U.2.preimage I.subschemeι⟩
  have h := complexSections_smooth (I.subschemeι ≫ π) V
  have he : (complexSections (I.subschemeι ≫ π) V) =
      (I.subschemeι.app U.1).hom.comp (complexSections π U) := by
    change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (I.subschemeι ≫ π).appLE ⊤ (I.subschemeι ⁻¹ᵁ U.1) (by simp)).hom =
      (I.subschemeι.app U.1).hom.comp
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appLE ⊤ U.1 (by simp)).hom
    rw [← CommRingCat.hom_comp, Category.assoc, I.subschemeι.app_eq_appLE]
    exact congrArg (fun f => ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f).hom)
      (Scheme.Hom.appLE_comp_appLE I.subschemeι π ⊤ U.1 (I.subschemeι ⁻¹ᵁ U.1)
        (by simp) le_rfl).symm
  rw [he, I.subschemeι_app U, CommRingCat.hom_comp, RingHom.comp_assoc] at h
  have h' := h.comp (RingHom.Smooth.of_bijective
    (I.subschemeObjIso U).commRingCatIsoToRingEquiv.bijective)
  have e : (I.subschemeObjIso U).hom.hom.comp (I.subschemeObjIso U).inv.hom =
      RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  rwa [← RingHom.comp_assoc, e, RingHom.id_comp] at h'

private lemma radicalIdealSheaf_of_affine {X : Scheme} (I : X.IdealSheafData)
    (h : ∀ U : X.affineOpens, (I.ideal U).IsRadical) : I.radical = I := by
  apply Scheme.IdealSheafData.ext
  funext U
  exact (Ideal.radical_eq_iff).mpr (h U)


private lemma chartPrime_support {X : Scheme} (I : X.IdealSheafData) (U : X.affineOpens)
    (x : U.1) : x.val ∈ I.supportSet ↔ I.ideal U ≤ (U.2.primeIdealOf x).asIdeal := by
  rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem x.prop]
  have hx : U.2.fromSpec (U.2.primeIdealOf x) = x := U.2.fromSpec_primeIdealOf x
  have e := Set.ext_iff.mp (U.2.fromSpec_preimage_zeroLocus (I.ideal U : Set Γ(X, U)))
    (U.2.primeIdealOf x)
  change U.2.fromSpec (U.2.primeIdealOf x) ∈ X.zeroLocus (I.ideal U : Set Γ(X, U)) ↔
    I.ideal U ≤ (U.2.primeIdealOf x).asIdeal at e
  exact hx ▸ e

private lemma transverseAboveMinimalPrime {X : Scheme} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [Smooth π] (I J : X.IdealSheafData) (hcodim : nontransverseCodimAtLeastTwo I J)
    (U : X.affineOpens) (q : Ideal Γ(X, U)) (hq : q ∈ ((I + J).ideal U).minimalPrimes) :
    ∃ y : U.1, q ≤ (U.2.primeIdealOf y).asIdeal ∧ transverseAt I J y.val := by
  let K := I + J
  let Z := K.supportSet
  letI : JacobsonSpace Z := supportJacobs π K
  letI : QuasiSober Z := K.isClosed_supportSet.isClosedEmbedding_subtypeVal.quasiSober
  let Q : PrimeSpectrum Γ(X, U) := ⟨q, hq.isPrime⟩
  let x : U.1 := U.2.isoSpec.inv Q
  have hx : U.2.primeIdealOf x = Q := by
    change U.2.isoSpec.hom (U.2.isoSpec.inv Q) = Q
    exact congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f Q) (Iso.inv_hom_id U.2.isoSpec)
  let z : Z := ⟨x, (chartPrime_support K U x).mpr (hx.symm ▸ hq.le)⟩
  obtain ⟨W', hW', hzW⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ({z} : Set Z) isIrreducible_singleton
  let W : IrreducibleCloseds Z :=
    ⟨W', hW'.1, isClosed_of_mem_irreducibleComponents W' hW'⟩
  have hW : IsMax W := by
    intro T hWT
    exact hW'.2 T.isIrreducible hWT
  let V : Set Z := Subtype.val ⁻¹' (U.1 : Set X)
  have hV : IsOpen V := U.1.isOpen.preimage continuous_subtype_val
  have hz : z ∈ (W : Set Z) ∩ V := ⟨hzW (Set.mem_singleton z), x.prop⟩
  let w := W.isIrreducible.genericPoint
  have hw := W.isIrreducible.isGenericPoint_genericPoint W.isClosed
  have hwV := (hw.mem_open_set_iff hV).mpr ⟨z, hz⟩
  let wU : U.1 := ⟨w.val, hwV⟩
  let F : U.1 → PrimeSpectrum Γ(X, U) := U.2.primeIdealOf
  have hF : Continuous F := U.2.isoSpec.hom.continuous
  have mapSpecializes (a b : Z) (ha : a ∈ V) (hb : b ∈ V) (h : a ⤳ b) :
      F ⟨a.val, ha⟩ ⤳ F ⟨b.val, hb⟩ := by
    apply Specializes.map _ hF
    exact (subtype_specializes_iff _ _).mpr (h.map continuous_subtype_val)
  have hqx : (F wU).asIdeal ≤ q := by
    have h := (PrimeSpectrum.le_iff_specializes _ _).mpr
      (mapSpecializes w z hwV hz.2 (hw.specializes hz.1))
    change (F wU).asIdeal ≤ (U.2.primeIdealOf x).asIdeal at h
    rw [hx] at h
    exact h
  have hqg : q ≤ (F wU).asIdeal :=
    hq.2 ⟨(F wU).isPrime, (chartPrime_support K U wU).mp w.prop⟩ hqx
  obtain ⟨y, hy, _, hgood⟩ :=
    goodPointOnComponent (good := fun z : Z => transverseAt I J z.val) W hW hcodim hV ⟨z, hz⟩
  exact ⟨⟨y.val, hy.2⟩, hqg.trans
    ((PrimeSpectrum.le_iff_specializes _ _).mpr
      (mapSpecializes w y hwV hy.2 (hw.specializes hy.1))), hgood⟩

private lemma spanFinrankOfList_le {R : Type*} [CommRing R] (rs : List R) :
    (Ideal.ofList rs).spanFinrank ≤ rs.length := by
  classical
  have e : {r | r ∈ rs} = (rs.toFinset : Set R) := by ext r; simp
  unfold Ideal.ofList
  rw [e]
  have hs := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) rs.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at hs
  exact hs.trans rs.toFinset_card_le

private lemma primeAndHeightOfConormal {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R)
    (hcon : I ⊓ (maximalIdeal R)^2 = maximalIdeal R * I) :
    I.IsPrime ∧ I.height = (I.spanFinrank : ℕ∞) := by
  obtain ⟨hreg, rs, hrs, hw⟩ := regularQuotientOfConormal _ R rfl I hI hcon
  letI := hreg
  letI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp (regularLocalDomainOfRank _ (R ⧸ I) rfl)
  let S := Localization.AtPrime I
  let f := algebraMap R S
  let ts := rs.map f
  have hts : Ideal.ofList ts = maximalIdeal S := by
    rw [← Ideal.map_ofList, hrs, Localization.AtPrime.map_eq_maximalIdeal]
  have hmem : ∀ t ∈ ts, t ∈ maximalIdeal S := by
    intro t ht
    rw [← hts]
    exact Ideal.subset_span ht
  have hreg' : IsRegular S ts :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr
      (weaklyRegularAtPrime I rs hw)
  have hd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular ts hreg'
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height I S, List.length_map] at hd
  haveI : Nontrivial (S ⧸ (Ideal.ofList ts)) :=
    Ideal.Quotient.nontrivial_iff.mpr (hts ▸ (maximalIdeal.isMaximal S).ne_top)
  have hlen : (rs.length : WithBot ℕ∞) ≤ I.height := by
    rw [← hd]
    exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
  refine ⟨inferInstance, (I.height_le_spanFinrank IsPrime.ne_top').antisymm ?_⟩
  have hgen := hrs ▸ spanFinrankOfList_le rs
  exact (by exact_mod_cast hgen : (I.spanFinrank : ℕ∞) ≤ rs.length).trans
    (WithBot.coe_le_coe.mp hlen)

private lemma smoothLocalizedQuotient {k A S : Type*}
    [CommRing k] [CommRing A] [CommRing S] [Algebra k A] [Algebra A S] [Algebra k S]
    [IsScalarTower k A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A)
    [Algebra.FormallySmooth k (A ⧸ I)] :
    Algebra.FormallySmooth k (S ⧸ I.map (algebraMap A S)) := by
  letI : Algebra.FormallySmooth (A ⧸ I) (S ⧸ I.map (algebraMap A S)) :=
    Algebra.FormallySmooth.of_isLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) M)
  letI : IsScalarTower k (A ⧸ I) (S ⧸ I.map (algebraMap A S)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change Ideal.Quotient.mk _ (algebraMap k S x) =
        Ideal.Quotient.mk _ (algebraMap A S (algebraMap k A x))
      rw [IsScalarTower.algebraMap_apply k A S]
  exact Algebra.FormallySmooth.comp k (A ⧸ I) (S ⧸ I.map (algebraMap A S))

private lemma regularRingOfSmoothQuotient {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [IsRegularRing A] (I : Ideal A) [Algebra.FormallySmooth k (A ⧸ I)] :
    IsRegularRing (A ⧸ I) := by
  apply isRegularRing_iff.mpr
  intro q hq
  let p := q.comap (Ideal.Quotient.mk I)
  letI : p.IsPrime := Ideal.IsPrime.comap _
  let S := Localization.AtPrime p
  let J := I.map (algebraMap A S)
  have hIp : I ≤ p := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.zero_mem
  have hJ : J ≤ maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p)]
    exact Ideal.map_mono hIp
  letI : Algebra.FormallySmooth k (S ⧸ J) := smoothLocalizedQuotient p.primeCompl I
  letI : IsRegularLocalRing (S ⧸ J) :=
    (regularQuotientOfConormal _ S rfl J hJ (smoothQuotient_conormal (k := k) _ J hJ)).1
  have hM : Algebra.algebraMapSubmonoid (A ⧸ I) p.primeCompl = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
  letI : IsLocalization.AtPrime (S ⧸ J) q := by
    change IsLocalization q.primeCompl (S ⧸ J)
    rw [← hM]
    infer_instance
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (S ⧸ J) (Localization.AtPrime q)).toRingEquiv

private lemma regularRingOfSmooth {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] : IsRegularRing A := by
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let e := Ideal.quotientKerAlgEquivOfSurjective hg
  letI := Algebra.FormallySmooth.of_equiv e.symm
  letI := regularRingOfSmoothQuotient (k := k) (RingHom.ker g)
  exact IsRegularRing.of_ringEquiv e.toRingEquiv

private lemma regularRingAtPrime {A : Type*} [CommRing A] [IsRegularRing A]
    (p : Ideal A) [p.IsPrime] : IsRegularRing (Localization.AtPrime p) := by
  let S := Localization.AtPrime p
  apply isRegularRing_iff.mpr
  intro Q hQ
  let q := Q.comap (algebraMap A S)
  letI : q.IsPrime := Ideal.IsPrime.comap _
  let T := Localization.AtPrime Q
  letI : IsLocalization.AtPrime T q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization p.primeCompl T Q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) T).toRingEquiv

private noncomputable def conormalSpace {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) : Submodule (R ⧸ maximalIdeal R) (CotangentSpace R) where
  carrier := Set.range ((maximalIdeal R).toCotangent.comp (Submodule.inclusion hI))
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
  smul_mem' := by
    intro k y hy
    rcases Ideal.Quotient.mk_surjective k with ⟨r, rfl⟩
    rcases hy with ⟨a, rfl⟩
    exact ⟨r • a, map_smul _ _ _⟩

private lemma conormalSpace_rank {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R)
    (hc : I ⊓ (maximalIdeal R)^2 = maximalIdeal R * I) :
    finrank (R ⧸ maximalIdeal R) (conormalSpace I hI) = I.spanFinrank := by
  let m := maximalIdeal R
  let N : Submodule R I := m • ⊤
  let f := m.toCotangent.comp (Submodule.inclusion hI)
  have hN : N.map I.subtype = m * I := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
  have hker : LinearMap.ker f = N := by
    ext x
    have hN' : N = Submodule.comap I.subtype (m * I : Submodule R R) := by
      rw [← hN, Submodule.comap_map_eq_of_injective I.subtype_injective]
    rw [hN', Submodule.mem_comap, ← hc]
    exact (m.toCotangent_eq_zero ⟨x, hI x.prop⟩).trans
      ⟨fun h => ⟨x.prop, h⟩, fun h => h.2⟩
  let F := N.liftQ f hker.ge
  let F' := F.extendScalarsOfSurjective (S := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective
  have hinj : Function.Injective F :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' N f hker.symm)
  have hrange : LinearMap.range F' = conormalSpace I hI := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective q
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨N.mkQ x, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj (f := F') hinj,
    IsLocalRing.spanFinrank_eq_finrank_quotient I I.fg_of_isNoetherianRing]

private lemma conormalSpace_sup {R : Type*} [CommRing R] [IsLocalRing R]
    (I J : Ideal R) (hI : I ≤ maximalIdeal R) (hJ : J ≤ maximalIdeal R) :
    conormalSpace (I ⊔ J) (sup_le hI hJ) = conormalSpace I hI ⊔ conormalSpace J hJ := by
  let m := maximalIdeal R
  ext y
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.prop
    refine ⟨m.toCotangent ⟨a, hI ha⟩, ⟨⟨a, ha⟩, rfl⟩, m.toCotangent ⟨b, hJ hb⟩,
      ⟨⟨b, hb⟩, rfl⟩, ?_⟩
    rw [← map_add]
    exact congrArg m.toCotangent (Subtype.ext hab)
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨⟨(a : R) + b, Submodule.mem_sup.mpr ⟨a, a.prop, b, b.prop, rfl⟩⟩, ?_⟩
    exact map_add m.toCotangent ⟨a, hI a.prop⟩ ⟨b, hJ b.prop⟩

private lemma conormalSpace_disjoint {R : Type*} [CommRing R] [IsLocalRing R]
    (I J : Ideal R) (hI : I ≤ maximalIdeal R) (hJ : J ≤ maximalIdeal R)
    (h : (I ⊔ (maximalIdeal R)^2) ⊓ (J ⊔ (maximalIdeal R)^2) = (maximalIdeal R)^2) :
    Disjoint (conormalSpace I hI) (conormalSpace J hJ) := by
  let m := maximalIdeal R
  apply disjoint_iff_inf_le.mpr
  intro y hy
  rcases hy with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have e : m.toCotangent ⟨a, hI a.prop⟩ = m.toCotangent ⟨b, hJ b.prop⟩ := ha.trans hb.symm
  have hd : (a : R) - b ∈ m^2 := m.toCotangent_eq.mp e
  have ha' : (a : R) ∈ (I ⊔ m^2) ⊓ (J ⊔ m^2) :=
    ⟨(le_sup_left : I ≤ I ⊔ m^2) a.prop, Submodule.mem_sup.mpr ⟨b, b.prop, a - b, hd, by abel⟩⟩
  rw [h] at ha'
  exact (ha.symm.trans ((m.toCotangent_eq_zero ⟨a, hI a.prop⟩).mpr ha'))

private lemma spanFinrank_sup_of_conormal {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I J : Ideal R) (hI : I ≤ maximalIdeal R) (hJ : J ≤ maximalIdeal R)
    (cI : I ⊓ (maximalIdeal R)^2 = maximalIdeal R * I)
    (cJ : J ⊓ (maximalIdeal R)^2 = maximalIdeal R * J)
    (cIJ : (I ⊔ J) ⊓ (maximalIdeal R)^2 = maximalIdeal R * (I ⊔ J))
    (h : (I ⊔ (maximalIdeal R)^2) ⊓ (J ⊔ (maximalIdeal R)^2) = (maximalIdeal R)^2) :
    (I ⊔ J).spanFinrank = I.spanFinrank + J.spanFinrank := by
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  letI : Module.Finite (R ⧸ maximalIdeal R) (CotangentSpace R) :=
    inferInstanceAs (Module.Finite (ResidueField R) (CotangentSpace R))
  have hdis := conormalSpace_disjoint I J hI hJ h
  have e := Submodule.finrank_sup_add_finrank_inf_eq (conormalSpace I hI) (conormalSpace J hJ)
  rw [hdis.eq_bot, finrank_bot, add_zero, ← conormalSpace_sup, conormalSpace_rank _ _ cIJ,
    conormalSpace_rank _ _ cI, conormalSpace_rank _ _ cJ] at e
  exact e

private lemma primeUnderLocalization {A : Type*} [CommRing A]
    (I p q : Ideal A) [p.IsPrime] [q.IsPrime] (hIq : I ≤ q) (hqp : q ≤ p)
    (hprime : (I.map (algebraMap A (Localization.AtPrime p))).IsPrime) :
    (I.map (algebraMap A (Localization.AtPrime p))).under A =
      (I.map (algebraMap A (Localization.AtPrime q))).under A := by
  let S := Localization.AtPrime p
  let T := Localization.AtPrime q
  have hdis : Disjoint (p.primeCompl : Set A) (q : Set A) :=
    Set.disjoint_left.mpr (fun _ hs hsq => hs (hqp hsq))
  have hq : (q.map (algebraMap A S)).under A = q :=
    IsLocalization.under_map_of_isPrime_disjoint p.primeCompl S inferInstance hdis
  ext x
  change algebraMap A S x ∈ I.map (algebraMap A S) ↔
    algebraMap A T x ∈ I.map (algebraMap A T)
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl,
    IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, fun hsq => hs (hqp hsq), h⟩
  · rintro ⟨s, hs, h⟩
    have hmul : algebraMap A S s * algebraMap A S x ∈ I.map (algebraMap A S) := by
      rw [← map_mul]
      exact Ideal.mem_map_of_mem _ h
    have hs' : algebraMap A S s ∉ I.map (algebraMap A S) := by
      intro hm
      have ht : s ∈ (q.map (algebraMap A S)).under A := Ideal.map_mono hIq hm
      exact hs (hq ▸ ht)
    have hx := (hprime.mem_or_mem hmul).resolve_left hs'
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl S I x).mp hx

private lemma primeHeightAtSpecializations {A : Type*} [CommRing A]
    (I p m q : Ideal A) [p.IsPrime] [m.IsPrime] [q.IsPrime]
    (hIq : I ≤ q) (hqp : q ≤ p) (hqm : q ≤ m)
    (hp : (I.map (algebraMap A (Localization.AtPrime p))).IsPrime)
    (hm : (I.map (algebraMap A (Localization.AtPrime m))).IsPrime) :
    (I.map (algebraMap A (Localization.AtPrime p))).height =
      (I.map (algebraMap A (Localization.AtPrime m))).height := by
  calc
    _ = ((I.map (algebraMap A (Localization.AtPrime p))).under A).height :=
      (IsLocalization.height_under p.primeCompl (I.map _)).symm
    _ = ((I.map (algebraMap A (Localization.AtPrime m))).under A).height :=
      congrArg Ideal.height ((primeUnderLocalization I p q hIq hqp hp).trans
        (primeUnderLocalization I m q hIq hqm hm).symm)
    _ = _ := IsLocalization.height_under m.primeCompl (I.map _)

private lemma spanFinrank_sup_le' {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I J : Ideal R) : (I ⊔ J).spanFinrank ≤ I.spanFinrank + J.spanFinrank := by
  have hI : Submodule.FG (I : Submodule R R) := I.fg_of_isNoetherianRing
  have hJ : Submodule.FG (J : Submodule R R) := J.fg_of_isNoetherianRing
  rw [← Submodule.FG.generators_ncard hI, ← Submodule.FG.generators_ncard hJ]
  have e : Ideal.span (I.generators ∪ J.generators) = I ⊔ J := by
    rw [Ideal.span_union]
    exact congrArg₂ (· ⊔ ·) I.span_generators J.span_generators
  rw [← e]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite
    ((Submodule.FG.finite_generators hI).union (Submodule.FG.finite_generators hJ))).trans
    (Set.ncard_union_le _ _)

private lemma transverseAt_chartLocalization {X : Scheme} (I J : X.IdealSheafData)
    (U : X.affineOpens) (y : U.1) (hy : transverseAt I J y.val) :
    let A := Γ(X, U)
    let S := Localization.AtPrime (U.2.primeIdealOf y).asIdeal
    let m := maximalIdeal S
    ((I.ideal U).map (algebraMap A S) ⊔ m^2) ⊓
      ((J.ideal U).map (algebraMap A S) ⊔ m^2) = m^2 := by
  let A := Γ(X, U)
  let p := (U.2.primeIdealOf y).asIdeal
  let S := Localization.AtPrime p
  let T := X.presheaf.stalk y.val
  letI : Algebra A T := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  letI : IsLocalization.AtPrime T p := U.2.isLocalization_stalk y
  let e := IsLocalization.algEquiv p.primeCompl S T
  let eR : S ≃+* T := e.toRingEquiv
  let f : S →+* T := eR.toRingHom
  have he (L : X.IdealSheafData) :
      ((L.ideal U).map (algebraMap A S)).map f = germIdeal L U y.val y.prop := by
    rw [Ideal.map_map]
    exact congrArg (fun g : A →+* T => (L.ideal U).map g) e.toAlgHom.comp_algebraMap
  have hm : (maximalIdeal S).map f = maximalIdeal T :=
    IsLocalRing.map_ringEquiv_maximalIdeal eR
  have hmap (P : Ideal S) : P.map f = P.comap (eR.symm : T →+* S) :=
    Ideal.map_comap_of_equiv eR
  have ei (P Q : Ideal S) : (P ⊓ Q).map f = P.map f ⊓ Q.map f := by
    simpa only [hmap] using Ideal.comap_inf (eR.symm : T →+* S) P Q
  have hinj : Function.Injective (Ideal.map f) := by
    intro P Q h
    exact Ideal.comap_injective_of_surjective (eR.symm : T →+* S) eR.symm.surjective
      (by simpa only [hmap] using h)
  apply hinj
  rw [ei, Ideal.map_sup, Ideal.map_sup, he, he, Ideal.map_pow, hm]
  exact hy U y.prop

private lemma map_le_atPrime_maximal {A : Type*} [CommRing A]
    (I p : Ideal A) [p.IsPrime] (hIp : I ≤ p) :
    I.map (algebraMap A (Localization.AtPrime p)) ≤ maximalIdeal (Localization.AtPrime p) :=
  (Ideal.map_mono hIp).trans (le_of_eq Localization.AtPrime.map_eq_maximalIdeal)

private lemma smoothConormalAtPrime {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (I p : Ideal A) [p.IsPrime] (hIp : I ≤ p) [Algebra.FormallySmooth k (A ⧸ I)] :
    let S := Localization.AtPrime p
    let M := maximalIdeal S
    let J := I.map (algebraMap A S)
    J ⊓ M^2 = M * J := by
  let S := Localization.AtPrime p
  let J := I.map (algebraMap A S)
  have hJ : J ≤ maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p)]
    exact Ideal.map_mono hIp
  letI : Algebra.FormallySmooth k (S ⧸ J) := smoothLocalizedQuotient p.primeCompl I
  exact smoothQuotient_conormal (k := k) _ _ hJ

private lemma transverseMinimalPrime {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [IsRegularRing A] (I J : Ideal A)
    [Algebra.FormallySmooth k (A ⧸ I)] [Algebra.FormallySmooth k (A ⧸ J)]
    {q : Ideal A} (hq : q ∈ (I ⊔ J).minimalPrimes) (m : Ideal A) [m.IsPrime] (hqm : q ≤ m)
    (htrans : let S := Localization.AtPrime m
      let M := maximalIdeal S
      let f := algebraMap A S
      (I.map f ⊔ M^2) ⊓ (J.map f ⊔ M^2) = M^2) :
    letI : q.IsPrime := hq.isPrime
    (I ⊔ J).map (algebraMap A (Localization.AtPrime q)) =
      q.map (algebraMap A (Localization.AtPrime q)) ∧
    q.height = (I.map (algebraMap A (Localization.AtPrime m))).height +
      (J.map (algebraMap A (Localization.AtPrime m))).height := by
  letI : q.IsPrime := hq.isPrime
  let S := Localization.AtPrime m
  let T := Localization.AtPrime q
  let f := algebraMap A S
  let g := algebraMap A T
  let M := maximalIdeal S
  let I' := I.map f
  let J' := J.map f
  let K := I ⊔ J
  have hIm : I ≤ m := le_sup_left.trans (hq.le.trans hqm)
  have hJm : J ≤ m := le_sup_right.trans (hq.le.trans hqm)
  have hI' : I' ≤ M := map_le_atPrime_maximal I m hIm
  have hJ' : J' ≤ M := map_le_atPrime_maximal J m hJm
  have cI := smoothConormalAtPrime (k := k) I m hIm
  have cJ := smoothConormalAtPrime (k := k) J m hJm
  have cK := sum_conormal M I' J' cI cJ htrans
  have hIK := primeAndHeightOfConormal I' hI' cI
  have hJK := primeAndHeightOfConormal J' hJ' cJ
  have hK := primeAndHeightOfConormal (I' ⊔ J') (sup_le hI' hJ') cK
  have hKp : (K.map f).IsPrime := by simpa only [K, Ideal.map_sup] using hK.1
  have hd : Disjoint (m.primeCompl : Set A) (q : Set A) :=
    Set.disjoint_left.mpr (fun _ hs hsq => hs (hqm hsq))
  have hqu : (q.map f).under A = q :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl S inferInstance hd
  -- The transverse sum is prime. Minimality identifies it with the extension of q.
  have hq' : q.map f ∈ (K.map f).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map m.primeCompl, Set.mem_preimage, hqu]
    exact hq
  have he : K.map f = q.map f :=
    (Ideal.map_mono hq.le).antisymm (hq'.2 ⟨hKp, le_rfl⟩ (Ideal.map_mono hq.le))
  constructor
  · have hu : (K.map g).under A = q :=
      (primeUnderLocalization K m q hq.le hqm hKp).symm.trans
        ((congrArg (Ideal.under A) he).trans hqu)
    rw [← IsLocalization.map_under q.primeCompl T (K.map g), hu]
  · calc
      q.height = (q.map f).height :=
        (IsLocalization.height_map_of_disjoint m.primeCompl q hd).symm
      _ = (I' ⊔ J').height := by rw [← he, Ideal.map_sup]
      _ = ((I' ⊔ J').spanFinrank : ℕ∞) := hK.2
      _ = I'.height + J'.height := by
        rw [spanFinrank_sup_of_conormal I' J' hI' hJ' cI cJ cK htrans, Nat.cast_add, ← hIK.2, ← hJK.2]

private lemma radicalAtGenericallyTransverse {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [IsRegularRing A] (I J : Ideal A)
    [Algebra.FormallySmooth k (A ⧸ I)] [Algebra.FormallySmooth k (A ⧸ J)]
    (hgood : ∀ q ∈ (I ⊔ J).minimalPrimes, ∃ (m : PrimeSpectrum A), q ≤ m.asIdeal ∧
      let S := Localization.AtPrime m.asIdeal
      let M := maximalIdeal S
      let f := algebraMap A S
      (I.map f ⊔ M^2) ⊓ (J.map f ⊔ M^2) = M^2) :
    (I ⊔ J).IsRadical := by
  let K := I ⊔ J
  apply radical_of_associated_localizations K
  intro p hp
  letI : p.IsPrime := hp.isPrime
  let S := Localization.AtPrime p
  letI : IsRegularRing S := regularRingAtPrime p
  let f := algebraMap A S
  let M := maximalIdeal S
  let I' := I.map f
  let J' := J.map f
  have hKp : K ≤ p := by
    have h := hp.annihilator_le
    rw [Submodule.annihilator_top (R := A) (M := A ⧸ K), Ideal.annihilator_quotient] at h
    exact h
  have hIp : I ≤ p := le_sup_left.trans hKp
  have hJp : J ≤ p := le_sup_right.trans hKp
  have hI' : I' ≤ M := map_le_atPrime_maximal I p hIp
  have hJ' : J' ≤ M := map_le_atPrime_maximal J p hJp
  have cI := smoothConormalAtPrime (k := k) I p hIp
  have cJ := smoothConormalAtPrime (k := k) J p hJp
  have hI := primeAndHeightOfConormal I' hI' cI
  have hJ := primeAndHeightOfConormal J' hJ' cJ
  let n := I'.spanFinrank + J'.spanFinrank
  have hn : (K.map f).spanFinrank ≤ n := by
    rw [Ideal.map_sup]
    exact spanFinrank_sup_le' I' J'
  -- Compare the two smooth ideals at specializations of the same minimal prime.
  have hh : (n : ℕ∞) ≤ (K.map f).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf fun Q => le_iInf fun hQ => ?_
    let q := Q.under A
    have hq : q ∈ K.minimalPrimes := by
      rwa [IsLocalization.minimalPrimes_map p.primeCompl] at hQ
    letI : q.IsPrime := hq.isPrime
    have hqp : q ≤ p := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal S p]
      exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hQ.isPrime.ne_top)
    obtain ⟨m, hqm, htrans⟩ := hgood q hq
    have hIm := (le_sup_left : I ≤ K).trans (hq.le.trans hqm)
    have hJm := (le_sup_right : J ≤ K).trans (hq.le.trans hqm)
    let B := Localization.AtPrime m.asIdeal
    let b := algebraMap A B
    have hIb : I.map b ≤ maximalIdeal B := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := m.asIdeal)]
      exact Ideal.map_mono hIm
    have hJb : J.map b ≤ maximalIdeal B := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := m.asIdeal)]
      exact Ideal.map_mono hJm
    have hIbp := (primeAndHeightOfConormal _ hIb (smoothConormalAtPrime (k := k) I _ hIm)).1
    have hJbp := (primeAndHeightOfConormal _ hJb (smoothConormalAtPrime (k := k) J _ hJm)).1
    have hip := primeHeightAtSpecializations I p m.asIdeal q (le_sup_left.trans hq.le)
      hqp hqm hI.1 hIbp
    have hjp := primeHeightAtSpecializations J p m.asIdeal q (le_sup_right.trans hq.le)
      hqp hqm hJ.1 hJbp
    have hqheight := (transverseMinimalPrime (k := k) I J hq m.asIdeal hqm htrans).2
    change (↑n : ℕ∞) ≤ Q.height
    rw [← IsLocalization.height_under p.primeCompl Q]
    change (↑n : ℕ∞) ≤ q.height
    rw [hqheight, ← hip, ← hjp, hI.2, hJ.2]
    exact Nat.cast_add _ _ |>.le
  obtain ⟨e, he⟩ := localizedQuotientAssoc K p hp
  have hM : M ∈ associatedPrimes S (S ⧸ K.map f) :=
    (isAssociatedPrime_iff_exists_injective_linearMap _ _).mpr
      ⟨(maximalIdeal.isMaximal S).isPrime, e, he⟩
  have hmin : M ∈ (K.map f).minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le
      (map_le_atPrime_maximal K p hKp)
      ((associatedHeightOfExpectedHeight _ n hn hh M hM).trans hh)
  have hpmin : p ∈ K.minimalPrimes := by
    rwa [IsLocalization.minimalPrimes_map p.primeCompl, Set.mem_preimage,
      IsLocalization.AtPrime.under_maximalIdeal S p] at hmin
  obtain ⟨m, hpm, htrans⟩ := hgood p hpmin
  rw [(transverseMinimalPrime (k := k) I J hpmin m.asIdeal hpm htrans).1,
    Localization.AtPrime.map_eq_maximalIdeal]
  exact (maximalIdeal.isMaximal S).isPrime.isRadical

theorem OMA.solution : type_of% @OMA.S_mo_271642.main := by
  intro X π hπ _ _ I₁ I₂ h₁ h₂ hcodim
  letI := hπ
  letI := h₁
  letI := h₂
  apply radicalIdealSheaf_of_affine
  intro U
  let A := Γ(X, U)
  let a := complexSections π U
  letI : Algebra ℂ A := a.toAlgebra
  letI : Algebra.Smooth ℂ A := (complexSections_smooth π U).toAlgebra
  letI : IsRegularRing A := regularRingOfSmooth (k := ℂ)
  let I := I₁.ideal U
  let J := I₂.ideal U
  letI : Algebra.FormallySmooth ℂ (A ⧸ I) := by
    apply RingHom.formallySmooth_algebraMap.mp
    exact (complexSections_quotient_smooth π I₁ U).formallySmooth
  letI : Algebra.FormallySmooth ℂ (A ⧸ J) := by
    apply RingHom.formallySmooth_algebraMap.mp
    exact (complexSections_quotient_smooth π I₂ U).formallySmooth
  change (I ⊔ J).IsRadical
  apply radicalAtGenericallyTransverse (k := ℂ)
  intro q hq
  obtain ⟨y, hqy, hy⟩ := transverseAboveMinimalPrime π I₁ I₂ hcodim U q hq
  exact ⟨U.2.primeIdealOf y, hqy, transverseAt_chartLocalization I₁ I₂ U y hy⟩
