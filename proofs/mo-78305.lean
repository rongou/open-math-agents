import OMAStatements.S_mo_78305

/- Crux. For each universe u, let K = ULift.{u} ℚ and
A = K[s,t²,t³] ⊆ K[s,t]. Let jChart : Spec A ⟶ ℙ³_K be the
immersion on the first coordinate chart given by [1 : s : t² : t³].
Then topologicalKrullDim jChart.image ≤ 2, where jChart.image is the
scheme-theoretic image. -/

namespace OMA.Counterexample78305

open Polynomial

universe u

private lemma chain_independent {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (c : LTSeries (PrimeSpectrum A)) :
    ∃ b : Fin c.length → A, ∀ p : MvPolynomial (Fin c.length) K,
      MvPolynomial.aeval b p ∈ c.head.asIdeal → p = 0 := by
  induction c using RelSeries.inductionOn with
  | singleton q =>
    refine ⟨Fin.elim0, fun p hp ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm.surjective p
    change MvPolynomial.aeval Fin.elim0 (MvPolynomial.C a) ∈ q.asIdeal at hp
    rw [MvPolynomial.aeval_C] at hp
    by_cases ha : a = 0
    · rw [ha, MvPolynomial.isEmptyRingEquiv_symm_apply, map_zero] <;> rfl
    · exact False.elim (q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hp ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K A))))
  | cons c q hq ih =>
    change q < c.head at hq
    let Q (n : ℕ) : Prop := ∃ b : Fin n → A,
      ∀ p : MvPolynomial (Fin n) K, MvPolynomial.aeval b p ∈ q.asIdeal → p = 0
    change Q ((0 + c.length) + 1)
    rw [Nat.zero_add]
    change Q (c.length + 1)
    obtain ⟨b, hb⟩ := ih
    obtain ⟨x, hx, hxn⟩ : ∃ x, x ∈ c.head.asIdeal ∧ x ∉ q.asIdeal := by
      by_contra! h
      exact hq.not_ge (show c.head ≤ q from h)
    refine ⟨Fin.cons x b, fun p hp ↦ ?_⟩
    let f : MvPolynomial (Fin c.length) K →+* A := (MvPolynomial.aeval b).toRingHom
    let ev := Polynomial.eval₂RingHom f x
    let e := MvPolynomial.finSuccEquiv K c.length
    have he (p : MvPolynomial (Fin (c.length + 1)) K) :
        MvPolynomial.aeval (Fin.cons x b) p = ev (e p) := by
      have hom_eq : (MvPolynomial.aeval (Fin.cons x b)).toRingHom =
          ev.comp e.toRingEquiv.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          have ha : e (MvPolynomial.C a) = C (MvPolynomial.C a) := e.commutes a
          simp [ev, f, ha]
        · intro i
          refine Fin.cases ?_ (fun i ↦ ?_) i
          · simp [ev, e, MvPolynomial.finSuccEquiv, MvPolynomial.optionEquivLeft]
          · simp [ev, e, f, MvPolynomial.finSuccEquiv, MvPolynomial.optionEquivLeft]
      exact congrArg (fun hom : MvPolynomial (Fin (c.length + 1)) K →+* A ↦ hom p) hom_eq
    have h0 (p : Polynomial (MvPolynomial (Fin c.length) K)) (hp : ev p ∈ q.asIdeal) :
        p.coeff 0 = 0 := by
      apply hb
      have hle : q.asIdeal ≤ c.head.asIdeal := hq.le
      have ht : ev p ∈ c.head.asIdeal := hle hp
      rw [← Polynomial.X_mul_divX_add p, map_add, map_mul] at ht
      have hh : ev (Polynomial.X * p.divX) ∈ c.head.asIdeal := by
        rw [map_mul]
        apply Ideal.mul_mem_right
        simpa [ev] using hx
      have hh' : ev (C (p.coeff 0)) ∈ c.head.asIdeal :=
        (c.head.asIdeal.add_mem_iff_right (by simpa only [map_mul] using hh)).mp ht
      simpa [ev, f] using hh'
    have hz (n : ℕ) (p : Polynomial (MvPolynomial (Fin c.length) K))
        (hp : ev p ∈ q.asIdeal) : p.coeff n = 0 := by
      induction n generalizing p with
      | zero => exact h0 p hp
      | succ n ih =>
        rw [← Polynomial.coeff_divX]
        apply ih
        have hp' : ev (Polynomial.X * p.divX) ∈ q.asIdeal := by
          have h := Polynomial.X_mul_divX_add p
          rw [h0 p hp, map_zero, add_zero] at h
          rwa [h]
        rw [map_mul] at hp'
        exact (q.isPrime.mem_or_mem hp').resolve_left (by simpa [ev] using hxn)
    apply e.injective
    rw [map_zero]
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    exact hz _ _ ((he p) ▸ hp)

private lemma poly_krull_bound {K : Type u} [Field K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) K) ≤ (n : WithBot ℕ∞) := by
  rw [ringKrullDim, Order.krullDim]
  refine sSup_le ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨b, hb⟩ := chain_independent (K := K) c
  have hi : AlgebraicIndependent K b := by
    rw [algebraicIndependent_iff]
    exact fun p hp ↦ hb p (hp ▸ c.head.asIdeal.zero_mem)
  have hd := hi.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hd
  exact Nat.cast_le.mpr (by simpa using hd)

private abbrev K := ULift.{u} ℚ

private abbrev B := Polynomial (Polynomial K)

private noncomputable def g : B := X - C X

private noncomputable def origin : B →+* K :=
  (constantCoeff : Polynomial K →+* K).comp constantCoeff

private lemma coeff_mul_one (a b : B) :
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]

private lemma coeff_g_pow_zero (n : ℕ) :
    (g ^ n).coeff 0 = (-X : Polynomial K) ^ n := by
  change constantCoeff (g ^ n) = _
  rw [map_pow]
  have hg : (constantCoeff : B →+* Polynomial K) g = -X := by
    change (constantCoeff : B →+* Polynomial K) ((X : B) - C X) = _
    calc
      _ = constantCoeff (X : B) - constantCoeff (C (X : Polynomial K)) :=
        map_sub (constantCoeff : B →+* Polynomial K) (X : B) (C X)
      _ = _ := by simp
  rw [hg]

private lemma coeff_g_pow_succ (n : ℕ) :
    (g ^ (n + 1)).coeff 1 = (n + 1 : Polynomial K) * (-X) ^ n := by
  induction n with
  | zero => simp [g]
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ, coeff_mul_one,
      coeff_g_pow_zero, ih]
    simp only [g, coeff_sub, coeff_X_zero, coeff_X_one, coeff_C_zero,
      coeff_C_ne_zero (by decide : (1 : ℕ) ≠ 0), zero_sub, sub_zero, mul_one]
    push_cast
    ring

private lemma g_prime : Prime g := prime_X_sub_C X

private lemma dvd_pow_mul_split {R : Type u} [CommRing R] [IsDomain R]
    {p : R} (hp : Prime p) (n : ℕ)
    {f h : R} (hd : f ∣ p ^ n * h) :
    ∃ (k : ℕ) (a : R), f = p ^ k * a ∧ a ∣ h := by
  induction n generalizing f with
  | zero =>
    exact ⟨0, f, by simp, by simpa using hd⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := hd
    have hb' : p * (p ^ n * h) = f * b := by
      rw [← hb, pow_succ]
      exact (mul_left_comm p (p ^ n) h).trans (mul_assoc _ _ _).symm
    have hd' : p ∣ f * b := ⟨_, hb'.symm⟩
    rcases hp.dvd_mul.mp hd' with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · have he : p ^ n * h = a * b :=
        mul_left_cancel₀ hp.ne_zero (by simpa only [mul_assoc] using hb')
      obtain ⟨k, u, rfl, hu⟩ := ih ⟨b, he⟩
      exact ⟨k + 1, u, by rw [pow_succ, ← mul_assoc, mul_comm p (p ^ k)], hu⟩
    · have he : p ^ n * h = f * c := mul_left_cancel₀ hp.ne_zero (by
        calc
          p * (p ^ n * h) = f * (p * c) := hb'
          _ = p * (f * c) := mul_left_comm f p c)
      exact ih ⟨c, he⟩

set_option maxHeartbeats 1000000 in
private theorem cusp_obstruction (f h : B) (n : ℕ)
    (hf : f.coeff 1 = 0) (hh : origin h ≠ 0)
    (hg : g ∣ f) (hd : f ∣ g ^ n * h) : False := by
  obtain ⟨k, a, rfl, ha⟩ := dvd_pow_mul_split (R := B) (p := g) (f := f) (h := h) g_prime n hd
  have hao : origin a ≠ 0 := by
    obtain ⟨b, rfl⟩ := ha
    intro hz
    simp [hz] at hh
  have hgo : origin g = 0 := by simp [origin, g]
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at hg
    obtain ⟨b, rfl⟩ := hg
    exact hao ((map_mul origin g b).trans (by rw [hgo, zero_mul]))
  | succ k =>
    rw [coeff_mul_one, coeff_g_pow_zero, coeff_g_pow_succ] at hf
    have he : (-X : Polynomial K) ^ k *
        (-X * a.coeff 1 + (k + 1 : Polynomial K) * a.coeff 0) = 0 := by
      linear_combination hf
    have hcancel := (mul_eq_zero.mp he).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr Polynomial.X_ne_zero))
    have hc := congrArg (constantCoeff : Polynomial K →+* K) hcancel
    have hao' : (constantCoeff : Polynomial K →+* K) (a.coeff 0) ≠ 0 := hao
    have hx : (constantCoeff : Polynomial K →+* K) X = 0 := by simp
    rw [map_add, map_mul, map_mul, map_neg, hx, neg_zero, zero_mul, zero_add,
      map_add, map_natCast, map_one, map_zero] at hc
    exact hao' ((mul_eq_zero.mp hc).resolve_left (by
      intro h
      have e := congrArg (ULift.ringEquiv : K ≃+* ℚ) h
      have eq : (↑k + 1 : ℚ) = 0 := by simpa only [map_add, map_natCast, map_one, map_zero] using e
      exact (by positivity : (0 : ℚ) < ↑k + 1).ne' eq))

private def cuspRing : Subring B where
  carrier := {f | f.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by
    change (C (1 : Polynomial K)).coeff 1 = 0
    exact coeff_C_ne_zero (by decide)
  add_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    simp [ha, hb]
  neg_mem' := by
    intro a ha
    change a.coeff 1 = 0 at ha
    simp [ha]
  mul_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    simp [coeff_mul_one, ha, hb]

private noncomputable def r₁ : cuspRing :=
  ⟨X ^ 2 - C (X ^ 2), by
    change (_ : B).coeff 1 = 0
    rw [coeff_sub, coeff_X_pow, coeff_C]
    norm_num⟩

private noncomputable def r₂ : cuspRing :=
  ⟨X ^ 2 * g, by change (_ : B).coeff 1 = 0; simp [coeff_mul_one, coeff_X_pow]⟩

open AlgebraicGeometry CategoryTheory

private noncomputable def chartOpen : (Spec (CommRingCat.of cuspRing)).Opens :=
  PrimeSpectrum.basicOpen r₁ ⊔ PrimeSpectrum.basicOpen r₂

private noncomputable def chartOrigin : PrimeSpectrum cuspRing :=
  ⟨RingHom.ker (origin.comp cuspRing.subtype), RingHom.ker_isPrime _⟩

private lemma chartOpen_comap (q : PrimeSpectrum B) :
    PrimeSpectrum.comap cuspRing.subtype q ∈ chartOpen ↔
      q ∈ PrimeSpectrum.basicOpen g := by
  change ((r₁ : B) ∉ q.asIdeal ∨ (r₂ : B) ∉ q.asIdeal) ↔ g ∉ q.asIdeal
  have he : (r₁ : B) = g * (X + C X) := by
    change X ^ 2 - C (X ^ 2) = _
    rw [map_pow, g]
    ring
  change ((r₁ : B) ∉ q.asIdeal ∨ X ^ 2 * g ∉ q.asIdeal) ↔ g ∉ q.asIdeal
  rw [he]
  constructor
  · rintro (hr | hr) hg
    · exact hr (q.asIdeal.mul_mem_right _ hg)
    · exact hr (q.asIdeal.mul_mem_left _ hg)
  · intro hg
    by_contra! h
    obtain ⟨h₁, h₂⟩ := h
    have hi := q.isPrime
    have hx : (X : B) ∈ q.asIdeal :=
      hi.mem_of_pow_mem 2 ((hi.mem_or_mem h₂).resolve_right hg)
    have hc : (C X : B) ∈ q.asIdeal := by
      have hh : (X + C X : B) ∈ q.asIdeal := (hi.mem_or_mem h₁).resolve_left hg
      have hs : (X + C X - X : B) ∈ q.asIdeal :=
        Ideal.sub_mem (α := B) q.asIdeal hh hx
      exact (add_sub_cancel_left (X : B) (C X)) ▸ hs
    exact hg (Ideal.sub_mem (α := B) q.asIdeal hx hc)

private lemma chartOpen_nonempty :
    (chartOpen : Set (Spec (CommRingCat.of cuspRing))).Nonempty := by
  let q : PrimeSpectrum B := ⟨⊥, Ideal.bot_prime⟩
  refine ⟨PrimeSpectrum.comap cuspRing.subtype q, (chartOpen_comap q).mpr ?_⟩
  exact fun h ↦ g_prime.ne_zero h

set_option maxHeartbeats 1000000 in
private lemma chartOpen_not_basic_near_origin (f h : cuspRing)
    (hh : chartOrigin ∈ PrimeSpectrum.basicOpen h)
    (he : PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen h =
      chartOpen ⊓ PrimeSpectrum.basicOpen h) : False := by
  change origin (h : B) ≠ 0 at hh
  have hb : PrimeSpectrum.basicOpen ((f : B) * (h : B)) =
      PrimeSpectrum.basicOpen (g * (h : B)) := by
    rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul]
    ext q
    have eq := SetLike.ext_iff.mp he (PrimeSpectrum.comap cuspRing.subtype q)
    change ((_ ∉ q.asIdeal ∧ _) ↔ (_ ∉ q.asIdeal ∧ _))
    change (((f : B) ∉ q.asIdeal ∧ (h : B) ∉ q.asIdeal) ↔
      (PrimeSpectrum.comap cuspRing.subtype q ∈ chartOpen ∧ (h : B) ∉ q.asIdeal)) at eq
    exact eq.trans (and_congr_left' (chartOpen_comap q))
  let q : PrimeSpectrum B :=
    ⟨Ideal.span {g}, (Ideal.span_singleton_prime g_prime.ne_zero).mpr g_prime⟩
  have hq : (h : B) ∉ q.asIdeal := by
    change (h : B) ∉ Ideal.span {g}
    intro hd
    obtain ⟨b, hb⟩ := (@Ideal.mem_span_singleton B _ (h : B) g).mp hd
    have hg : origin g = 0 := by simp [origin, g]
    exact hh (by rw [hb, map_mul, hg, zero_mul])
  have hfg : g ∣ (f : B) := by
    apply (@Ideal.mem_span_singleton B _ (f : B) g).mp
    change (f : B) ∈ q.asIdeal
    by_contra hf
    have eq := SetLike.ext_iff.mp hb q
    have hfh : (f : B) * (h : B) ∉ q.asIdeal :=
      fun hmem ↦ (q.isPrime.mem_or_mem hmem).elim hf hq
    exact eq.mp hfh (q.asIdeal.mul_mem_right _ (Ideal.mem_span_singleton_self g))
  have hz : PrimeSpectrum.zeroLocus ({(f : B) * (h : B)} : Set B) =
      PrimeSpectrum.zeroLocus ({g * (h : B)} : Set B) := by
    apply compl_injective
    exact (by
      simpa only [← PrimeSpectrum.basicOpen_eq_zeroLocus_compl] using
        congrArg (fun U : TopologicalSpace.Opens (PrimeSpectrum B) ↦
          (U : Set (PrimeSpectrum B))) hb)
  have hr : g * (h : B) ∈ (Ideal.span ({(f : B) * (h : B)} : Set B)).radical := by
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.zeroLocus_span, hz,
      PrimeSpectrum.mem_vanishingIdeal]
    exact fun x hx ↦ hx (Set.mem_singleton _)
  obtain ⟨n, hn⟩ := hr
  have hd : (f : B) ∣ g ^ n * (h : B) ^ n := by
    rw [← mul_pow g (h : B) n]
    exact dvd_trans (dvd_mul_right _ _)
      ((@Ideal.mem_span_singleton B _ _ ((f : B) * (h : B))).mp hn)
  exact cusp_obstruction f ((h : B) ^ n) n f.property (by simpa using pow_ne_zero n hh) hfg hd

open OMA.S_mo_78305

private abbrev grading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

noncomputable local instance (n : ℕ) : GradedAlgebra (grading n) :=
  MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1000000 in
private lemma preimage_firstCoordinate_locally {n : ℕ}
    (j : Spec (CommRingCat.of cuspRing) ⟶ projectiveSpace K n) :
    ∃ f h : cuspRing, chartOrigin ∈ PrimeSpectrum.basicOpen h ∧
      PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen h =
        (j ⁻¹ᵁ firstCoordinateOpen K n) ⊓ PrimeSpectrum.basicOpen h := by
  let 𝒰 := Proj.affineOpenCover (grading n)
  let i := 𝒰.idx (j chartOrigin)
  let k := 𝒰.f i
  have hi : j chartOrigin ∈ k.opensRange := 𝒰.covers (j chartOrigin)
  let W := j ⁻¹ᵁ k.opensRange
  have ho : chartOrigin ∈ W := hi
  obtain ⟨_, ⟨h, rfl⟩, hh, hW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open ho W.isOpen
  let l : Spec (CommRingCat.of (Localization.Away h)) ⟶ Spec (CommRingCat.of cuspRing) :=
    Spec.map (CommRingCat.ofHom (algebraMap cuspRing (Localization.Away h)))
  have lr : l.opensRange = PrimeSpectrum.basicOpen h := by
    ext x
    change x ∈ Set.range l ↔ _
    exact Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range
      (Localization.Away h) h) x
  have hr : Set.range (l ≫ j : _ ⟶ _) ⊆ Set.range k := by
    rintro _ ⟨x, rfl⟩
    exact hW (show l x ∈ PrimeSpectrum.basicOpen h by rw [← lr]; exact ⟨x, rfl⟩)
  let m := IsOpenImmersion.lift k (l ≫ j) hr
  have hm : m ≫ k = l ≫ j := IsOpenImmersion.lift_fac ..
  have hbasic : ∃ b, k ⁻¹ᵁ firstCoordinateOpen K n = PrimeSpectrum.basicOpen b := by
    exact ⟨_, Proj.awayι_preimage_basicOpen (grading n) i.2.2 i.1.2
      (MvPolynomial.isHomogeneous_X K (0 : Fin (n + 1))) (by decide)⟩
  obtain ⟨b, hb⟩ := hbasic
  obtain ⟨φ, hφ⟩ := Spec.map_surjective m
  obtain ⟨⟨f, v⟩, hf⟩ := IsLocalization.surj (Submonoid.powers h) (φ.hom b)
  refine ⟨f, h, hh, ?_⟩
  ext x
  change (x ∈ PrimeSpectrum.basicOpen f ∧ x ∈ PrimeSpectrum.basicOpen h) ↔
    (j x ∈ firstCoordinateOpen K n ∧ x ∈ PrimeSpectrum.basicOpen h)
  by_cases hx : x ∈ PrimeSpectrum.basicOpen h
  · simp only [hx, and_true]
    have hx' : x ∈ l.opensRange := lr.symm ▸ hx
    obtain ⟨y, rfl⟩ := hx'
    change (algebraMap cuspRing (Localization.Away h) f ∉ y.asIdeal) ↔ _
    rw [← hf]
    have hv : IsUnit (algebraMap cuspRing (Localization.Away h) v) :=
      IsLocalization.map_units _ v
    have he : (algebraMap cuspRing (Localization.Away h) v) ∉ y.asIdeal :=
      fun h ↦ y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hv)
    simp only [Ideal.IsPrime.mul_mem_iff_mem_or_mem y.isPrime, he, or_false]
    change (φ.hom b ∉ y.asIdeal) ↔ _
    have hmy := congrArg (fun q : Spec (CommRingCat.of (Localization.Away h)) ⟶ _ ↦ q y) hm
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hmy
    rw [← hmy]
    change (φ.hom b ∉ y.asIdeal) ↔ m y ∈ k ⁻¹ᵁ firstCoordinateOpen K n
    rw [hb, ← hφ]
    rfl
  · simp [hx]

open TopologicalSpace

private def clearRing {A F : Type u} [CommRing A] [Field F] (φ : A →+* F) (r : A) :
    Subring F where
  carrier := {v | ∃ (n : ℕ) (a : A), v * φ r ^ n = φ a}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := by
    rintro v ⟨n, a, h⟩
    exact ⟨n, -a, by simp [h]⟩
  add_mem' := by
    rintro v w ⟨n, a, hv⟩ ⟨m, b, hw⟩
    refine ⟨n + m, a * r ^ m + b * r ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add, ← hv, ← hw]
    ring
  mul_mem' := by
    rintro v w ⟨n, a, hv⟩ ⟨m, b, hw⟩
    refine ⟨n + m, a * b, ?_⟩
    rw [map_mul, pow_add, ← hv, ← hw]
    ring

private lemma spec_away_open {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    (a : A) [IsLocalization.Away a T] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A T))) := by
  exact IsOpenImmersion.of_isLocalization a

set_option maxHeartbeats 1000000 in
private lemma affine_cover_fractions {A F : Type u} [CommRing A] [Field F]
    (φ : A →+* F) (hφ : Function.Injective φ) (r : Bool → A)
    (hr : ∀ i, φ (r i) ≠ 0) (u v : F)
    (hu : ∀ i, u ∈ clearRing φ (r i)) (hv : ∀ i, v ∈ clearRing φ (r i))
    (hone : φ (r false) * u + φ (r true) * v = 1) :
    IsAffineOpen (X := Spec (CommRingCat.of A))
      (PrimeSpectrum.basicOpen (r false) ⊔ PrimeSpectrum.basicOpen (r true)) := by
  let T (i : Bool) := clearRing φ (r i)
  let S := T false ⊓ T true
  let a : A →+* S := φ.codRestrict S (fun x ↦
    ⟨⟨0, x, by simp⟩, ⟨0, x, by simp⟩⟩)
  have hST (i : Bool) : S ≤ T i := by
    cases i
    · exact inf_le_left
    · exact inf_le_right
  let b (i : Bool) : S →+* T i := Subring.inclusion (hST i)
  let c (i : Bool) : A →+* T i := (b i).comp a
  letI (i : Bool) : Algebra A (T i) := (c i).toAlgebra
  letI (i : Bool) : Algebra S (T i) := (b i).toAlgebra
  have hc (i : Bool) : IsLocalization.Away (r i) (T i) := by
    apply IsLocalization.Away.mk
    · let w : T i := ⟨(φ (r i))⁻¹, ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ (hr i), map_one]⟩⟩
      apply isUnit_iff_exists_inv.mpr
      exact ⟨w, Subtype.ext (mul_inv_cancel₀ (hr i))⟩
    · rintro ⟨z, n, x, h⟩
      exact ⟨n, x, Subtype.ext h⟩
    · intro x y h
      exact ⟨0, by simpa using hφ (congrArg Subtype.val h)⟩
  have hb (i : Bool) : IsLocalization.Away (a (r i)) (T i) := by
    apply IsLocalization.Away.mk
    · letI := hc i
      exact IsLocalization.Away.algebraMap_isUnit (r i)
    · rintro ⟨z, n, x, h⟩
      exact ⟨n, a x, Subtype.ext h⟩
    · intro x y h
      exact ⟨0, by simpa using (Subtype.ext (congrArg (fun z : T i ↦ (z : F)) h) : x = y)⟩
  let k := Spec.map (CommRingCat.ofHom a)
  let l (i : Bool) := Spec.map (CommRingCat.ofHom (b i))
  let m (i : Bool) := Spec.map (CommRingCat.ofHom (c i))
  have hm (i : Bool) : l i ≫ k = m i := by rw [← Spec.map_comp]; rfl
  letI (i : Bool) : IsLocalization.Away (r i) (T i) := hc i
  letI (i : Bool) : IsLocalization.Away (a (r i)) (T i) := hb i
  have ol (i : Bool) : IsOpenImmersion (l i) := spec_away_open (a (r i))
  have om (i : Bool) : IsOpenImmersion (m i) := spec_away_open (r i)
  have rl (i : Bool) : Set.range (l i) = (PrimeSpectrum.basicOpen (a (r i)) : Set (PrimeSpectrum S)) :=
    PrimeSpectrum.localization_away_comap_range (T i) (a (r i))
  have rm (i : Bool) : Set.range (m i) = (PrimeSpectrum.basicOpen (r i) : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (T i) (r i)
  have hsum : a (r false) * (⟨u, hu false, hu true⟩ : S) +
      a (r true) * (⟨v, hv false, hv true⟩ : S) = 1 := Subtype.ext hone
  have hcover (x : Spec (CommRingCat.of S)) : ∃ i, x ∈ Set.range (l i) := by
    by_contra! hx
    have h (i : Bool) : a (r i) ∈ x.asIdeal := by
      have hn := hx i
      rw [rl i] at hn
      exact not_not.mp hn
    have := x.asIdeal.add_mem (x.asIdeal.mul_mem_right (⟨u, hu false, hu true⟩ : S) (h false))
      (x.asIdeal.mul_mem_right (⟨v, hv false, hv true⟩ : S) (h true))
    exact x.isPrime.ne_top (x.asIdeal.eq_top_iff_one.mpr (hsum ▸ this))
  let 𝒰 : (Spec (CommRingCat.of S)).OpenCover :=
    Scheme.Cover.mkOfCovers Bool (fun i ↦ Spec (CommRingCat.of (T i))) l hcover ol
  have hinj : Function.Injective k := by
    intro x y hxy
    obtain ⟨i, x', rfl⟩ := hcover x
    have hy : y ∈ Set.range (l i) := by
      rw [rl i]
      change k y ∈ PrimeSpectrum.basicOpen (r i)
      rw [← hxy]
      have h := show m i x' ∈ Set.range (m i) from ⟨x', rfl⟩
      rw [rm i] at h
      have eh : k (l i x') = m i x' := by rw [← hm]; rfl
      rw [eh]
      exact h
    obtain ⟨y', rfl⟩ := hy
    have e : m i x' = m i y' := by simpa only [← hm, Scheme.Hom.comp_apply] using hxy
    letI := om i
    exact congrArg (l i) ((m i).isOpenEmbedding.injective e)
  letI : IsOpenImmersion k :=
    IsOpenImmersion.of_openCover_source k 𝒰 hinj (fun i ↦ by
      change IsOpenImmersion (l (i : Bool) ≫ k)
      exact (hm i).symm ▸ om i)
  have he : k.opensRange =
      PrimeSpectrum.basicOpen (r false) ⊔ PrimeSpectrum.basicOpen (r true) := by
    ext x
    change x ∈ Set.range k ↔ _
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, z, rfl⟩ := hcover y
      have hz : m i z ∈ PrimeSpectrum.basicOpen (r i) := by
        change m i z ∈ (PrimeSpectrum.basicOpen (r i) : Set (PrimeSpectrum A))
        rw [← rm i]
        exact ⟨z, rfl⟩
      have eq : k (l i z) = m i z := by rw [← hm]; rfl
      rw [eq]
      cases i
      · exact Or.inl hz
      · exact Or.inr hz
    · rintro (hx | hx)
      · have h : x ∈ Set.range (m false) := (rm false).symm ▸ hx
        obtain ⟨z, rfl⟩ := h
        exact ⟨l false z, by rw [← hm]; rfl⟩
      · have h : x ∈ Set.range (m true) := (rm true).symm ▸ hx
        obtain ⟨z, rfl⟩ := h
        exact ⟨l true z, by rw [← hm]; rfl⟩
  exact he ▸ isAffineOpen_opensRange k

private lemma coeff_pow_succ_one (p : B) (n : ℕ) :
    (p ^ (n + 1)).coeff 1 = (n + 1 : Polynomial K) * p.coeff 0 ^ n * p.coeff 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p (n + 1), coeff_mul_one, ih]
    have h : (p ^ (n + 1)).coeff 0 = p.coeff 0 ^ (n + 1) := by
      change (constantCoeff : B →+* Polynomial K) (p ^ (n + 1)) = constantCoeff p ^ (n + 1)
      exact map_pow (constantCoeff : B →+* Polynomial K) p (n + 1)
    rw [h, pow_succ]
    push_cast
    ring

set_option maxHeartbeats 1000000 in
private lemma chartOpen_affine_with {F : Type u} [Field F] (b : B.{u} →+* F)
    (bi : Function.Injective b) : IsAffineOpen chartOpen.{u} := by
  let φ : cuspRing →+* F := b.comp cuspRing.subtype
  let r : Bool → cuspRing := fun i ↦ if i then r₂ else r₁
  let q : Bool → B := fun i ↦ if i then X ^ 2 else X + C X
  have hq (i : Bool) : (r i : B) = g * q i := by
    cases i
    · change X ^ 2 - C (X ^ 2) = g * (X + C X)
      rw [map_pow, g]
      ring
    · change X ^ 2 * g = g * X ^ 2
      exact mul_comm ((X : B.{u}) ^ 2) g
  have hg : b g ≠ 0 := fun h ↦ g_prime.ne_zero (bi (h.trans (map_zero b).symm))
  have hq0 (i : Bool) : q i ≠ 0 := by
    intro h
    have e := congrArg (fun p : B ↦ p.coeff (if i then 2 else 1)) h
    cases i <;> norm_num [q, coeff_C, coeff_X, coeff_X_pow] at e
  have hr (i : Bool) : φ (r i) ≠ 0 := by
    change b (r i : B) ≠ 0
    rw [hq, map_mul]
    exact mul_ne_zero hg (fun h ↦ hq0 i (bi (h.trans (map_zero b).symm)))
  let N : B := -(g ^ 3 + 2 * X * g ^ 2 + 4 * X ^ 2 * g + 8 * X ^ 3)
  let M : B := 16 * X ^ 2
  let u : F := b N / b g ^ 5
  let v : F := b M / b g ^ 5
  have hclear (P : B) (i : Bool) (h : (q i ^ 5 * P).coeff 1 = 0) :
      b P / b g ^ 5 ∈ clearRing φ (r i) := by
    refine ⟨5, ⟨q i ^ 5 * P, h⟩, ?_⟩
    change b P / b g ^ 5 * b (r i : B) ^ 5 = b (q i ^ 5 * P)
    rw [hq, map_mul, mul_pow, map_mul, map_pow]
    calc
      _ = (b P / b g ^ 5 * b g ^ 5) * b (q i) ^ 5 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg), mul_comm]
  have hM0 : M.coeff 0 = 0 := by
    change constantCoeff M = 0
    simp [M, show constantCoeff (X : B) = 0 by simp]
  have hM1 : M.coeff 1 = 0 := by
    simp [M, coeff_mul_one, coeff_X_pow]
  have hN0 : N.coeff 0 = X ^ 3 := by
    simp [N, coeff_mul_one, coeff_g_pow_zero, coeff_X_pow] <;> ring
  have hN1 : N.coeff 1 = -5 * X ^ 2 := by
    simp [N, coeff_mul_one, coeff_g_pow_succ, coeff_g_pow_zero, coeff_X_pow, coeff_X]
    ring
  have hu (i : Bool) : u ∈ clearRing φ (r i) := by
    apply hclear
    rw [coeff_mul_one, coeff_pow_succ_one (q i) 4, hN0, hN1]
    have h0 : (q i ^ 5).coeff 0 = (q i).coeff 0 ^ 5 :=
      map_pow (constantCoeff : B →+* Polynomial K) (q i) 5
    rw [h0]
    cases i <;> simp [q, coeff_C, coeff_X, coeff_X_pow] <;> ring
  have hv (i : Bool) : v ∈ clearRing φ (r i) := by
    apply hclear
    simp [coeff_mul_one, hM0, hM1]
  have hsum : φ (r false) * u + φ (r true) * v = 1 := by
    change b (r₁ : B) * (b N / b g ^ 5) + b (r₂ : B) * (b M / b g ^ 5) = 1
    field_simp
    have he : (r₁ : B) * N + (r₂ : B) * M = g ^ 5 := by
      change (r false : B) * N + (r true : B) * M = g ^ 5
      rw [hq false, hq true]
      change g * (X + C X) * N + g * X ^ 2 * M = g ^ 5
      simp only [N, M, g]
      ring
    simpa only [map_add, map_mul, map_pow, one_mul] using congrArg b he
  exact affine_cover_fractions φ (bi.comp Subtype.val_injective) r hr u v hu hv hsum

private lemma with_fraction_field {A : Type u} [CommRing A] [IsDomain A] {Q : Prop}
    (h : ∀ (F : Type u) [Field F] (b : A →+* F), Function.Injective b → Q) : Q :=
  h (FractionRing A) (algebraMap A _) (IsFractionRing.injective A _)

private lemma chartOpen_affine : IsAffineOpen chartOpen.{u} :=
  with_fraction_field (A := B.{u}) fun _ _ b hb ↦ chartOpen_affine_with b hb

private abbrev P := MvPolynomial (Fin 4) K

private noncomputable def px (i : Fin 4) : P := MvPolynomial.X i

private lemma px_deg (i : Fin 4) : px i ∈ grading 3 1 :=
  MvPolynomial.isHomogeneous_X _ _

private abbrev chartRing (i : Fin 4) := HomogeneousLocalization.Away (grading 3) (px i)

private noncomputable def ratio (i j : Fin 4) : chartRing i :=
  HomogeneousLocalization.Away.mk _ (px_deg i) 1 (px j) (by simpa using px_deg j)

private noncomputable def cuspS : cuspRing :=
  ⟨C X, coeff_C_ne_zero (by decide)⟩

private noncomputable def cuspT₂ : cuspRing :=
  ⟨X ^ 2, by change (_ : B).coeff 1 = 0; norm_num [coeff_X_pow]⟩

private noncomputable def cuspT₃ : cuspRing :=
  ⟨X ^ 3, by change (_ : B).coeff 1 = 0; norm_num [coeff_X_pow]⟩

private noncomputable def cuspConst : K →+* cuspRing :=
  (C.comp C).codRestrict cuspRing (fun _ ↦ coeff_C_ne_zero (by decide))

private noncomputable def cuspGen : Fin 4 → cuspRing :=
  ![1, cuspS, cuspT₂, cuspT₃]

private lemma cusp_gen_surj {A : Type u} [CommRing A] (f : A →+* cuspRing)
    (hC : ∀ c, cuspConst c ∈ f.range) (hx : cuspS ∈ f.range)
    (h₂ : cuspT₂ ∈ f.range) (h₃ : cuspT₃ ∈ f.range) :
    Function.Surjective f := by
  let D := f.range.map cuspRing.subtype
  have hD (z : cuspRing) (hz : z ∈ f.range) : (z : B) ∈ D := ⟨z, hz, rfl⟩
  have hC' (p : Polynomial K) : C p ∈ D := by
    induction p using Polynomial.induction_on with
    | C c => exact hD (cuspConst c) (hC c)
    | add p q hp hq => rw [map_add]; exact D.add_mem hp hq
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact D.mul_mem ih (hD cuspS hx)
  intro z
  obtain ⟨p, hp⟩ := z
  change p.coeff 1 = 0 at hp
  have hm : p ∈ D := by
    rw [p.as_sum_support_C_mul_X_pow]
    apply Subring.sum_mem
    intro n hn
    apply D.mul_mem (hC' _)
    rcases n with _ | _ | n
    · simp
    · exact False.elim ((Polynomial.mem_support_iff.mp hn) hp)
    · have h : ∃ m, n + 2 = 2 * m ∨ n + 2 = 2 * m + 3 := by
        refine ⟨if n % 2 = 0 then n / 2 + 1 else n / 2, ?_⟩
        split <;> omega
      obtain ⟨m, h | h⟩ := h
      · rw [h, pow_mul]
        exact D.pow_mem (hD cuspT₂ h₂) m
      · rw [h, pow_add, pow_mul]
        exact D.mul_mem (D.pow_mem (hD cuspT₂ h₂) m) (hD cuspT₃ h₃)
  obtain ⟨w, ⟨a, ha⟩, eq⟩ := hm
  exact ⟨a, ha.trans (Subtype.ext eq)⟩

private noncomputable def cuspEval : P →+* cuspRing :=
  MvPolynomial.eval₂Hom cuspConst cuspGen

private lemma cuspEval_zero : cuspEval (px 0) = 1 := by simp [cuspEval, px, cuspGen]

private noncomputable def cuspChartEval : chartRing 0 →+* cuspRing :=
  (IsLocalization.Away.lift (S := Localization.Away (px 0)) (px 0)
    (g := cuspEval) (by rw [cuspEval_zero]; exact isUnit_one)).comp (algebraMap _ _)

private lemma cuspChartEval_mk (n : ℕ) (a : P) (ha : a ∈ grading 3 (n • 1)) :
    cuspChartEval (HomogeneousLocalization.Away.mk _ (px_deg 0) n a ha) = cuspEval a := by
  let L := Localization.Away (px 0)
  let lift : L →+* cuspRing :=
    IsLocalization.Away.lift (px 0) (g := cuspEval) (by rw [cuspEval_zero]; exact isUnit_one)
  change lift ((algebraMap (chartRing 0) L)
    (HomogeneousLocalization.Away.mk _ (px_deg 0) n a ha)) = _
  rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk']
  let d : Submonoid.powers (px 0) := ⟨px 0 ^ n, ⟨n, rfl⟩⟩
  change lift (IsLocalization.mk' L a d) = _
  have h := congrArg lift (IsLocalization.mk'_spec L a d)
  have hl (x : P) : lift (algebraMap P L x) = cuspEval x :=
    IsLocalization.Away.lift_eq (px 0) _ x
  rw [map_mul, hl, hl] at h
  change lift (IsLocalization.mk' L a d) * cuspEval (px 0 ^ n) = cuspEval a at h
  simpa [cuspEval_zero] using h

private lemma cuspChartEval_surj : Function.Surjective cuspChartEval := by
  apply cusp_gen_surj
  · intro c
    have hc : MvPolynomial.C c ∈ grading 3 (0 • 1) := MvPolynomial.isHomogeneous_C _ _
    exact ⟨_, (cuspChartEval_mk 0 _ hc).trans (MvPolynomial.eval₂Hom_C _ _ _)⟩
  · exact ⟨ratio 0 1, by rw [ratio, cuspChartEval_mk]; simp [cuspEval, px, cuspGen]⟩
  · exact ⟨ratio 0 2, by rw [ratio, cuspChartEval_mk]; simp [cuspEval, px, cuspGen]⟩
  · exact ⟨ratio 0 3, by rw [ratio, cuspChartEval_mk]; simp [cuspEval, px, cuspGen]⟩

private noncomputable def jChart :
    Spec (CommRingCat.of cuspRing) ⟶ projectiveSpace K 3 :=
  Spec.map (CommRingCat.ofHom cuspChartEval) ≫
    Proj.awayι (grading 3) (px 0) (px_deg 0) (by decide)

private lemma jChart_immersion : IsImmersion jChart := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom cuspChartEval)) :=
    IsClosedImmersion.spec_of_surjective _ cuspChartEval_surj
  dsimp only [jChart]
  infer_instance

private noncomputable def cuspRelation : P := px 2 ^ 3 - px 3 ^ 2 * px 0

private lemma cuspRelation_deg : cuspRelation ∈ grading 3 3 :=
  (grading 3 3).sub_mem ((px_deg 2).pow 3) (((px_deg 3).pow 2).mul (px_deg 0))

private lemma cuspRelation_ne : cuspRelation.{u} ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval (![1, 0, 1, 0] : Fin 4 → K)) h
  have : (1 : K.{u}) = 0 := by simpa [cuspRelation, px] using hh
  exact one_ne_zero this

private lemma cuspRelation_eval : cuspEval cuspRelation = 0 := by
  apply Subtype.ext
  change ((cuspEval cuspRelation : cuspRing) : B) = 0
  rw [cuspRelation, map_sub, map_mul, map_pow, map_pow, cuspEval_zero]
  have h₂ : cuspEval (px 2) = cuspT₂ := by simp [cuspEval, px, cuspGen]
  have h₃ : cuspEval (px 3) = cuspT₃ := by simp [cuspEval, px, cuspGen]
  rw [h₂, h₃]
  change (X ^ 2 : B) ^ 3 - (X ^ 3) ^ 2 * 1 = 0
  ring

private lemma jChart_basicOpen_preimage :
    jChart.{u} ⁻¹ᵁ Proj.basicOpen (grading.{u} 3) cuspRelation = ⊥ := by
  rw [jChart, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen
    (grading 3) (px_deg 0) (by decide) cuspRelation_deg (by decide)]
  ext x
  change cuspChartEval _ ∉ x.asIdeal ↔ False
  simp only [cuspChartEval_mk, pow_one, cuspRelation_eval]
  exact iff_false_intro (fun h ↦ h x.asIdeal.zero_mem)

private lemma jChart_relation (x : PrimeSpectrum cuspRing.{u}) :
    jChart.{u} x ∈ ProjectiveSpectrum.zeroLocus (grading.{u} 3) {cuspRelation} := by
  apply (ProjectiveSpectrum.mem_zeroLocus (grading.{u} 3) (jChart.{u} x) _).mpr
  apply Set.singleton_subset_iff.mpr
  by_contra hn
  have hm : x ∈ jChart.{u} ⁻¹ᵁ Proj.basicOpen (grading.{u} 3) cuspRelation := hn
  rw [jChart_basicOpen_preimage] at hm
  exact hm

private lemma cusp_chart_dim_lower :
    2 ≤ topologicalKrullDim (Spec (CommRingCat.of cuspRing.{u})) := by
  change 2 ≤ topologicalKrullDim (PrimeSpectrum cuspRing)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  let c : cuspRing →+* Polynomial K := constantCoeff.comp cuspRing.subtype
  let bot : PrimeSpectrum cuspRing := ⟨⊥, Ideal.bot_prime⟩
  let mid : PrimeSpectrum cuspRing := ⟨RingHom.ker c, RingHom.ker_isPrime _⟩
  have h₁ : bot < mid := by
    refine lt_of_le_of_ne (show bot ≤ mid from fun _ hz ↦ hz ▸ mid.asIdeal.zero_mem) (fun he ↦ ?_)
    have hm : cuspT₂ ∈ mid.asIdeal := by
      change (X ^ 2 : B).coeff 0 = 0
      simp [coeff_X_pow]
    have hz : cuspT₂ = 0 := by
      rw [← he] at hm
      exact hm
    exact (pow_ne_zero 2 (Polynomial.X_ne_zero : (X : B) ≠ 0))
      (congrArg (fun a : cuspRing ↦ (a : B)) hz)
  have h₂ : mid < chartOrigin := by
    apply lt_of_le_of_ne
    · intro a ha
      change origin (a : B) = 0
      change c a = 0 at ha
      change constantCoeff (c a) = 0
      rw [ha, map_zero]
    · intro he
      have hs : cuspS ∈ chartOrigin.asIdeal := by
        change origin (C X) = 0
        simp [origin]
      rw [← he] at hs
      have : (X : Polynomial K.{u}) = 0 := by simpa [mid, c, cuspS] using hs
      exact Polynomial.X_ne_zero this
  apply (Order.le_krullDim_iff (n := 2)).mpr
  refine ⟨((RelSeries.singleton {(a, b) : PrimeSpectrum cuspRing × PrimeSpectrum cuspRing | a < b}
    chartOrigin).cons mid ?_).cons bot ?_, ?_⟩
  · simpa using h₂
  · simpa using h₁
  · simp

set_option maxHeartbeats 1500000 in
private lemma cusp_projective_dim_upper : topologicalKrullDim (jChart.{u}).image ≤ 2 := by
  letI : Scheme.IsSeparated (Proj (grading.{u} 3)) := inferInstance
  letI : QuasiCompact jChart := quasiCompact_of_compactSpace jChart
  let f := (jChart.{u}).imageι
  let i := (jChart.{u}).toImage
  let V := ProjectiveSpectrum.zeroLocus (grading.{u} 3) {cuspRelation}
  have hc (x : (jChart.{u}).image) : f x ∈ V := by
    have hclosed : IsClosed (f ⁻¹' V) :=
      (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage f.continuous
    have hr : Set.range i ⊆ f ⁻¹' V := by
      rintro _ ⟨z, rfl⟩
      change (i ≫ f) z ∈ V
      rw [show i ≫ f = jChart from (jChart.{u}).toImage_imageι]
      exact jChart_relation z
    have h := hclosed.closure_subset_iff.mpr hr
    rw [i.denseRange.closure_eq] at h
    exact h (Set.mem_univ x)
  let gi (C : IrreducibleCloseds (jChart.{u}).image) := C.isIrreducible.genericPoint
  have hg (C : IrreducibleCloseds (jChart.{u}).image) : IsGenericPoint (gi C) (C : Set (jChart.{u}).image) :=
    C.isIrreducible.isGenericPoint_genericPoint C.isClosed
  let pt (C : IrreducibleCloseds (jChart.{u}).image) :
      ProjectiveSpectrum (grading.{u} 3) := f (gi C)
  let q (C : IrreducibleCloseds (jChart.{u}).image) : PrimeSpectrum P :=
    ⟨(pt C).asHomogeneousIdeal.toIdeal, (pt C).isPrime⟩
  have ha : StrictAnti q := by
    intro C D h
    have hs : pt D ⤳ pt C := ((hg D).specializes (h.le (hg C).mem)).map f.continuous
    refine lt_of_le_of_ne ?_ ?_
    · intro r hr
      have hD : pt D ∈ ProjectiveSpectrum.zeroLocus (grading 3) {r} :=
        (ProjectiveSpectrum.mem_zeroLocus _ _ _).mpr (Set.singleton_subset_iff.mpr hr)
      have hC := hs.mem_closed (ProjectiveSpectrum.isClosed_zeroLocus _ _) hD
      exact (ProjectiveSpectrum.mem_zeroLocus _ _ _).mp hC (Set.mem_singleton r)
    · intro he
      have he' : pt D = pt C := ProjectiveSpectrum.ext
        (HomogeneousIdeal.toIdeal_injective (congrArg PrimeSpectrum.asIdeal he))
      have e := f.isClosedEmbedding.injective he'
      apply h.ne
      apply SetLike.coe_injective
      rw [← (hg C).def, ← (hg D).def, e]
  let bot : PrimeSpectrum P := ⟨⊥, Ideal.isPrime_bot⟩
  let coeff₀ : P →+* K := MvPolynomial.constantCoeff
  let top : PrimeSpectrum P := ⟨RingHom.ker coeff₀, RingHom.ker_isPrime _⟩
  have hbot (C : IrreducibleCloseds (jChart.{u}).image) : bot < q C := by
    refine lt_of_le_of_ne (fun _ hz ↦ hz ▸ (q C).asIdeal.zero_mem) (fun he ↦ ?_)
    have hr : cuspRelation ∈ (q C).asIdeal :=
      (ProjectiveSpectrum.mem_zeroLocus _ _ _).mp (hc (gi C)) (Set.mem_singleton cuspRelation)
    rw [← he] at hr
    exact cuspRelation_ne hr
  have hproj (r : P) :
      GradedRing.proj (grading 3) 0 r = MvPolynomial.C (coeff₀ r) := by
    rw [GradedRing.proj_apply]
    change (MvPolynomial.decomposition.decompose' r 0 : P) = _
    rw [MvPolynomial.decomposition.decompose'_apply]
    exact MvPolynomial.homogeneousComponent_zero r
  have htop (C : IrreducibleCloseds (jChart.{u}).image) : q C < top := by
    refine lt_of_le_of_ne ?_ (fun he ↦ ?_)
    · intro r hr
      change coeff₀ r = 0
      by_contra hn
      have hh := ((pt C).asHomogeneousIdeal.isHomogeneous.mem_iff (grading 3)).mp hr 0
      change GradedRing.proj (grading 3) 0 r ∈ (q C).asIdeal at hh
      rw [hproj] at hh
      exact (q C).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hh ((isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C))
    · apply (pt C).not_irrelevant_le
      intro r hr
      have hh := (HomogeneousIdeal.mem_irrelevant_iff (grading 3) r).mp hr
      rw [hproj] at hh
      have hz : coeff₀ r = 0 := MvPolynomial.C_injective (Fin 4) K (by simpa only [map_zero] using hh)
      change r ∈ (q C).asIdeal
      rw [he]
      exact hz
  change Order.krullDim (IrreducibleCloseds (jChart.{u}).image) ≤ _
  rw [Order.krullDim]
  refine sSup_le ?_
  rintro _ ⟨c, rfl⟩
  let d : LTSeries (PrimeSpectrum P)ᵒᵈ := RelSeries.map c ⟨q, fun {a b} h ↦ ha (show a < b from h)⟩
  let e : LTSeries (PrimeSpectrum P) := d.reverse
  have eh : e.head = q c.last := RelSeries.head_reverse d
  have el : e.last = q c.head := RelSeries.last_reverse d
  let e₀ := e.cons bot (eh.symm ▸ hbot c.last)
  have el₀ : e₀.last = e.last := RelSeries.last_cons _ _ _
  let e₁ : LTSeries (PrimeSpectrum P) := e₀.snoc top ((el₀.trans el).symm ▸ htop c.head)
  have hd := (Order.LTSeries.length_le_krullDim e₁).trans (poly_krull_bound (K := K) 4)
  have hlen : e₁.length = c.length + 1 + 1 := by
    have h₁ : e₁.length = e₀.length + 1 := RelSeries.snoc_length _ _ _
    have h₀ : e₀.length = e.length + 1 := RelSeries.cons_length _ _ _
    have he : e.length = c.length := RelSeries.reverse_length d
    rw [h₁, h₀, he]
  rw [hlen] at hd
  have hn : c.length + 1 + 1 ≤ 4 := by exact_mod_cast hd
  have hn' : c.length ≤ 2 := by omega
  change ((c.length : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞)
  exact WithBot.coe_le_coe.mpr (ENat.coe_le_coe.mpr hn')

set_option synthInstance.maxHeartbeats 100000 in
private lemma cusp_projective_chart :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (p : Y ⟶ Spec (CommRingCat.of K))
      (e : ProjectiveEmbedding K Y p)
      (i : Spec (CommRingCat.of cuspRing) ⟶ Y), IsOpenImmersion i ∧
        topologicalKrullDim Y = 2 := by
  letI : IsImmersion jChart := jChart_immersion
  letI : Scheme.IsSeparated (Proj (grading.{u} 3)) := inferInstance
  letI : QuasiCompact jChart := quasiCompact_of_compactSpace jChart
  let i := jChart.toImage
  have hI : IsOpenImmersion i := inferInstance
  letI : IsSchemeTheoreticallyDominant i := ⟨by
    let f := jChart.imageι
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun V : (projectiveSpace K 3).affineOpens ↦ ⟨f ⁻¹ᵁ V.1, V.2.preimage f⟩)
      (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top _))
    intro V
    rw [Scheme.Hom.ker_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (jChart.toImage_app_injective V)⟩
  letI : IsReduced jChart.image := IsSchemeTheoreticallyDominant.isReduced i
  letI : IrreducibleSpace jChart.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set jChart.image)
    rw [← i.denseRange.closure_eq]
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image i i.continuous.continuousOn).closure
  let p := jChart.imageι ≫ projectiveSpaceToBase K 3
  have hd := cusp_chart_dim_lower.trans i.isOpenEmbedding.isInducing.topologicalKrullDim_le
  exact ⟨_, isIntegral_of_irreducibleSpace_of_isReduced _, p,
    ⟨3, jChart.imageι, inferInstance, rfl⟩, i, hI, le_antisymm cusp_projective_dim_upper hd⟩

end OMA.Counterexample78305

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78305.main) := by
  open AlgebraicGeometry CategoryTheory OMA.S_mo_78305 OMA.Counterexample78305 in
  intro H
  obtain ⟨Y, hY, p, e, i, hi, hdim⟩ := cusp_projective_chart
  let U := i ''ᵁ chartOpen
  have hU : (U : Set Y).Nonempty := chartOpen_nonempty.image i
  have hUa : IsAffineOpen U := i.isAffineOpen_iff_of_isOpenImmersion.mpr chartOpen_affine
  obtain ⟨_, e', he⟩ := H K Y p ⟨e⟩ hdim U hU hUa
  have he' : (U : Set Y) = e'.ι ⁻¹' (firstCoordinateOpen K e'.n : Set _) :=
    compl_injective he
  let j := i ≫ e'.ι
  have hchart : j ⁻¹ᵁ firstCoordinateOpen K e'.n = chartOpen := by
    ext x
    change e'.ι (i x) ∈ firstCoordinateOpen K e'.n ↔ x ∈ chartOpen
    change i x ∈ e'.ι ⁻¹' (firstCoordinateOpen K e'.n : Set _) ↔ _
    rw [← he']
    exact ⟨fun ⟨y, hy, e⟩ ↦ i.isOpenEmbedding.injective e ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  obtain ⟨f, h, hh, heq⟩ := preimage_firstCoordinate_locally j
  exact chartOpen_not_basic_near_origin f h hh (heq.trans (by rw [hchart]))
