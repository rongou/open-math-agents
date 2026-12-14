import OMAStatements.S_mo_280371

/- Crux. Let A and B be commutative Noetherian local ℂ-algebras and let
f : A →ₐ[ℂ] B be local. Write mA and mB for their maximal ideals. Assume that
ℂ → B / mB is surjective, B is flat over A, and F = B / (mA B) is regular.
For each n : ℕ and t : Fin n → B satisfying
  n = spanFinrank (maximalIdeal F) and mB = mA B + span (range t),
and every k : ℕ with 0 < k, the ℂ-algebra map
  A[X₁,…,Xₙ] / (mA, X₁,…,Xₙ)^k → B / mB^k
induced by f and Xᵢ ↦ tᵢ is bijective.
-/


open Filter Topology IsLocalRing OMA.S_mo_280371

universe u v

private lemma germ_isUnit {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g 0) (h : g 0 ≠ 0) :
    IsUnit (⟨Germ.ofFun g, ⟨g, hg, rfl⟩⟩ : holomorphicGerms n) := by
  let gi : holomorphicGerms n := ⟨Germ.ofFun (fun x => (g x)⁻¹), ⟨_, hg.inv h, rfl⟩⟩
  apply IsUnit.of_mul_eq_one gi
  apply Subtype.ext
  change Germ.ofFun (fun x => g x * (g x)⁻¹) = Germ.ofFun (fun _ => 1)
  apply Germ.coe_eq.mpr
  have hn : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), g x ≠ 0 :=
    hg.continuousAt.eventually_ne h
  exact hn.mono (fun x hx => mul_inv_cancel₀ hx)

private lemma analytic_residue_surjective (A : Type u) [CommRing A] [Algebra ℂ A]
    [IsLocalRing A] (hA : IsAnalyticLocalAlgebra A) :
    Function.Surjective (algebraMap ℂ (ResidueField A)) := by
  obtain ⟨_, n, q, hq⟩ := hA
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨⟨_, g, hg, rfl⟩, rfl⟩ := hq b
  let t : holomorphicGerms n := ⟨Germ.ofFun g, ⟨g, hg, rfl⟩⟩
  let c : holomorphicGerms n := algebraMap ℂ (holomorphicGerms n) (g 0)
  use g 0
  change residue A (algebraMap ℂ A (g 0)) = residue A (q t)
  rw [← q.commutes]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, residue_eq_zero_iff]
  intro hu
  obtain ⟨v, hv⟩ := hq (↑hu.unit⁻¹)
  obtain ⟨v, k, hk, rfl⟩ := v
  let vk : holomorphicGerms n := ⟨Germ.ofFun k, ⟨k, hk, rfl⟩⟩
  change q vk = _ at hv
  have hp : IsUnit (1 - (t - c) * vk) := by
    exact germ_isUnit (analyticAt_const.sub ((hg.sub analyticAt_const).mul hk)) (by simp)
  have hzero : q (1 - (t - c) * vk) = 0 := by
    rw [map_sub, map_one, map_mul, hv]
    have hmul := congrArg (fun a : A => a * (↑hu.unit⁻¹ : A)) hu.unit_spec
    rw [← hmul]
    simp
  exact not_isUnit_zero (hzero ▸ hp.map q)

private theorem finite_jet {R : Type u} [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]
    (m : Ideal R) (hr : Function.Surjective (algebraMap ℂ (R ⧸ m)))
    (n : ℕ) (hn : 0 < n) : FiniteDimensional ℂ (R ⧸ m ^ n) := by
  haveI : Module.Finite ℂ (R ⧸ m) :=
    Module.Finite.of_surjective (Algebra.linearMap ℂ (R ⧸ m)) hr
  have hle : m ^ n ≤ m := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (I := m) (show 1 ≤ n from hn)
  let e : R ⧸ m ^ n →ₐ[ℂ] R ⧸ m :=
    Ideal.Quotient.factorₐ ℂ hle
  have he : RingHom.ker e.toRingHom = m.map (Ideal.Quotient.mk (m ^ n)) :=
    Ideal.Quotient.factor_ker hle
  apply Module.finite_of_surjective_of_ker_le_nilradical e
  · exact Ideal.Quotient.factor_surjective hle
  · change RingHom.ker e.toRingHom ≤ _
    rw [he]
    apply Ideal.FG.isNilpotent_iff_le_nilradical (m.fg_of_isNoetherianRing.map _) |>.mp
    refine ⟨n, ?_⟩
    rw [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]
  · exact Ideal.fg_of_isNoetherianRing _

private theorem local_jet {R : Type u} [CommRing R] (m : Ideal R) [m.IsMaximal]
    (n : ℕ) (hn : 0 < n) : IsLocalRing (R ⧸ m ^ n) := by
  let q := Ideal.Quotient.mk (m ^ n)
  have hm : m ^ n ≤ m := by simpa only [pow_one] using Ideal.pow_le_pow_right (I := m) hn
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  refine IsLocalRing.of_unique_max_ideal ⟨m.map q, ?_, ?_⟩
  · exact Ideal.IsMaximal.map_of_surjective_of_ker_le hq (by simpa [q] using hm)
  · intro J hJ
    have hK : (J.comap q).IsMaximal := Ideal.comap_isMaximal_of_surjective q hq
    have hmn : m ^ n ≤ J.comap q := by
      rw [← Ideal.map_le_iff_le_comap]
      simp [q]
    have hmK : m ≤ J.comap q := fun r hr =>
      hK.isPrime.mem_of_pow_mem _ (hmn (Ideal.pow_mem_pow hr n))
    have heq : m = J.comap q :=
      (inferInstance : m.IsMaximal).eq_of_le hK.ne_top hmK
    exact (Ideal.map_comap_of_surjective q hq J).symm.trans (congrArg (Ideal.map q) heq.symm)

private def jetMap {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) {p : Ideal R} {q : Ideal S}
    (hf : p.map f ≤ q) (n : ℕ) : R ⧸ p ^ n →ₐ[K] S ⧸ q ^ n :=
  Ideal.quotientMapₐ (q ^ n) f
    (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))

private theorem jetMap_surjective {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) {p : Ideal R} {q : Ideal S}
    (hf : p.map f = q) (hres : Function.Surjective (jetMap f hf.le 1)) (n : ℕ) :
    Function.Surjective (jetMap f hf.le n) := by
  have hres' (x : S) : ∃ a : R, x - f a ∈ q := by
    obtain ⟨r, hr⟩ := hres (Ideal.Quotient.mk _ x)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨a, ?_⟩
    have he : Ideal.Quotient.mk (q ^ 1) (f a) = Ideal.Quotient.mk (q ^ 1) x := hr
    exact (by simpa only [pow_one] using (Ideal.Quotient.eq.mp he.symm))
  have hstep (k : ℕ) {z : S} (hz : z ∈ q ^ k) :
      ∃ a ∈ p ^ k, z - f a ∈ q ^ (k + 1) := by
    have he : (p ^ k).map f = q ^ k := by rw [Ideal.map_pow, hf]
    rw [← he, Ideal.map] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨a, ha, by simp⟩
    | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨a, ha, hxa⟩ := ihx
      obtain ⟨b, hb, hyb⟩ := ihy
      exact ⟨a + b, Ideal.add_mem _ ha hb, by
        simpa [map_add, add_sub_add_comm] using Ideal.add_mem _ hxa hyb⟩
    | smul r x hx ih =>
      obtain ⟨a, ha, hxa⟩ := ih
      obtain ⟨b, hb⟩ := hres' r
      have hxb : f a ∈ q ^ k := he ▸ Ideal.mem_map_of_mem f ha
      refine ⟨b * a, Ideal.mul_mem_left _ _ ha, ?_⟩
      rw [smul_eq_mul, map_mul, show r * x - f b * f a =
        r * (x - f a) + (r - f b) * f a by ring]
      apply Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxa)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb hxb
  have happ (k : ℕ) : ∀ z : S, ∃ a : R, z - f a ∈ q ^ k := by
    induction k with
    | zero => intro z; exact ⟨0, by simp⟩
    | succ k ih =>
      intro z
      obtain ⟨a, ha⟩ := ih z
      obtain ⟨b, _, hb⟩ := hstep k ha
      refine ⟨a + b, ?_⟩
      simpa only [map_add, ← sub_sub] using hb
  intro s
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨a, ha⟩ := happ n z
  exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.eq.mpr ha).symm⟩

private noncomputable def polynomialIdeal (σ : Type*) {A : Type*} [CommRing A] [IsLocalRing A] :
    Ideal (MvPolynomial σ A) :=
  (maximalIdeal A).map (MvPolynomial.C : A →+* MvPolynomial σ A) ⊔
    Ideal.span (Set.range MvPolynomial.X)

private lemma map_polynomialIdeal {σ A D : Type*} [CommRing A] [IsLocalRing A] [CommRing D]
    [Algebra ℂ A] [Algebra ℂ D] (y : A →ₐ[ℂ] D) (v : σ → D) :
    (polynomialIdeal σ).map (MvPolynomial.aevalTower y v) =
      (maximalIdeal A).map y ⊔ Ideal.span (Set.range v) := by
  change Ideal.map (MvPolynomial.aevalTower y v).toRingHom
    (Ideal.map MvPolynomial.C (maximalIdeal A) ⊔ Ideal.span (Set.range MvPolynomial.X)) = _
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_span, ← Set.range_comp]
  have hc : (MvPolynomial.aevalTower y v).toRingHom.comp MvPolynomial.C = y.toRingHom :=
    MvPolynomial.aevalTower_comp_C y v
  rw [hc]
  change _ ⊔ _ = (maximalIdeal A).map y.toRingHom ⊔ _
  have hv : (MvPolynomial.aevalTower y v).toRingHom ∘ MvPolynomial.X = v :=
    funext (MvPolynomial.aevalTower_X y v)
  rw [hv]

private theorem local_of_finite_target {R D : Type*} [CommRing R] [CommRing D]
    [Algebra ℂ R] [Algebra ℂ D] [IsLocalRing R] [IsLocalRing D] [FiniteDimensional ℂ D]
    (g : R →ₐ[ℂ] D) : IsLocalHom g.toRingHom := by
  haveI : Module.Finite ℂ (ResidueField D) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom ℂ D (ResidueField D)).toLinearMap
      (residue_surjective)
  have hs : Function.Surjective (algebraMap ℂ (ResidueField D)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  let h := (IsScalarTower.toAlgHom ℂ D (ResidueField D)).comp g
  have hh : Function.Surjective h := by
    intro d
    obtain ⟨c, rfl⟩ := hs d
    exact ⟨algebraMap ℂ R c, h.commutes c⟩
  have hm : RingHom.ker h.toRingHom = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective h.toRingHom hh)
  refine ⟨fun a ha => ?_⟩
  by_contra hu
  have h0 : h a = 0 := by
    have hmem : a ∈ maximalIdeal R := hu
    exact (show a ∈ RingHom.ker h.toRingHom by rwa [hm])
  have : IsUnit (h a) := ha.map (residue D)
  exact not_isUnit_zero (h0 ▸ this)

private theorem lifts_of_polynomial_jets
    {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsLocalRing A] [IsLocalRing B] {f : A →ₐ[ℂ] B}
    {n : ℕ} (t : Fin n → B)
    (hp : (polynomialIdeal (Fin n)).map (MvPolynomial.aevalTower f t) ≤ maximalIdeal B)
    (hj : ∀ k : ℕ, 0 < k → Function.Bijective (jetMap (MvPolynomial.aevalTower f t) hp k)) :
    HasArtinLifts f := by
  intro D _ _ _ _ I hI x y hxy
  have hItop : I ≠ ⊤ := by
    intro h
    have ht : (⊤ : Ideal D) ^ 2 = ⊤ := by simp [pow_two]
    exact top_ne_bot (ht.symm.trans (h ▸ hI))
  letI : Nontrivial (D ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  letI : IsLocalRing (D ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  letI : FiniteDimensional ℂ (D ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ I).toLinearMap Ideal.Quotient.mk_surjective
  haveI := local_of_finite_target y
  haveI := local_of_finite_target x
  haveI := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have ht (i : Fin n) : t i ∈ maximalIdeal B := hp (by
    have hm : MvPolynomial.X i ∈ (polynomialIdeal (Fin n) : Ideal (MvPolynomial (Fin n) A)) :=
      (le_sup_right : Ideal.span (Set.range MvPolynomial.X) ≤ _)
        (Ideal.subset_span ⟨i, rfl⟩)
    simpa using Ideal.mem_map_of_mem (MvPolynomial.aevalTower f t) hm)
  choose w hw using fun i => Ideal.Quotient.mk_surjective (x (t i))
  have hwm (i : Fin n) : w i ∈ maximalIdeal D := by
    have hxmem := map_nonunit x.toRingHom (t i) (ht i)
    change x (t i) ∈ maximalIdeal (D ⧸ I) at hxmem
    rw [← hw i] at hxmem
    change w i ∈ (maximalIdeal (D ⧸ I)).comap (Ideal.Quotient.mk I) at hxmem
    rwa [IsLocalRing.maximalIdeal_comap] at hxmem
  let e := MvPolynomial.aevalTower y w
  have he : (polynomialIdeal (Fin n)).map e ≤ maximalIdeal D := by
    rw [map_polynomialIdeal]
    exact sup_le (map_maximalIdeal_le y.toRingHom)
      (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hwm i))
  haveI : IsArtinianRing D := isArtinian_of_tower ℂ inferInstance
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := D)
  have hnil : maximalIdeal D ^ (k + 1) = ⊥ := by
    have hk' : maximalIdeal D ^ k = ⊥ := by
      simpa only [jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.zero_eq_bot] using hk
    simp [pow_succ, hk']
  have hker : (polynomialIdeal (Fin n)) ^ (k + 1) ≤ RingHom.ker e := by
    apply (Ideal.map_eq_bot_iff_le_ker e).mp
    rw [Ideal.map_pow]
    exact le_antisymm ((Ideal.pow_right_mono he _).trans hnil.le) bot_le
  let a := jetMap (MvPolynomial.aevalTower f t) hp (k + 1)
  let ea := AlgEquiv.ofBijective a (hj _ k.succ_pos)
  let z : (MvPolynomial (Fin n) A ⧸ polynomialIdeal (Fin n) ^ (k + 1)) →ₐ[ℂ] D :=
    Ideal.Quotient.liftₐ _ e (fun _ h => hker h)
  let qB := Ideal.Quotient.mkₐ ℂ (maximalIdeal B ^ (k + 1))
  let l : B →ₐ[ℂ] D := z.comp (ea.symm.toAlgHom.comp qB)
  have hl : l.comp (MvPolynomial.aevalTower f t) = e := by
    apply AlgHom.ext
    intro p
    have ha : qB (MvPolynomial.aevalTower f t p) = ea (Ideal.Quotient.mk _ p) := rfl
    change z (ea.symm (qB (MvPolynomial.aevalTower f t p))) = e p
    rw [ha, AlgEquiv.symm_apply_apply]
    rfl
  have hsur : Function.Surjective (qB.comp (MvPolynomial.aevalTower f t)) := by
    intro b
    obtain ⟨p, hp'⟩ := ea.surjective b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    exact ⟨p, hp'⟩
  have hxker : maximalIdeal B ^ (k + 1) ≤ RingHom.ker x := by
    have hmap : (maximalIdeal D).map (Ideal.Quotient.mk I) = maximalIdeal (D ⧸ I) :=
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    apply (Ideal.map_eq_bot_iff_le_ker x).mp
    rw [Ideal.map_pow]
    refine le_antisymm ((Ideal.pow_right_mono (map_maximalIdeal_le x.toRingHom) _).trans ?_) bot_le
    rw [← hmap, ← Ideal.map_pow, hnil, Ideal.map_bot]
  let xbar : B ⧸ maximalIdeal B ^ (k + 1) →ₐ[ℂ] D ⧸ I :=
    Ideal.Quotient.liftₐ _ x (fun _ h => hxker h)
  have heq : (Ideal.Quotient.mkₐ ℂ I).comp e = x.comp (MvPolynomial.aevalTower f t) := by
    apply MvPolynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      simpa [e] using (DFunLike.congr_fun hxy a).symm
    · intro i
      simpa [e] using hw i
  refine ⟨l, ?_, ?_⟩
  · have hh : (Ideal.Quotient.mkₐ ℂ I).comp (z.comp ea.symm.toAlgHom) = xbar := by
      apply AlgHom.ext
      intro b
      obtain ⟨p, rfl⟩ := hsur b
      change (Ideal.Quotient.mkₐ ℂ I) (l (MvPolynomial.aevalTower f t p)) =
        x (MvPolynomial.aevalTower f t p)
      exact
        (congrArg (Ideal.Quotient.mkₐ ℂ I) (DFunLike.congr_fun hl p)).trans
          (DFunLike.congr_fun heq p)
    exact congrArg (fun g => g.comp qB) hh
  · apply AlgHom.ext
    intro a
    simpa [e] using DFunLike.congr_fun hl (MvPolynomial.C a)


private lemma idealOfVars_eq_ker_constantCoeff (σ R : Type*) [CommRing R] :
    MvPolynomial.idealOfVars σ R = RingHom.ker MvPolynomial.constantCoeff := by
  ext x
  rw [← pow_one (MvPolynomial.idealOfVars σ R), MvPolynomial.mem_pow_idealOfVars_iff']
  rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h _ (by simp)
  · intro h i hi
    rwa [(Finsupp.degree_eq_zero_iff i).mp (by omega : i.degree = 0)]

private lemma polynomialIdeal_eq_ker (σ A : Type*) [CommRing A] [IsLocalRing A] :
    polynomialIdeal σ = RingHom.ker ((residue A).comp
      (MvPolynomial.constantCoeff : MvPolynomial σ A →+* A)) := by
  let e := (residue A).comp (MvPolynomial.constantCoeff : MvPolynomial σ A →+* A)
  have hv : MvPolynomial.idealOfVars σ A ≤ RingHom.ker e := by
    rw [idealOfVars_eq_ker_constantCoeff]
    intro x hx
    change residue A (MvPolynomial.constantCoeff x) = 0
    rw [show MvPolynomial.constantCoeff x = 0 from hx, map_zero]
  refine le_antisymm (sup_le ?_ hv) ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change residue A (MvPolynomial.constantCoeff (MvPolynomial.C x)) = 0
    rwa [MvPolynomial.constantCoeff_C, residue_eq_zero_iff]
  · intro x hx
    have hc : MvPolynomial.constantCoeff x ∈ maximalIdeal A :=
      (residue_eq_zero_iff _).mp hx
    have hrest : x - MvPolynomial.C (MvPolynomial.constantCoeff x) ∈
        MvPolynomial.idealOfVars σ A := by
      rw [idealOfVars_eq_ker_constantCoeff, RingHom.mem_ker, map_sub,
        MvPolynomial.constantCoeff_C, sub_self]
    have h1 : x - MvPolynomial.C (MvPolynomial.constantCoeff x) ∈ polynomialIdeal σ :=
      (le_sup_right : MvPolynomial.idealOfVars σ A ≤ _) hrest
    have h2 : MvPolynomial.C (MvPolynomial.constantCoeff x) ∈ polynomialIdeal σ :=
      (le_sup_left : (maximalIdeal A).map MvPolynomial.C ≤ _) (Ideal.mem_map_of_mem _ hc)
    simpa using Ideal.add_mem _ h1 h2

private lemma polynomialIdeal_isMaximal (σ A : Type*) [CommRing A] [IsLocalRing A] :
    (polynomialIdeal σ : Ideal (MvPolynomial σ A)).IsMaximal := by
  rw [polynomialIdeal_eq_ker]
  apply RingHom.ker_isMaximal_of_surjective
  exact residue_surjective.comp (fun a => ⟨MvPolynomial.C a, by simp⟩)

private theorem local_quotient {B : Type*} [CommRing B] [IsLocalRing B]
    (J : Ideal B) (hJ : J ≤ maximalIdeal B) : IsLocalRing (B ⧸ J) := by
  haveI : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    ((lt_of_le_of_lt hJ (maximalIdeal.isMaximal B).lt_top).ne)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

private theorem minimal_fiber_generators {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B]
    (f : A →ₐ[ℂ] B) [IsLocalHom f.toRingHom] :
    let J := (maximalIdeal A).map f.toRingHom
    let F := B ⧸ J
    letI : IsLocalRing F := local_quotient J (map_maximalIdeal_le f.toRingHom)
    ∃ (n : ℕ) (t : Fin n → B),
      n = (maximalIdeal F).spanFinrank ∧
      (polynomialIdeal (Fin n)).map (MvPolynomial.aevalTower f t) = maximalIdeal B := by
  dsimp only
  let J := (maximalIdeal A).map f.toRingHom
  let q := Ideal.Quotient.mk J
  have hJ : J ≤ maximalIdeal B := map_maximalIdeal_le f.toRingHom
  letI : IsLocalRing (B ⧸ J) := local_quotient J hJ
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (B ⧸ J)).fg_of_isNoetherianRing
  let e : Fin s.card ≃ s :=
    (finCongr (Fintype.card_coe s).symm).trans (Fintype.equivFin s).symm
  choose t ht using (fun i : Fin s.card => Ideal.Quotient.mk_surjective (e i : B ⧸ J))
  refine ⟨s.card, t, hs, ?_⟩
  rw [map_polynomialIdeal]
  change J ⊔ Ideal.span (Set.range t) = maximalIdeal B
  have hmap : (J ⊔ Ideal.span (Set.range t)).map q = (maximalIdeal B).map q := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
      Ideal.map_span, ← Set.range_comp, map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]
    suffices he : Set.range (q ∘ t) = (↑s : Set (B ⧸ J)) by rw [he]; exact hspan
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      change Ideal.Quotient.mk J (t i) ∈ (↑s : Set (B ⧸ J))
      rw [ht i]
      exact (e i).property
    · intro hz
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      exact ⟨i, (ht i).trans (congrArg Subtype.val hi)⟩
  have H := congrArg (Ideal.comap q) hmap
  rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, sup_eq_left.mpr hJ, sup_eq_left.mpr le_sup_left] at H
  exact H


private theorem flat_local_dim_le {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] : ringKrullDim R ≤ ringKrullDim S := by
  haveI := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
  simp only [Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
  refine iSup_le (fun l => ?_)
  obtain ⟨P, hP, hPover⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat
    (B := S) l.last.asIdeal
  letI := hP
  letI := hPover
  obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  rw [← hlen]
  exact le_iSup (fun L : LTSeries (PrimeSpectrum S) => (L.length : ℕ∞)) L

private theorem dim_mvPowerSeries_ge (K : Type*) [Field K] (n : ℕ) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) K) := by
  induction n with
  | zero =>
    simpa [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) K).toRingEquiv,
      ringKrullDim_eq_zero_of_field]
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv, Nat.cast_succ]
    exact (add_le_add_left ih 1).trans ringKrullDim_succ_le_ringKrullDim_powerseries

private theorem spanFinrank_mvPowerSeries_le (K : Type*) [Field K] (n : ℕ) :
    (maximalIdeal (MvPowerSeries (Fin n) K)).spanFinrank ≤ n := by
  let p := MvPolynomial.idealOfVars (Fin n) K
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) K
  have hp : p.IsMaximal := by
    dsimp [p]
    rw [idealOfVars_eq_ker_constantCoeff]
    exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨MvPolynomial.C a, by simp⟩)
  have hmp : (p.map (algebraMap _ (AdicCompletion p _))).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le p p le_rfl (MvPolynomial.idealOfVars_fg _ _)
  have he : Ideal.map e.toRingEquiv (Ideal.span (Set.range (MvPowerSeries.X (R := K) (σ := Fin n)))) =
      p.map (algebraMap _ (AdicCompletion p _)) := by
    simp_rw [p, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    have hfun : e.toRingEquiv ∘ MvPowerSeries.X =
        algebraMap (MvPolynomial (Fin n) K) (AdicCompletion p (MvPolynomial (Fin n) K)) ∘ MvPolynomial.X := by
      funext i
      simp [e, p, AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X,
        MvPowerSeries.toAdicCompletion_coe]
    rw [hfun]
  have hspan : maximalIdeal (MvPowerSeries (Fin n) K) = Ideal.span (Set.range MvPowerSeries.X) := by
    apply (IsLocalRing.eq_maximalIdeal _).symm
    have h := Ideal.comap_isMaximal_of_surjective e.toRingEquiv.toRingHom e.surjective
      (K := p.map (algebraMap _ (AdicCompletion p _)))
    rw [← he] at h
    change (Ideal.comap e.toRingEquiv.toRingHom (Ideal.map e.toRingEquiv.toRingHom _)).IsMaximal at h
    have hk : RingHom.ker e.toRingEquiv.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot e.toRingEquiv.toRingHom).mp e.injective
    rwa [Ideal.comap_map_of_surjective' e.toRingEquiv.toRingHom e.surjective, hk, sup_bot_eq] at h
  rw [hspan]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans (by
    rw [Set.ncard_range_of_injective (fun _ _ h => MvPowerSeries.X_inj.mp h), Nat.card_fin])

private theorem dim_mvPowerSeries_le (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) K) ≤ (n : WithBot ℕ∞) := by
  apply (ringKrullDim_le_spanFinrank_maximalIdeal _).trans
  exact_mod_cast spanFinrank_mvPowerSeries_le K n

open AdicCompletion IsLocalRing


section CompletionMap

variable {R S : Type*} [CommRing R] [CommRing S] {p : Ideal R} {q : Ideal S}

private lemma evalKer (p : Ideal R) (hp : p.FG) (n : ℕ) :
    RingHom.ker (evalₐ p n).toRingHom = (p ^ n).map (algebraMap R (AdicCompletion p R)) := by
  ext x
  trans x ∈ (eval p R n).ker
  · have hf : Function.Injective (Ideal.Quotient.factor
        (show p ^ n ≤ p ^ n • (⊤ : Ideal R) by simp)) := by
      rw [RingHom.injective_iff_ker_eq_bot, Ideal.Quotient.factor_ker]
      exact Ideal.map_mk_eq_bot_of_le (by simp)
    simp only [RingHom.mem_ker, LinearMap.mem_ker, ← factor_evalₐ_eq_eval p x
      (show p ^ n ≤ p ^ n • (⊤ : Ideal R) by simp)]
    rw [map_eq_zero_iff _ hf]
    rfl
  · simp [← pow_smul_top_eq_ker_eval hp]

private lemma transition_evalₐ (p : Ideal R) {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion p R) :
    Ideal.Quotient.factorPow p hmn (evalₐ p n x) = evalₐ p m x := by
  induction x using AdicCompletion.induction_on with
  | _ s =>
    simp only [evalₐ_mk]
    apply Ideal.Quotient.eq.mpr
    have hs : s n - s m ∈ (p ^ m • (⊤ : Ideal R)) :=
      SModEq.sub_mem.mp (s.property hmn).symm
    simpa using hs

private noncomputable def completedHomJet (f : R →+* S) (hf : p.map f ≤ q) (n : ℕ) :
    AdicCompletion p R →+* S ⧸ q ^ n :=
  (Ideal.quotientMap (q ^ n) f (Ideal.map_le_iff_le_comap.mp
    (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))).comp (evalₐ p n).toRingHom

private theorem completedHomJet_compat (f : R →+* S) (hf : p.map f ≤ q) {m n : ℕ}
    (h : m ≤ n) : (Ideal.Quotient.factorPow q h).comp (completedHomJet f hf n) =
      completedHomJet f hf m := by
  apply RingHom.ext
  intro x
  simp only [completedHomJet, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ p n x)
  rw [← transition_evalₐ p h x, ← hr]
  rfl

private noncomputable def completedHom (f : R →+* S) (hf : p.map f ≤ q) :
    AdicCompletion p R →+* AdicCompletion q S :=
  liftRingHom q (completedHomJet f hf) (completedHomJet_compat f hf)

private theorem completedHom_eval (f : R →+* S) (hf : p.map f ≤ q) (n : ℕ)
    (x : AdicCompletion p R) :
    evalₐ q n (completedHom f hf x) = Ideal.quotientMap (q ^ n) f
      (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))
      (evalₐ p n x) :=
  evalₐ_liftRingHom q (completedHomJet f hf) (completedHomJet_compat f hf) n x

private theorem completedHom_of (f : R →+* S) (hf : p.map f ≤ q) (r : R) :
    completedHom f hf (AdicCompletion.of p R r) = AdicCompletion.of q S (f r) := by
  apply ext_evalₐ
  intro n
  rw [completedHom_eval, evalₐ_of, evalₐ_of]
  rfl

private theorem completedHom_map (f : R →+* S) (hf : p.map f ≤ q) (J : Ideal R) :
    (J.map (algebraMap R (AdicCompletion p R))).map (completedHom f hf) =
      (J.map f).map (algebraMap S (AdicCompletion q S)) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1

private theorem completedHom_surjective (f : R →+* S) (hf : p.map f = q)
    (hp : p.FG) (hq : q.FG)
    (hr : Function.Surjective (Ideal.quotientMap q f (Ideal.map_le_iff_le_comap.mp hf.le))) :
    Function.Surjective (completedHom f hf.le) := by
  let I := p.map (algebraMap R (AdicCompletion p R))
  have hmap : I.map (completedHom f hf.le) = q.map (algebraMap S (AdicCompletion q S)) := by
    rw [completedHom_map, hf]
  letI : IsAdicComplete I (AdicCompletion p R) := AdicCompletion.isAdicComplete_self p hp
  haveI : IsHausdorff (I.map (completedHom f hf.le)) (AdicCompletion q S) := by
    rw [hmap]
    exact (AdicCompletion.isAdicComplete_self q hq).toIsHausdorff
  apply surjective_of_mk_map_comp_surjective (I := I)
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, hr'⟩ := hr (evalOneₐ q x)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨AdicCompletion.of p R r, ?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [hmap, ← ker_evalOneₐ_eq_map q hq, RingHom.mem_ker, map_sub, sub_eq_zero,
    completedHom_of, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalOneₐ_of]
  exact hr'

end CompletionMap

section CompletionKernel

open TensorProduct

private theorem completedHom_ker {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] (f : R →+* S) (hf : Function.Surjective f) (p : Ideal R) :
    RingHom.ker (completedHom f (q := p.map f) le_rfl) =
      (RingHom.ker f).map (algebraMap R (AdicCompletion p R)) := by
  letI : Algebra R S := f.toAlgebra
  let g : R →ₗ[R] S := Algebra.linearMap R S
  let J := RingHom.ker f
  have hgf : Function.Surjective g := hf
  haveI : Module.Finite R S := Module.Finite.of_surjective g hgf
  haveI : Module.Finite R J := inferInstance
  have hex : Function.Exact J.subtype g := LinearMap.exact_subtype_ker_map g
  have hm := AdicCompletion.map_exact (I := p) Subtype.val_injective hex hgf
  have hker (x : AdicCompletion p R) :
      completedHom f (q := p.map f) le_rfl x = 0 ↔ AdicCompletion.map p g x = 0 := by
    induction x using AdicCompletion.induction_on with
    | _ s =>
      have ha (n : ℕ) : evalₐ (p.map f) n
          (completedHom f (q := p.map f) le_rfl (AdicCompletion.mk p R s)) = 0 ↔
          eval p S n (AdicCompletion.map p g (AdicCompletion.mk p R s)) = 0 := by
        rw [completedHom_eval, evalₐ_mk, AdicCompletion.map_mk, AdicCompletion.eval_apply]
        change Ideal.Quotient.mk ((p.map f) ^ n) (f (s n)) = 0 ↔
          Submodule.Quotient.mk (p := (p ^ n • (⊤ : Submodule R S))) (g (s n)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map]
        simp only [Submodule.restrictScalars_mem, Ideal.map_pow]
        rfl
      constructor
      · intro h
        ext n
        exact (ha n).mp (by rw [h, _root_.map_zero])
      · intro h
        apply ext_evalₐ
        intro n
        rw [_root_.map_zero]
        exact (ha n).mpr (by rw [h, _root_.map_zero])
  ext x
  change completedHom f _ x = 0 ↔ _
  rw [hker]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := (hm x).mp hx
    clear hx
    obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite p J y
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r j =>
      rw [ofTensorProduct_tmul, _root_.map_smul, map_of]
      exact Ideal.mul_mem_left _ r (Ideal.mem_map_of_mem _ j.property)
    | add a b ha hb =>
      simpa only [map_add] using Ideal.add_mem _ ha hb
  · intro hx
    have hrange : J.map (algebraMap R (AdicCompletion p R)) ≤
        LinearMap.range (AdicCompletion.map p J.subtype) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨AdicCompletion.of p J ⟨j, hj⟩, map_of p J.subtype _⟩
    obtain ⟨y, rfl⟩ := hrange hx
    exact (hm _).mpr ⟨y, rfl⟩

end CompletionKernel

private theorem map_residue_polynomial_ker (A : Type u) [CommRing A] [IsLocalRing A]
    (n : ℕ) :
    RingHom.ker (MvPolynomial.map (σ := Fin n) (residue A)) =
      (maximalIdeal A).map MvPolynomial.C := by
  apply le_antisymm
  · intro p hp
    change MvPolynomial.map (residue A) p = 0 at hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro i hi
    rw [show MvPolynomial.monomial i (p.coeff i) =
      MvPolynomial.C (p.coeff i) * MvPolynomial.monomial i 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], mul_comm]
    apply Ideal.mul_mem_left
    apply Ideal.mem_map_of_mem
    apply (residue_eq_zero_iff _).mp
    simpa [MvPolynomial.coeff_map] using
      congrArg (MvPolynomial.coeff i) hp
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change MvPolynomial.map (residue A) (MvPolynomial.C a) = 0
    simp [(residue_eq_zero_iff _).mpr ha]

private theorem map_residue_polynomial_ideal (A : Type u) [CommRing A] [IsLocalRing A]
    (n : ℕ) :
    (polynomialIdeal (Fin n)).map (MvPolynomial.map (σ := Fin n) (residue A)) =
      MvPolynomial.idealOfVars (Fin n) (ResidueField A) := by
  have h0 : (RingHom.ker (MvPolynomial.map (σ := Fin n) (residue A))).map
      (MvPolynomial.map (σ := Fin n) (residue A)) = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl
  rw [polynomialIdeal, Ideal.map_sup, ← map_residue_polynomial_ker A n,
    h0, bot_sup_eq, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  have h : MvPolynomial.map (σ := Fin n) (residue A) ∘ MvPolynomial.X =
      MvPolynomial.X := funext (fun i => MvPolynomial.map_X _ i)
  rw [h]

private noncomputable def completed_quotient_equiv {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (f : R →+* S) (hf : Function.Surjective f)
    (p : Ideal R) (q : Ideal S) (hpq : p.map f = q) (J : Ideal R)
    (hJ : RingHom.ker f = J) :
    (AdicCompletion p R ⧸ J.map (algebraMap R (AdicCompletion p R))) ≃+*
      AdicCompletion q S := by
  subst q
  let g := completedHom f (p := p) (q := p.map f) le_rfl
  have hk : RingHom.ker g = J.map (algebraMap R (AdicCompletion p R)) := by
    rw [← hJ]
    exact completedHom_ker f hf p
  have hs : Function.Surjective g :=
    completedHom_surjective f rfl p.fg_of_isNoetherianRing
      (p.map f).fg_of_isNoetherianRing (Ideal.quotientMap_surjective hf)
  exact (Ideal.quotEquivOfEq hk.symm).trans (g.quotientKerEquivOfSurjective hs)

private theorem completed_fiber_comparison
    {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →ₐ[ℂ] B) [IsLocalHom f.toRingHom]
    (n : ℕ) (t : Fin n → B)
    (hp : (polynomialIdeal (Fin n)).map (MvPolynomial.aevalTower f t) = maximalIdeal B) :
    let P := MvPolynomial (Fin n) A
    let p : Ideal P := polynomialIdeal (Fin n)
    let b := maximalIdeal B
    let g := completedHom (MvPolynomial.aevalTower f t).toRingHom
      (p := p) (q := b) hp.le
    let J := (maximalIdeal A).map f.toRingHom
    let JP := (maximalIdeal A).map (MvPolynomial.C : A →+* P)
    ∃ eP : (AdicCompletion p P ⧸ JP.map (algebraMap P (AdicCompletion p P))) ≃+*
        MvPowerSeries (Fin n) (ResidueField A),
      ∃ eB : (AdicCompletion b B ⧸ J.map (algebraMap B (AdicCompletion b B))) ≃+*
        AdicCompletion (J.map (Ideal.Quotient.mk J) ⊔ b.map (Ideal.Quotient.mk J)) (B ⧸ J),
        (JP.map (algebraMap P (AdicCompletion p P))).map g =
          J.map (algebraMap B (AdicCompletion b B)) := by
  dsimp only
  let P := MvPolynomial (Fin n) A
  let p : Ideal P := polynomialIdeal (Fin n)
  let b := maximalIdeal B
  let J := (maximalIdeal A).map f.toRingHom
  let JP := (maximalIdeal A).map (MvPolynomial.C : A →+* P)
  refine ⟨?_, ?_, ?_⟩
  · exact (completed_quotient_equiv (MvPolynomial.map (residue A))
      (MvPolynomial.map_surjective _ residue_surjective) p _ (map_residue_polynomial_ideal A n)
      JP (map_residue_polynomial_ker A n)).trans
        (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) (ResidueField A)).toRingEquiv.symm
  · exact completed_quotient_equiv (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective b _
      (by rw [Ideal.map_quotient_self, bot_sup_eq]) J (Ideal.mk_ker)
  · change (JP.map (algebraMap P (AdicCompletion p P))).map
      (completedHom (MvPolynomial.aevalTower f t).toRingHom (p := p) (q := b) hp.le) =
      J.map (algebraMap B (AdicCompletion b B))
    rw [completedHom_map (p := p) (q := b) (MvPolynomial.aevalTower f t).toRingHom hp.le JP]
    dsimp only [JP, J]
    have hc : (MvPolynomial.aevalTower f t).toRingHom.comp MvPolynomial.C = f.toRingHom :=
      MvPolynomial.aevalTower_comp_C f t
    simp only [Ideal.map_map, RingHom.comp_assoc, hc]

private theorem injective_of_domain_dim {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (n : ℕ)
    (hR : ringKrullDim R ≤ (n : WithBot ℕ∞)) (hS : (n : WithBot ℕ∞) ≤ ringKrullDim S) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro r hr
  change r = 0
  by_contra hne
  have h := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero hne) hr
  have he : (↑(n + 1) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    rw [Nat.cast_succ]
    exact (add_le_add_left hS 1).trans (h.trans hR)
  have hnat : n + 1 ≤ n := by exact_mod_cast he
  omega

private theorem jet_injective_of_completion
    {K R S : Type*} [CommRing K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) {p : Ideal R} {q : Ideal S} (hf : p.map f = q)
    (hp : p.FG) (hq : q.FG)
    (hg : Function.Bijective (completedHom f.toRingHom (p := p) (q := q) hf.le))
    (n : ℕ) :
    Function.Injective (jetMap f hf.le n) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := AdicCompletion.surjective_evalₐ p n x
  obtain ⟨b, rfl⟩ := AdicCompletion.surjective_evalₐ p n y
  have hle : p.map f.toRingHom ≤ q := hf.le
  let g := completedHom f.toRingHom (p := p) (q := q) hle
  have h : AdicCompletion.evalₐ q n (g a) = AdicCompletion.evalₐ q n (g b) := by
    dsimp only [g]
    rw [completedHom_eval f.toRingHom hle, completedHom_eval f.toRingHom hle]
    exact hxy
  have hmem : g (a - b) ∈ (q ^ n).map (algebraMap S (AdicCompletion q S)) := by
    rw [← evalKer q hq, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero]
    exact h
  have hmap : ((p ^ n).map (algebraMap R (AdicCompletion p R))).map g =
      (q ^ n).map (algebraMap S (AdicCompletion q S)) := by
    dsimp only [g]
    rw [completedHom_map (p := p) (q := q) f.toRingHom hle, Ideal.map_pow]
    change ((p.map f) ^ n).map _ = _
    rw [hf]
  rw [← hmap, Ideal.mem_map_iff_of_surjective g hg.2] at hmem
  obtain ⟨w, hw, he⟩ := hmem
  have hw' := hg.1 he
  subst w
  rw [← evalKer p hp, RingHom.mem_ker, map_sub, sub_eq_zero] at hw
  exact hw

private theorem residue_polynomialComparison_surjective
    {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsLocalRing A] [IsLocalRing B] (f : A →ₐ[ℂ] B)
    {n : ℕ} (t : Fin n → B)
    (hp : (polynomialIdeal (Fin n)).map (MvPolynomial.aevalTower f t) = maximalIdeal B)
    (hr : Function.Surjective (algebraMap ℂ (ResidueField B))) :
    Function.Surjective (Ideal.quotientMap (maximalIdeal B)
      (MvPolynomial.aevalTower f t).toRingHom (Ideal.map_le_iff_le_comap.mp hp.le)) := by
  intro b
  obtain ⟨c, rfl⟩ := hr b
  refine ⟨Ideal.Quotient.mk _ (algebraMap ℂ (MvPolynomial (Fin n) A) c), ?_⟩
  change residue B ((MvPolynomial.aevalTower f t) (algebraMap ℂ _ c)) = _
  rw [AlgHom.commutes]
  rfl

private theorem polynomial_completed_surjective
    {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →ₐ[ℂ] B) {n : ℕ} (t : Fin n → B)
    (hp : (polynomialIdeal (Fin n)).map (MvPolynomial.aevalTower f t) = maximalIdeal B)
    (hr : Function.Surjective (algebraMap ℂ (ResidueField B))) :
    Function.Surjective (completedHom (MvPolynomial.aevalTower f t).toRingHom
      (p := polynomialIdeal (Fin n)) (q := maximalIdeal B) hp.le) :=
  completedHom_surjective _ hp (Ideal.fg_of_isNoetherianRing _) (Ideal.fg_of_isNoetherianRing _)
    (residue_polynomialComparison_surjective f t hp hr)

open TensorProduct LinearMap Submodule

private theorem flat_kernel_smul {A M N : Type*} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] [Module.Flat A N]
    (g : M →ₗ[A] N) (hg : Function.Surjective g) (I : Ideal A) :
    ker g ⊓ I • (⊤ : Submodule A M) ≤ I • ker g := by
  intro x hx
  have hz : g x = 0 := hx.1
  have hm : x ∈ ((range (I.subtype.rTensor M)).map (TensorProduct.lid A M).toLinearMap) := by
    rw [Submodule.map_range_rTensor_subtype_lid]
    exact hx.2
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hm
  have hn : I.subtype.rTensor N (g.lTensor I w) = 0 := by
    apply (TensorProduct.lid A N).injective
    have he : (TensorProduct.lid A N).toLinearMap ∘ₗ I.subtype.rTensor N ∘ₗ g.lTensor I =
        g ∘ₗ (TensorProduct.lid A M).toLinearMap ∘ₗ I.subtype.rTensor M := by
      ext i m
      simp
    rw [_root_.map_zero]
    change ((TensorProduct.lid A N).toLinearMap ∘ₗ I.subtype.rTensor N ∘ₗ g.lTensor I) w = 0
    rw [he]
    exact hz
  have hw : g.lTensor I w = 0 :=
    (Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
      (hn.trans (_root_.map_zero _).symm)
  obtain ⟨v, rfl⟩ := (lTensor_exact I g.exact_subtype_ker_map hg w).mp hw
  exact v.induction_on (by simp)
    (fun i m => by simpa using Submodule.smul_mem_smul i.property m.property)
    (fun a b ha hb => by simpa using Submodule.add_mem _ ha hb)

private theorem flat_injective_of_separated {A M N : Type*} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] [Module.Flat A N]
    (g : M →ₗ[A] N) (hg : Function.Surjective g) (I : Ideal A)
    (h₁ : ker g ≤ I • (⊤ : Submodule A M)) [IsHausdorff I M] :
    Function.Injective g := by
  have hpow (n : ℕ) : ker g ≤ I ^ n • (⊤ : Submodule A M) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        ker g ≤ ker g ⊓ I ^ n • (⊤ : Submodule A M) := le_inf le_rfl ih
        _ ≤ I ^ n • ker g := flat_kernel_smul g hg _
        _ ≤ I ^ n • (I • (⊤ : Submodule A M)) := smul_mono_right _ h₁
        _ = I ^ (n + 1) • (⊤ : Submodule A M) := by rw [pow_succ, mul_smul]
  intro x y hxy
  have hsub : x - y ∈ ker g := by simp [hxy]
  apply sub_eq_zero.mp
  exact (inferInstance : IsHausdorff I M).haus (x - y)
    (fun n => SModEq.zero.mpr (hpow n hsub))
private theorem flat_polynomial_jets
    {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →ₐ[ℂ] B) [IsLocalHom f.toRingHom]
    (hr : Function.Surjective (algebraMap ℂ (ResidueField B)))
    (hf : SmoothAtGerm f) (n : ℕ) (t : Fin n → B)
    (hn : letI : IsLocalRing (B ⧸ (maximalIdeal A).map f.toRingHom) :=
        local_quotient _ (map_maximalIdeal_le f.toRingHom)
      n = (maximalIdeal (B ⧸ (maximalIdeal A).map f.toRingHom)).spanFinrank)
    (hp : (polynomialIdeal (Fin n)).map (MvPolynomial.aevalTower f t) = maximalIdeal B) :
    ∀ k : ℕ, 0 < k → Function.Bijective (jetMap (MvPolynomial.aevalTower f t) hp.le k) := by
  let P := MvPolynomial (Fin n) A
  let p : Ideal P := polynomialIdeal (Fin n)
  let b := maximalIdeal B
  let C : A →+* P := MvPolynomial.C
  let J := (maximalIdeal A).map f.toRingHom
  let JP : Ideal P := (maximalIdeal A).map C
  let F := B ⧸ J
  let Pc := AdicCompletion p P
  let Bc := AdicCompletion b B
  letI : IsLocalRing F := local_quotient J (map_maximalIdeal_le f.toRingHom)
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Module.Flat A B := hf.1
  haveI : IsRegularLocalRing F := hf.2
  have hle : p.map (MvPolynomial.aevalTower f t).toRingHom ≤ b := hp.le
  let g : Pc →+* Bc := completedHom (MvPolynomial.aevalTower f t).toRingHom
    (p := p) (q := b) hle
  have hgs : Function.Surjective g := polynomial_completed_surjective f t hp hr
  obtain ⟨eP, eB, hmap⟩ := completed_fiber_comparison f n t hp
  change (JP.map (algebraMap P Pc)).map g = J.map (algebraMap B Bc) at hmap
  have hb : J.map (Ideal.Quotient.mk J) ⊔ b.map (Ideal.Quotient.mk J) = maximalIdeal F := by
    rw [Ideal.map_quotient_self, bot_sup_eq, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  let JPc := JP.map (algebraMap P Pc)
  let JBc := J.map (algebraMap B Bc)
  let gF : Pc ⧸ JPc →+* Bc ⧸ JBc :=
    Ideal.quotientMap JBc g (Ideal.map_le_iff_le_comap.mp hmap.le)
  have hgF : Function.Injective gF := by
    let g' := gF.comp eP.symm.toRingHom
    have hsurF : Function.Surjective gF :=
      Ideal.quotientMap_surjective (H := Ideal.map_le_iff_le_comap.mp hmap.le) hgs
    have hsurj : Function.Surjective g' := hsurF.comp eP.symm.surjective
    have hdim : (n : WithBot ℕ∞) ≤ ringKrullDim (Bc ⧸ JBc) := by
      rw [ringKrullDim_eq_of_ringEquiv eB]
      change (n : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion
        (J.map (Ideal.Quotient.mk J) ⊔ b.map (Ideal.Quotient.mk J)) F)
      have hFn : (n : WithBot ℕ∞) = ringKrullDim F := by
        rw [hn]
        exact IsRegularLocalRing.spanFinrank_maximalIdeal
      rw [hb, hFn]
      exact flat_local_dim_le
    letI : IsDomain (MvPowerSeries (Fin n) (ResidueField A)) := NoZeroDivisors.to_isDomain _
    have hgi := injective_of_domain_dim g' hsurj n (dim_mvPowerSeries_le _ n) hdim
    intro x y h
    apply eP.injective
    apply hgi
    simpa [g'] using h
  letI : Algebra A Pc := ((algebraMap P Pc).comp C).toAlgebra
  letI : Algebra A Bc := ((algebraMap B Bc).comp f.toRingHom).toAlgebra
  letI : Module A Pc := Algebra.toModule
  letI : Module A Bc := Algebra.toModule
  letI tower : IsScalarTower A B Bc := IsScalarTower.of_algebraMap_eq' rfl
  letI flatBC : Module.Flat B Bc := AdicCompletion.flat_of_isNoetherian b
  letI : Module.Flat A Bc := @Module.Flat.trans A B Bc _ _ _ _ _ _ tower hf.1 flatBC
  have hcomm (a : A) : g (algebraMap A Pc a) = algebraMap A Bc a := by
    change g (AdicCompletion.of p P (C a)) = AdicCompletion.of b B (f a)
    dsimp only [g]
    rw [completedHom_of (MvPolynomial.aevalTower f t).toRingHom hle]
    exact congrArg (AdicCompletion.of b B)
      (DFunLike.congr_fun (MvPolynomial.aevalTower_comp_C f t) a)
  let gₗ : Pc →ₗ[A] Bc := ({ __ := g, commutes' := hcomm } : Pc →ₐ[A] Bc).toLinearMap
  have hJm : (maximalIdeal A).map (algebraMap A Pc) = JPc := by
    change _ = Ideal.map _ (Ideal.map C _)
    rw [Ideal.map_map]
    rfl
  have hpJ : JPc ≤ p.map (algebraMap P Pc) := Ideal.map_mono le_sup_left
  letI : IsHausdorff (maximalIdeal A) Pc := ⟨fun x hx => by
    apply AdicCompletion.ext_evalₐ
    intro k
    have hk : x ∈ (maximalIdeal A)^k • (⊤ : Submodule A Pc) := SModEq.zero.mp (hx k)
    rw [Ideal.smul_top_eq_map, Ideal.map_pow, hJm] at hk
    have hmem : x ∈ (p ^ k).map (algebraMap P Pc) := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hpJ k hk
    rw [← evalKer p p.fg_of_isNoetherianRing, RingHom.mem_ker] at hmem
    simpa using hmem⟩
  have hker : LinearMap.ker gₗ ≤ maximalIdeal A • (⊤ : Submodule A Pc) := by
    intro x hx
    rw [Ideal.smul_top_eq_map, hJm, Submodule.restrictScalars_mem]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hgF
    change Ideal.Quotient.mk JBc (g x) = gF 0
    rw [_root_.map_zero]
    change g x = 0 at hx
    rw [hx, _root_.map_zero]
  have hgi : Function.Injective g :=
    flat_injective_of_separated gₗ hgs (maximalIdeal A) hker
  intro k hk
  refine ⟨jet_injective_of_completion _ hp p.fg_of_isNoetherianRing b.fg_of_isNoetherianRing
    ⟨hgi, hgs⟩ k, ?_⟩
  apply jetMap_surjective _ hp _ k
  intro z
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := (residue_polynomialComparison_surjective f t hp hr) (residue B c)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [pow_one]
  exact (Ideal.Quotient.eq.mp ha)



private theorem artin_lift_surjection
    {A B D E : Type u} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ D] [Algebra ℂ E]
    [IsLocalRing D] [FiniteDimensional ℂ D]
    {f : A →ₐ[ℂ] B} (hf : HasArtinLifts f)
    (φ : D →ₐ[ℂ] E) (hs : Function.Surjective φ)
    (hnil : (RingHom.ker φ.toRingHom) ^ 2 = ⊥)
    (x : B →ₐ[ℂ] E) (y : A →ₐ[ℂ] D) (h : x.comp f = φ.comp y) :
    ∃ z : B →ₐ[ℂ] D, φ.comp z = x ∧ z.comp f = y := by
  let K := RingHom.ker φ.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  have heq (a : D) : e ((Ideal.Quotient.mkₐ ℂ K) a) = φ a := rfl
  obtain ⟨z, hz, hy⟩ := hf D K hnil (e.symm.toAlgHom.comp x) y (by
    apply AlgHom.ext
    intro a
    apply e.injective
    change e (e.symm (x (f a))) = e ((Ideal.Quotient.mkₐ ℂ K) (y a))
    rw [e.apply_symm_apply, heq]
    exact DFunLike.congr_fun h a)
  refine ⟨z, ?_, hy⟩
  apply AlgHom.ext
  intro b
  have hb := DFunLike.congr_fun hz b
  change (Ideal.Quotient.mkₐ ℂ K) (z b) = e.symm (x b) at hb
  exact (heq (z b)).symm.trans ((congrArg e hb).trans (e.apply_symm_apply _))

private theorem split_jet_succ
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R] [IsNoetherianRing R]
    {f : A →ₐ[ℂ] B} (hf : HasArtinLifts f)
    (y : A →ₐ[ℂ] R) (g : R →ₐ[ℂ] B) (hgy : g.comp y = f)
    (p : Ideal R) [p.IsMaximal] (hr : Function.Surjective (algebraMap ℂ (R ⧸ p)))
    (b : Ideal B) (hp : p.map g = b)
    (n : ℕ) (hn : n = 0 → Function.Injective (jetMap g hp.le (n + 1)))
    (hs : Function.Surjective (jetMap g hp.le (n + 1)))
    (x : B →ₐ[ℂ] R ⧸ p ^ n)
    (hx : x.comp f = (Ideal.Quotient.mkₐ ℂ (p ^ n)).comp y)
    (hxg : (jetMap g hp.le n).comp x = Ideal.Quotient.mkₐ ℂ (b ^ n)) :
    ∃ z : B →ₐ[ℂ] R ⧸ p ^ (n + 1),
      (Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right (I := p) n.le_succ)).comp z = x ∧
      (jetMap g hp.le (n + 1)).comp z = Ideal.Quotient.mkₐ ℂ (b ^ (n + 1)) ∧
      z.comp f = (Ideal.Quotient.mkₐ ℂ (p ^ (n + 1))).comp y := by
  let Q (k : ℕ) := Ideal.Quotient.mkₐ ℂ (p ^ k)
  let QB (k : ℕ) := Ideal.Quotient.mkₐ ℂ (b ^ k)
  let τP := Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right (I := p) n.le_succ)
  let τB := Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right (I := b) n.le_succ)
  let φ := jetMap g hp.le (n + 1)
  let φ₀ := jetMap g hp.le n
  let T := (R ⧸ p ^ n) × (B ⧸ b ^ (n + 1))
  let E := AlgHom.equalizer (φ₀.comp (AlgHom.fst ℂ _ _)) (τB.comp (AlgHom.snd ℂ _ _))
  have he (r : R ⧸ p ^ (n + 1)) : φ₀ (τP r) = τB (φ r) := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rfl
  let ψ : (R ⧸ p ^ (n + 1)) →ₐ[ℂ] E :=
    (τP.prod φ).codRestrict E he
  have hker : RingHom.ker τP.toRingHom = (p ^ n).map (Q (n + 1)).toRingHom := by
    exact Ideal.Quotient.factor_ker (Ideal.pow_le_pow_right (I := p) n.le_succ)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨⟨r, s⟩, h⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    change φ₀ (Q n r) = τB s at h
    have hkerB : RingHom.ker τB.toRingHom = (b ^ n).map (QB (n + 1)).toRingHom :=
      Ideal.Quotient.factor_ker (Ideal.pow_le_pow_right (I := b) n.le_succ)
    have hmem : s - φ (Q (n + 1) r) ∈ (b ^ n).map (QB (n + 1)).toRingHom := by
      rw [← hkerB, RingHom.mem_ker, map_sub, sub_eq_zero]
      change τB s = τB (φ (Q (n + 1) r))
      rw [← he]
      exact h.symm
    have hmap : (Ideal.map (Q (n + 1)).toRingHom (p ^ n)).map φ.toRingHom = (b ^ n).map (QB (n + 1)).toRingHom := by
      rw [Ideal.map_map, show φ.toRingHom.comp (Q (n + 1)).toRingHom =
        (QB (n + 1)).toRingHom.comp g.toRingHom from rfl, ← Ideal.map_map, Ideal.map_pow]
      rw [show p.map g.toRingHom = b from hp]
    rw [← hmap, Ideal.mem_map_iff_of_surjective φ.toRingHom hs] at hmem
    obtain ⟨w, hw, hwφ⟩ := hmem
    rw [← hker, RingHom.mem_ker] at hw
    use Q (n + 1) r + w
    apply Subtype.ext
    apply Prod.ext
    · change τP (Q (n + 1) r + w) = Q n r
      rw [map_add]
      change Q n r + τP.toRingHom w = Q n r
      rw [hw, add_zero]
    · change φ (Q (n + 1) r + w) = s
      rw [map_add]
      change φ (Q (n + 1) r) + φ.toRingHom w = s
      rw [hwφ]
      abel
  have hnil : (RingHom.ker ψ.toRingHom) ^ 2 = ⊥ := by
    by_cases hzero : n = 0
    · have heq : RingHom.ker ψ.toRingHom = ⊥ := by
        apply (RingHom.injective_iff_ker_eq_bot _).mp
        intro a c h
        exact hn hzero (congrArg (fun z : E => z.val.2) h)
      rw [heq, pow_two, Ideal.bot_mul]
    have hk : RingHom.ker ψ.toRingHom ≤ RingHom.ker τP.toRingHom := by
      intro r hr
      exact congrArg (fun z : E => z.val.1) hr
    apply le_antisymm ((Ideal.pow_right_mono hk 2).trans ?_) bot_le
    rw [hker, ← Ideal.map_pow, ← pow_mul]
    exact (Ideal.map_mono (Ideal.pow_le_pow_right (by omega : n + 1 ≤ n * 2))).trans
      (Ideal.map_quotient_self (p ^ (n + 1))).le
  let xE : B →ₐ[ℂ] E := (x.prod (QB (n + 1))).codRestrict E (by
    intro z
    exact DFunLike.congr_fun hxg z)
  haveI := local_jet p (n + 1) (by omega)
  haveI := finite_jet p hr (n + 1) (by omega)
  obtain ⟨z, hz, hza⟩ := artin_lift_surjection hf ψ hsurj hnil xE ((Q (n + 1)).comp y) (by
    apply AlgHom.ext
    intro a
    apply Subtype.ext
    apply Prod.ext
    · exact DFunLike.congr_fun hx a
    · change QB (n + 1) (f a) = QB (n + 1) (g (y a))
      rw [← DFunLike.congr_fun hgy a]
      rfl)
  refine ⟨z, ?_, ?_, hza⟩
  · exact AlgHom.ext fun a => congrArg (fun z : E => z.val.1) (DFunLike.congr_fun hz a)
  · exact AlgHom.ext fun a => congrArg (fun z : E => z.val.2) (DFunLike.congr_fun hz a)

private noncomputable def splitJetTower
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R] [IsNoetherianRing R]
    {f : A →ₐ[ℂ] B} (hf : HasArtinLifts f)
    (y : A →ₐ[ℂ] R) (g : R →ₐ[ℂ] B) (hgy : g.comp y = f)
    (p : Ideal R) [p.IsMaximal] (hr : Function.Surjective (algebraMap ℂ (R ⧸ p)))
    (b : Ideal B) (hp : p.map g = b)
    (hi : Function.Injective (jetMap g hp.le 1))
    (hs : ∀ n : ℕ, Function.Surjective (jetMap g hp.le n)) :
    (n : ℕ) → {x : B →ₐ[ℂ] R ⧸ p ^ n //
      x.comp f = (Ideal.Quotient.mkₐ ℂ (p ^ n)).comp y ∧
      (jetMap g hp.le n).comp x = Ideal.Quotient.mkₐ ℂ (b ^ n)}
  | 0 => by
    letI : Subsingleton (R ⧸ p ^ (0 : ℕ)) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    letI : Subsingleton (B ⧸ b ^ (0 : ℕ)) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact ⟨default, AlgHom.ext (fun _ => Subsingleton.elim _ _),
      AlgHom.ext (fun _ => Subsingleton.elim _ _)⟩
  | n + 1 =>
    let x := splitJetTower hf y g hgy p hr b hp hi hs n
    let H := split_jet_succ hf y g hgy p hr b hp n (fun h => h ▸ hi) (hs (n + 1))
      x.val x.property.1 x.property.2
    ⟨Classical.choose H, (Classical.choose_spec H).2.2, (Classical.choose_spec H).2.1⟩

private theorem splitJetTower_succ
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R] [IsNoetherianRing R]
    {f : A →ₐ[ℂ] B} (hf : HasArtinLifts f)
    (y : A →ₐ[ℂ] R) (g : R →ₐ[ℂ] B) (hgy : g.comp y = f)
    (p : Ideal R) [p.IsMaximal] (hr : Function.Surjective (algebraMap ℂ (R ⧸ p)))
    (b : Ideal B) (hp : p.map g = b)
    (hi : Function.Injective (jetMap g hp.le 1))
    (hs : ∀ n : ℕ, Function.Surjective (jetMap g hp.le n))
    (n : ℕ) (z : B) :
    Ideal.Quotient.factorPow p n.le_succ
        ((splitJetTower hf y g hgy p hr b hp hi hs (n + 1)).val z) =
      (splitJetTower hf y g hgy p hr b hp hi hs n).val z := by
  let x := splitJetTower hf y g hgy p hr b hp hi hs n
  exact DFunLike.congr_fun
    (Classical.choose_spec (split_jet_succ hf y g hgy p hr b hp n
      (fun h => h ▸ hi) (hs (n + 1)) x.val x.property.1 x.property.2)).1 z

private theorem completed_section
    {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R] [IsNoetherianRing R] [IsLocalRing B]
    {f : A →ₐ[ℂ] B} (hf : HasArtinLifts f)
    (y : A →ₐ[ℂ] R) (g : R →ₐ[ℂ] B) (hgy : g.comp y = f)
    (p : Ideal R) [p.IsMaximal] (hr : Function.Surjective (algebraMap ℂ (R ⧸ p)))
    (hp : p.map g = maximalIdeal B)
    (hi : Function.Injective (jetMap g hp.le 1))
    (hs : ∀ n : ℕ, Function.Surjective (jetMap g hp.le n)) :
    ∃ s : AdicCompletion (maximalIdeal B) B →+* AdicCompletion p R,
      Function.RightInverse s (completedHom g.toRingHom hp.le) ∧
      ∀ a : A, s (AdicCompletion.of (maximalIdeal B) B (f a)) =
        AdicCompletion.of p R (y a) := by
  let b := maximalIdeal B
  let X := splitJetTower hf y g hgy p hr b hp hi hs
  have H (n : ℕ) : b ^ n ≤ RingHom.ker (X n).val.toRingHom := by
    by_cases hn : 0 < n
    · letI := local_jet p n hn
      letI := finite_jet p hr n hn
      letI : IsLocalHom (X n).val.toRingHom := local_of_finite_target (X n).val
      have hmax : (p ^ n).map (Ideal.Quotient.mk (p ^ n)) = (⊥ : Ideal (R ⧸ p ^ n)) :=
        Ideal.map_quotient_self _
      have hm : p.map (Ideal.Quotient.mk (p ^ n)) = maximalIdeal (R ⧸ p ^ n) := by
        apply IsLocalRing.eq_maximalIdeal
        exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact Ideal.pow_le_self (by omega))
      rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      rw [Ideal.map_pow, hm] at hmax
      exact (Ideal.pow_right_mono (map_maximalIdeal_le (X n).val.toRingHom) _).trans hmax.le
    · have h0 : n = 0 := by omega
      subst n
      letI : Subsingleton (R ⧸ p ^ (0 : ℕ)) :=
        Ideal.Quotient.subsingleton_iff.mpr (by simp)
      intro z hz
      exact Subsingleton.elim _ _
  let L (n : ℕ) : B ⧸ b ^ n →+* R ⧸ p ^ n :=
    Ideal.Quotient.lift (b ^ n) (X n).val.toRingHom (fun _ h => H n h)
  have Htrans {m n : ℕ} (h : m ≤ n) (z : B) :
      Ideal.Quotient.factorPow p h ((X n).val z) = (X m).val z := by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨r, hr'⟩ := Ideal.Quotient.mk_surjective ((X m).val z)
      rw [← hr']
      rfl
    | succ n hn ih =>
      have hcomp (v : R ⧸ p ^ (n + 1)) :
          Ideal.Quotient.factorPow p (hn.trans n.le_succ) v =
            Ideal.Quotient.factorPow p hn (Ideal.Quotient.factorPow p n.le_succ v) := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective v
        rfl
      rw [hcomp,
        splitJetTower_succ hf y g hgy p hr b hp hi hs n z]
      exact ih
  let M (n : ℕ) := (L n).comp (AdicCompletion.evalₐ b n).toRingHom
  have Hcompat {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorPow p h).comp (M n) = M m := by
    apply RingHom.ext
    intro w
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ b n w)
    change Ideal.Quotient.factorPow p h (L n (AdicCompletion.evalₐ b n w)) =
      L m (AdicCompletion.evalₐ b m w)
    rw [← transition_evalₐ b h w, ← hz]
    exact Htrans h z
  let s := AdicCompletion.liftRingHom p M Hcompat
  refine ⟨s, ?_, ?_⟩
  · intro w
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ b n (completedHom g.toRingHom hp.le (s w)) = _
    rw [completedHom_eval (p := p) (q := b) g.toRingHom hp.le n (s w)]
    change _ = AdicCompletion.evalₐ b n w
    rw [show AdicCompletion.evalₐ p n (s w) = M n w from AdicCompletion.evalₐ_liftRingHom p M Hcompat n w]
    change (jetMap g hp.le n) (L n (AdicCompletion.evalₐ b n w)) = AdicCompletion.evalₐ b n w
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ b n w)
    rw [← hz]
    exact DFunLike.congr_fun (X n).property.2 z
  · intro a
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_of]
    change L n (AdicCompletion.evalₐ b n (AdicCompletion.of b B (f a))) = _
    rw [AdicCompletion.evalₐ_of]
    exact DFunLike.congr_fun (X n).property.1 a

private theorem completion_dim_le (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsNoetherianRing (AdicCompletion (maximalIdeal R) R)] :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) ≤ ringKrullDim R := by
  classical
  let m := maximalIdeal R
  let Rc := AdicCompletion m R
  let a := algebraMap R Rc
  let mc := maximalIdeal Rc
  obtain ⟨S, hS, hc⟩ := m.exists_finset_card_eq_height_of_isNoetherianRing
  let I : Ideal R := Ideal.span (S : Set R)
  have hprimes : I.minimalPrimes = {m} := by
    ext p
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hp => ?_, fun h => h ▸ hS⟩
    have hle : p ≤ m := IsLocalRing.le_maximalIdeal hp.isPrime.ne_top
    exact le_antisymm hle (hS.2 ⟨hp.isPrime, hp.le⟩ hle)
  have hrad : I.radical = m := by rw [← Ideal.sInf_minimalPrimes, hprimes, sInf_singleton]
  have hmc : mc = m.map a := AdicCompletion.maximalIdeal_eq_map
  have hle : mc ≤ (I.map a).radical := by
    calc
      mc = m.map a := hmc
      _ = I.radical.map a := congrArg (fun J : Ideal R => J.map a) hrad.symm
      _ ≤ (I.map a).radical := I.map_radical_le a
  have hmin : mc ∈ (I.map a).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, ?_⟩
    · rw [hmc]
      exact Ideal.map_mono hS.le
    · intro p hp _
      exact hle.trans (hp.1.radical_le_iff.mpr hp.2)
  have hspan : I.map a = Ideal.span (↑(S.image a) : Set Rc) := by
    rw [Ideal.map_span, Finset.coe_image]
  rw [hspan] at hmin
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, WithBot.coe_le_coe]
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
    (hc ▸ ENat.coe_le_coe.mpr (Finset.card_image_le : (S.image a).card ≤ S.card))

private theorem cotangent_scalars_complex (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra ℂ R] : IsScalarTower ℂ (ResidueField R) (CotangentSpace R) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change (algebraMap R (ResidueField R) (algebraMap ℂ R r)) • x = r • x
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]

private theorem cotangent_finrank_complex (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra ℂ R]
    (hr : Function.Surjective (algebraMap ℂ (ResidueField R))) :
    Module.finrank ℂ (CotangentSpace R) = (maximalIdeal R).spanFinrank := by
  letI := cotangent_scalars_complex R
  have h := lift_rank_eq_of_equiv_equiv (algebraMap ℂ (ResidueField R))
    (AddEquiv.refl (CotangentSpace R)) ⟨RingHom.injective _, hr⟩
    (fun r x => (IsScalarTower.algebraMap_smul (ResidueField R) r x).symm)
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  simpa only [Module.finrank, Cardinal.toNat_lift] using congrArg Cardinal.toNat h

private theorem cotangent_finite_complex (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra ℂ R]
    (hr : Function.Surjective (algebraMap ℂ (ResidueField R))) :
    FiniteDimensional ℂ (CotangentSpace R) := by
  letI := cotangent_scalars_complex R
  letI : Module.Finite ℂ (ResidueField R) :=
    Module.Finite.of_surjective (Algebra.linearMap ℂ (ResidueField R)) hr
  exact Module.Finite.trans (ResidueField R) _

private theorem injective_of_local_section {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T] [IsNoetherianRing R] [IsNoetherianRing T]
    [Algebra ℂ R] [Algebra ℂ T] (g : R →ₐ[ℂ] T) (s : T →ₐ[ℂ] R)
    (hs : Function.RightInverse s g)
    (hr : Function.Surjective (algebraMap ℂ (ResidueField R)))
    (ht : Function.Surjective (algebraMap ℂ (ResidueField T)))
    (hspan : (maximalIdeal R).spanFinrank ≤ (maximalIdeal T).spanFinrank) :
    Function.Injective g := by
  letI : IsLocalHom g.toRingHom := IsLocalHom.of_surjective _ hs.surjective
  letI : IsLocalHom s.toRingHom := ⟨fun x hx => by
    have h := hx.map g.toRingHom
    change IsUnit (g (s x)) at h
    rwa [hs] at h⟩
  let m := maximalIdeal R
  let n := maximalIdeal T
  have hg : m ≤ n.comap g := Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le g.toRingHom)
  have hsm : n ≤ m.comap s := Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le s.toRingHom)
  let C := Ideal.mapCotangent m n g hg
  have hC : Function.Surjective C := by
    intro x
    obtain ⟨y, rfl⟩ := n.toCotangent_surjective x
    use m.toCotangent ⟨s y, hsm y.2⟩
    rw [Ideal.mapCotangent_toCotangent]
    congr 1
    exact Subtype.ext (hs y)
  letI := cotangent_finite_complex R hr
  letI := cotangent_finite_complex T ht
  have hfin : Module.finrank ℂ (CotangentSpace R) ≤ Module.finrank ℂ (CotangentSpace T) := by
    rwa [cotangent_finrank_complex R hr, cotangent_finrank_complex T ht]
  have hci : Function.Injective C :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin.antisymm (LinearMap.finrank_le_finrank_of_surjective hC))).mpr hC
  let K := RingHom.ker g.toRingHom
  have hK : K ≤ m := by
    intro x hx
    have hx' : g x = 0 := hx
    exact (show ¬ IsUnit x from fun hu => by simpa [hx'] using hu.map g)
  have hK2 : K ≤ m ^ 2 := by
    intro x hx
    apply (m.toCotangent_eq_zero ⟨x, hK hx⟩).mp
    apply hci
    change Ideal.mapCotangent m n g hg (m.toCotangent ⟨x, hK hx⟩) = _
    rw [Ideal.mapCotangent_toCotangent, _root_.map_zero]
    have e : (⟨g x, hg (hK hx)⟩ : n) = 0 := Subtype.ext (show g x = 0 from hx)
    rw [e, _root_.map_zero]
  let e := s.comp g
  have hdiff (x : R) : x - e x ∈ K := by
    change g (x - s (g x)) = 0
    rw [map_sub, hs, sub_self]
  have he (x : R) (hx : x ∈ m ^ 2) : x - e x ∈ m * K := by
    rw [pow_two] at hx
    refine Submodule.mul_induction_on (M := (m : Submodule R R))
      (N := (m : Submodule R R)) (C := fun x => x - e x ∈ m * K) hx ?_ ?_
    · intro a ha b hb
      have ha' : e a ∈ m := hsm (hg ha)
      have H : a * b - e (a * b) = b * (a - e a) + e a * (b - e b) := by
        rw [map_mul]
        ring
      rw [H]
      exact (m * K).add_mem (Ideal.mul_mem_mul hb (hdiff a)) (Ideal.mul_mem_mul ha' (hdiff b))
    · intro x y hx hy
      rw [map_add, add_sub_add_comm]
      exact (m * K).add_mem hx hy
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m K K.fg_of_isNoetherianRing
  · intro x hx
    have hx' : e x = 0 := by
      change s (g x) = 0
      rw [show g x = 0 from hx, _root_.map_zero]
    rw [Ideal.smul_eq_mul]
    simpa only [hx', sub_zero] using he x (hK2 hx)
  · change m ≤ (⊥ : Ideal R).jacobson
    rw [Ideal.jacobson_bot, ringJacobson_eq_maximalIdeal]

private theorem flat_of_faithfullyFlat_tower (R S T : Type*)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Module.FaithfullyFlat S T] [Module.Flat R T] :
    Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro N _ _ U
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := T)
    (U.subtype) Subtype.val_injective
  let L := TensorProduct.AlgebraTensorModule.lTensor S S U.subtype
  change Function.Injective L
  apply (Module.FaithfullyFlat.lTensor_injective_iff_injective S T L).mp
  open TensorProduct.AlgebraTensorModule in
  rw [← coe_lTensor (A := S), ← EquivLike.injective_comp (cancelBaseChange R S S _ _),
    ← LinearEquiv.coe_coe, ← LinearMap.coe_comp, lTensor_comp_cancelBaseChange,
    LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.comp_injective] at h
  exact h

private theorem residue_scalars_commute {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T] [Algebra ℂ R] [Algebra ℂ T]
    (g : R →ₐ[ℂ] T) [IsLocalHom g.toRingHom] (a : ℂ) :
    ResidueField.map g.toRingHom (algebraMap ℂ (ResidueField R) a) =
      algebraMap ℂ (ResidueField T) a := by
  change residue T (g (algebraMap ℂ R a)) = residue T (algebraMap ℂ T a)
  rw [g.commutes]

private theorem residue_map_surjective_of_surjective {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T] (g : R →+* T) [IsLocalHom g]
    (hg : Function.Surjective g) : Function.Surjective (ResidueField.map g) := by
  intro z
  obtain ⟨z, rfl⟩ := residue_surjective z
  obtain ⟨w, rfl⟩ := hg z
  exact ⟨residue R w, ResidueField.map_residue g w⟩

private theorem residue_scalars_of_surjective_map {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T] [Algebra ℂ R] [Algebra ℂ T]
    (g : R →ₐ[ℂ] T) [IsLocalHom g.toRingHom]
    (hg : Function.Surjective (ResidueField.map g.toRingHom)) :
    Function.Surjective (algebraMap ℂ (ResidueField R)) ↔
      Function.Surjective (algebraMap ℂ (ResidueField T)) := by
  constructor
  · intro h z
    obtain ⟨w, rfl⟩ := hg z
    obtain ⟨c, rfl⟩ := h w
    exact ⟨c, (residue_scalars_commute g c).symm⟩
  · intro h z
    obtain ⟨c, hc⟩ := h (ResidueField.map g.toRingHom z)
    exact ⟨c, (RingHom.injective (ResidueField.map g.toRingHom))
      ((residue_scalars_commute g c).trans hc)⟩

private theorem residue_polynomial_scalars {A : Type*}
    [CommRing A] [Algebra ℂ A] [IsLocalRing A] (n : ℕ)
    (hr : Function.Surjective (algebraMap ℂ (ResidueField A))) :
    Function.Surjective (algebraMap ℂ
      (MvPolynomial (Fin n) A ⧸ (polynomialIdeal (Fin n) : Ideal (MvPolynomial (Fin n) A)))) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := hr (residue A (MvPolynomial.constantCoeff p))
  refine ⟨c, Ideal.Quotient.eq.mpr ?_⟩
  rw [polynomialIdeal_eq_ker, RingHom.mem_ker, map_sub]
  change residue A (MvPolynomial.constantCoeff (MvPolynomial.C (algebraMap ℂ A c))) -
    residue A (MvPolynomial.constantCoeff p) = 0
  rw [MvPolynomial.constantCoeff_C]
  exact sub_eq_zero.mpr hc

private theorem smooth_of_artin_lifts
    {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →ₐ[ℂ] B) [IsLocalHom f.toRingHom]
    (hrA : Function.Surjective (algebraMap ℂ (ResidueField A)))
    (hrB : Function.Surjective (algebraMap ℂ (ResidueField B)))
    (hf : HasArtinLifts f) (n : ℕ) (t : Fin n → B)
    (hn : letI : IsLocalRing (B ⧸ (maximalIdeal A).map f.toRingHom) :=
        local_quotient _ (map_maximalIdeal_le f.toRingHom)
      n = (maximalIdeal (B ⧸ (maximalIdeal A).map f.toRingHom)).spanFinrank)
    (hp : (polynomialIdeal (Fin n)).map (MvPolynomial.aevalTower f t) = maximalIdeal B) :
    SmoothAtGerm f := by
  let P := MvPolynomial (Fin n) A
  let p : Ideal P := polynomialIdeal (Fin n)
  let b := maximalIdeal B
  let y : A →ₐ[ℂ] P := IsScalarTower.toAlgHom ℂ A P
  let G : P →ₐ[ℂ] B := MvPolynomial.aevalTower f t
  have hy : G.comp y = f := AlgHom.ext (MvPolynomial.aevalTower_C f t)
  letI : p.IsMaximal := polynomialIdeal_isMaximal (Fin n) A
  have hrP : Function.Surjective (algebraMap ℂ (P ⧸ p)) := residue_polynomial_scalars n hrA
  have hrP1 : Function.Surjective (algebraMap ℂ (P ⧸ p ^ 1)) := by
    exact (congrArg (fun I : Ideal P => Function.Surjective (algebraMap ℂ (P ⧸ I)))
      (pow_one p)).mpr hrP
  have hrB1 : Function.Surjective (algebraMap ℂ (B ⧸ b ^ 1)) := by
    exact (congrArg (fun I : Ideal B => Function.Surjective (algebraMap ℂ (B ⧸ I)))
      (pow_one b)).mpr hrB
  letI : IsLocalRing (B ⧸ b ^ 1) := local_jet b 1 (by omega)
  have hi : Function.Injective (jetMap G hp.le 1) := by
    intro x z h
    obtain ⟨a, rfl⟩ := hrP1 x
    obtain ⟨c, rfl⟩ := hrP1 z
    rw [(jetMap G hp.le 1).commutes, (jetMap G hp.le 1).commutes] at h
    rw [(RingHom.injective (algebraMap ℂ (B ⧸ b ^ 1))) h]
  have hs : ∀ k : ℕ, Function.Surjective (jetMap G hp.le k) := by
    apply jetMap_surjective G hp
    intro x
    obtain ⟨a, rfl⟩ := hrB1 x
    exact ⟨algebraMap ℂ _ a, (jetMap G hp.le 1).commutes a⟩
  obtain ⟨s, hsec, hsa⟩ := completed_section hf y G hy p hrP hp hi hs
  let Pc := AdicCompletion p P
  let Bc := AdicCompletion b B
  let g : Pc →+* Bc := completedHom G.toRingHom hp.le
  have hg (a : A) : g (AdicCompletion.of p P (y a)) =
      AdicCompletion.of b B (f a) := by
    rw [show g (AdicCompletion.of p P (y a)) = AdicCompletion.of b B (G (y a)) from
      completedHom_of G.toRingHom hp.le (y a)]
    exact congrArg (AdicCompletion.of b B) (DFunLike.congr_fun hy a)
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Algebra A Pc := ((algebraMap P Pc).comp (algebraMap A P)).toAlgebra
  letI : Algebra A Bc := ((algebraMap B Bc).comp f.toRingHom).toAlgebra
  letI : Module A Pc := Algebra.toModule
  letI : Module A Bc := Algebra.toModule
  letI towerP := IsScalarTower.of_algebraMap_eq' (R := A) (S := P) (A := Pc) rfl
  letI towerB : IsScalarTower A B Bc := IsScalarTower.of_algebraMap_eq' rfl
  have hflat : Module.Flat A B := by
    let gA : Pc →ₐ[A] Bc := { __ := g, commutes' := hg }
    let sA : Bc →ₐ[A] Pc := { __ := s, commutes' := hsa }
    letI flatPc : Module.Flat P Pc := AdicCompletion.flat_of_isNoetherian p
    letI : Module.Flat A Pc := @Module.Flat.trans A P Pc _ _ _ _ _ _ towerP inferInstance flatPc
    letI : Module.Flat A Bc := Module.Flat.of_retract sA.toLinearMap gA.toLinearMap
      (LinearMap.ext hsec)
    letI : Module.FaithfullyFlat B Bc := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact @flat_of_faithfullyFlat_tower A B Bc _ _ _ _ _ _ towerB inferInstance inferInstance
  refine ⟨hflat, ?_⟩
  let J := (maximalIdeal A).map f.toRingHom
  let JP : Ideal P := (maximalIdeal A).map (MvPolynomial.C : A →+* P)
  let JBc := J.map (algebraMap B Bc)
  let JPc := JP.map (algebraMap P Pc)
  let F := B ⧸ J
  let R := Pc ⧸ JPc
  let T := Bc ⧸ JBc
  letI : IsLocalRing F := local_quotient J (map_maximalIdeal_le f.toRingHom)
  let Fc := AdicCompletion (maximalIdeal F) F
  obtain ⟨eP, eB', hmap⟩ := completed_fiber_comparison f n t hp
  have hb : J.map (Ideal.Quotient.mk J) ⊔ b.map (Ideal.Quotient.mk J) = maximalIdeal F := by
    rw [Ideal.map_quotient_self, bot_sup_eq, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  let eB : T ≃+* Fc := by
    change T ≃+* AdicCompletion (maximalIdeal F) F
    rw [← hb]
    exact eB'
  letI : IsLocalRing R := eP.symm.isLocalRing
  letI : IsLocalRing T := eB.symm.isLocalRing
  letI : IsNoetherianRing R := isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) (ResidueField A)) eP.symm
  letI : Algebra ℂ Pc := ((algebraMap A Pc).comp (algebraMap ℂ A)).toAlgebra
  letI : Algebra ℂ Bc := ((algebraMap A Bc).comp (algebraMap ℂ A)).toAlgebra
  let gC : Pc →ₐ[ℂ] Bc := { __ := g, commutes' := fun a => hg (algebraMap ℂ A a) }
  let sC : Bc →ₐ[ℂ] Pc := { __ := s, commutes' := fun a => hsa (algebraMap ℂ A a) }
  have hms : JBc.map s = JPc := by
    dsimp only [JBc, JPc, J, JP]
    simp only [Ideal.map_map, RingHom.comp_assoc]
    congr 1
    exact RingHom.ext hsa
  let gF : R →ₐ[ℂ] T := Ideal.quotientMapₐ JBc gC (Ideal.map_le_iff_le_comap.mp hmap.le)
  let sF : T →ₐ[ℂ] R := Ideal.quotientMapₐ JPc sC (Ideal.map_le_iff_le_comap.mp hms.le)
  have hsecF : Function.RightInverse sF gF := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (Ideal.Quotient.mk JBc) (hsec z)
  letI : IsLocalHom gF.toRingHom := IsLocalHom.of_surjective _ hsecF.surjective
  letI : IsNoetherianRing T := isNoetherianRing_of_surjective R T gF.toRingHom hsecF.surjective
  let aBc : B →ₐ[ℂ] Bc :=
    { __ := algebraMap B Bc
      commutes' := fun a => congrArg (algebraMap B Bc) (f.commutes a).symm }
  letI : IsLocalHom aBc.toRingHom :=
    AdicCompletion.algebraMap_isLocalHom_of_fg b.fg_of_isNoetherianRing
  have hrBc : Function.Surjective (algebraMap ℂ (ResidueField Bc)) :=
    (residue_scalars_of_surjective_map aBc (AdicCompletion.residueField_map_bijective B).2).mp hrB
  let mkT := Ideal.Quotient.mkₐ ℂ JBc
  letI : IsLocalHom mkT.toRingHom :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hrT : Function.Surjective (algebraMap ℂ (ResidueField T)) :=
    (residue_scalars_of_surjective_map mkT
      (residue_map_surjective_of_surjective mkT.toRingHom Ideal.Quotient.mk_surjective)).mp hrBc
  have hrR : Function.Surjective (algebraMap ℂ (ResidueField R)) :=
    (residue_scalars_of_surjective_map gF
      (residue_map_surjective_of_surjective gF.toRingHom hsecF.surjective)).mpr hrT
  have hR : (maximalIdeal R).spanFinrank ≤ n := by
    rw [← map_ringEquiv_maximalIdeal eP.symm, Ideal.spanFinrank_map_eq_of_ringEquiv]
    exact spanFinrank_mvPowerSeries_le _ n
  have hT : (maximalIdeal T).spanFinrank = n := by
    rw [← map_ringEquiv_maximalIdeal eB.symm, Ideal.spanFinrank_map_eq_of_ringEquiv,
      AdicCompletion.spanFinrank_maximalIdeal_eq, ← hn]
  have hgi : Function.Injective gF := injective_of_local_section gF sF hsecF hrR hrT (hT ▸ hR)
  let eF := (RingEquiv.ofBijective gF.toRingHom ⟨hgi, hsecF.surjective⟩).trans eB
  letI : IsNoetherianRing Fc := isNoetherianRing_of_ringEquiv R eF
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  change ((maximalIdeal F).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim F
  rw [← hn]
  calc
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) (ResidueField A)) := dim_mvPowerSeries_ge _ n
    _ = ringKrullDim Fc := ringKrullDim_eq_of_ringEquiv (eP.symm.trans eF)
    _ ≤ ringKrullDim F := completion_dim_le F

theorem OMA.solution : type_of% @OMA.S_mo_280371.main := by
  intro A B _ _ _ _ _ _ hA hB f _
  letI : IsNoetherianRing A := hA.1
  letI : IsNoetherianRing B := hB.1
  have hresA := analytic_residue_surjective A hA
  have hresB := analytic_residue_surjective B hB
  obtain ⟨n, t, hn, hp⟩ := minimal_fiber_generators f
  constructor
  · intro h
    exact lifts_of_polynomial_jets t hp.le (flat_polynomial_jets f hresB h n t hn hp)
  · intro h
    exact smooth_of_artin_lifts f hresA hresB h n t hn hp
