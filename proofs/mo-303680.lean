import OMAStatements.S_mo_303680
import Mathlib

-- Credit: @pankajarm
-- Disproof: E = I (+) I for the point ideal I = (y, z) on P^2 is not slope stable (I sits in it
-- with the same slope), but every rank-one vector-bundle subsheaf F lands in p*A for a prime p of
-- positive degree, so dim F_n <= dim A_{n-1} <= dim I_n - n.

open MvPolynomial

namespace X192W8

abbrev A3 := MvPolynomial (Fin 3) ℂ

abbrev G3 : ℕ → Submodule ℂ A3 := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ

noncomputable instance instGA3 : GradedAlgebra G3 :=
  MvPolynomial.gradedAlgebra

lemma krull3 : ringKrullDim A3 = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

lemma irr_le (p : Ideal A3) (h : ∀ i, MvPolynomial.X i ∈ p) :
    (HomogeneousIdeal.irrelevant G3).toIdeal ≤ p := by
  intro a ha
  have h0 := (HomogeneousIdeal.mem_irrelevant_iff _ a).mp ha
  rw [GradedRing.proj_apply] at h0
  have h1 : MvPolynomial.homogeneousComponent 0 a = 0 := by
    rw [← MvPolynomial.decomposition.decompose'_apply]
    exact h0
  rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at h1
  have h2 : a ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 3))) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hcon
    push Not at hcon
    have : m = 0 := by ext i; exact hcon i (Set.mem_univ _)
    subst this
    exact (MvPolynomial.mem_support_iff.mp hm) h1
  refine (Ideal.span_le.mpr ?_) h2
  rintro _ ⟨i, _, rfl⟩
  exact h i

open OMA.S_mo_303680 in
lemma polarized : IsPolarizedSurface (A := A3) G3 := by
  refine ⟨inferInstance, ?_, krull3, ?_⟩
  · show homogeneousSubmodule (Fin 3) ℂ 0 = _
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_span]
  · intro p hp
    refine ⟨by unfold Algebra.IsSmoothAt; infer_instance, ?_⟩
    have : ∃ i, MvPolynomial.X i ∉ p.asIdeal := by
      by_contra hcon
      push Not at hcon
      exact hp (irr_le _ hcon)
    obtain ⟨i, hi⟩ := this
    refine ⟨0, 1, MvPolynomial.X i, ?_, ?_, ?_, hi⟩
    · exact isHomogeneous_one (Fin 3) ℂ
    · exact MvPolynomial.isHomogeneous_X ℂ i
    · exact p.isPrime.one_notMem

/-- the point ideal (y, z) -/
noncomputable abbrev I3 : Ideal A3 := Ideal.span {X 1, X 2}

lemma I3_hom : I3.IsHomogeneous G3 := by
  apply Ideal.homogeneous_span
  rintro x (rfl | rfl)
  · exact ⟨1, isHomogeneous_X ℂ 1⟩
  · exact ⟨1, isHomogeneous_X ℂ 2⟩

lemma comp_mem_I3 {a : A3} (ha : a ∈ I3) (k : ℕ) : homogeneousComponent k a ∈ I3 :=
  MvPolynomial.homogeneousComponent_mem_of_mem I3_hom ha k

noncomputable abbrev sub3 : (↥I3) →ₗ[ℂ] A3 := I3.subtype.restrictScalars ℂ

lemma sub3_inj : Function.Injective sub3 := Subtype.val_injective

noncomputable def Q (n : ℕ) : Submodule ℂ (↥I3) := (G3 n).comap sub3

lemma mem_Q {n : ℕ} {m : ↥I3} : m ∈ Q n ↔ (m : A3) ∈ G3 n := Iff.rfl

lemma Q_internal : DirectSum.IsInternal Q := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hG := (DirectSum.Decomposition.isInternal G3).submodule_iSupIndep
  constructor
  · intro i
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have h1 : (x : A3) ∈ G3 i := hx1
    have h2 : sub3 x ∈ ⨆ j, ⨆ (_ : j ≠ i), G3 j := by
      have : Submodule.map sub3 (⨆ j, ⨆ (_ : j ≠ i), Q j) ≤ ⨆ j, ⨆ (_ : j ≠ i), G3 j := by
        rw [Submodule.map_iSup]
        refine iSup_mono fun j => ?_
        rw [Submodule.map_iSup]
        refine iSup_mono fun _ => ?_
        exact Submodule.map_comap_le _ _
      exact this ⟨x, hx2, rfl⟩
    have := (hG i).le_bot ⟨h1, h2⟩
    exact sub3_inj (by simpa using this)
  · rw [eq_top_iff]
    rintro ⟨a, ha⟩ -
    have hsum := (MvPolynomial.sum_homogeneousComponent a)
    have : (⟨a, ha⟩ : ↥I3) = ∑ k ∈ Finset.range (a.totalDegree + 1),
        (⟨homogeneousComponent k a, comp_mem_I3 ha k⟩ : ↥I3) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      exact hsum.symm
    rw [this]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Submodule.mem_iSup_of_mem k (homogeneousComponent_mem k a)

lemma X1_mem : (X 1 : A3) ∈ I3 := Ideal.subset_span (Set.mem_insert _ _)

lemma X2_mem : (X 2 : A3) ∈ I3 := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

lemma QQ_internal : DirectSum.IsInternal (fun n => (Q n).prod (Q n)) := by
  have hQ := Q_internal
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hQ ⊢
  obtain ⟨hind, htop⟩ := hQ
  constructor
  · intro i
    rw [Submodule.disjoint_def]
    rintro ⟨x1, x2⟩ ⟨h1, h2⟩ hx
    have hle : (⨆ j, ⨆ (_ : j ≠ i), (Q j).prod (Q j)) ≤
        (⨆ j, ⨆ (_ : j ≠ i), Q j).prod (⨆ j, ⨆ (_ : j ≠ i), Q j) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      apply Submodule.prod_mono
      · exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
      · exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
    obtain ⟨hx1, hx2⟩ := hle hx
    have e1 := (Submodule.disjoint_def.mp (hind i)) x1 h1 hx1
    have e2 := (Submodule.disjoint_def.mp (hind i)) x2 h2 hx2
    simp [e1, e2]
  · rw [eq_top_iff]
    rintro ⟨x1, x2⟩ -
    have h1 : x1 ∈ ⨆ j, Q j := htop ▸ Submodule.mem_top
    have h2 : x2 ∈ ⨆ j, Q j := htop ▸ Submodule.mem_top
    have k1 : Submodule.map (LinearMap.inl ℂ _ _) (⨆ j, Q j) ≤ ⨆ j, (Q j).prod (Q j) := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hy, Submodule.zero_mem _⟩
    have k2 : Submodule.map (LinearMap.inr ℂ _ _) (⨆ j, Q j) ≤ ⨆ j, (Q j).prod (Q j) := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨Submodule.zero_mem _, hy⟩
    have : ((x1, x2) : ↥I3 × ↥I3) = (x1, 0) + (0, x2) := by simp
    rw [this]
    exact Submodule.add_mem _ (k1 ⟨x1, h1, rfl⟩) (k2 ⟨x2, h2, rfl⟩)

open OMA.S_mo_303680

noncomputable def F0 : GradedTorsionFreeModule (A := A3) G3 where
  carrier := ↥I3
  scalarTower := inferInstance
  finite := inferInstance
  torsionFree := inferInstance
  piece := Q
  isInternal := Q_internal
  smul_mem := by
    intro i j a m ha hm
    show (a * (m : A3)) ∈ G3 (i + j)
    exact IsHomogeneous.mul ha hm

noncomputable def E0 : GradedTorsionFreeModule (A := A3) G3 where
  carrier := ↥I3 × ↥I3
  scalarTower := inferInstance
  finite := inferInstance
  torsionFree := inferInstance
  piece := fun n => (Q n).prod (Q n)
  isInternal := QQ_internal
  smul_mem := by
    intro i j a m ha hm
    obtain ⟨hm1, hm2⟩ := hm
    constructor
    · show (a * (m.1 : A3)) ∈ G3 (i + j)
      exact IsHomogeneous.mul ha hm1
    · show (a * (m.2 : A3)) ∈ G3 (i + j)
      exact IsHomogeneous.mul ha hm2

lemma X1_ne : (X 1 : A3) ≠ 0 := X_ne_zero 1

lemma rank_I3 : Module.finrank A3 ↥I3 = 1 := by
  apply le_antisymm
  · have := Submodule.finrank_le I3
    simpa using this
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨X 1, X1_mem⟩, fun h => X1_ne (congrArg Subtype.val h)⟩))

lemma rank_F0 : genericRank F0 = 1 := rank_I3

lemma rank_E0 : genericRank E0 = 2 := by
  show Module.finrank A3 (↥I3 × ↥I3) = 2
  apply le_antisymm
  · have hinj : Function.Injective (LinearMap.prodMap I3.subtype I3.subtype) := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [LinearMap.prodMap_apply, Submodule.subtype_apply, Prod.mk.injEq] at h
      simp [Subtype.ext h.1, Subtype.ext h.2]
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  · let u : Fin 2 → ↥I3 × ↥I3 := ![(⟨X 1, X1_mem⟩, 0), (0, ⟨X 1, X1_mem⟩)]
    have hli : LinearIndependent A3 u := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h1 := congrArg (fun z => ((z.1 : ↥I3) : A3)) hst
      have h2 := congrArg (fun z => ((z.2 : ↥I3) : A3)) hst
      simp at h1 h2
      exact ⟨h1, h2⟩
    have := hli.fintype_card_le_finrank
    simpa using this

/-- equivalence of a product submodule with the product -/
noncomputable def prodEq {V : Type} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) :
    ↥(S.prod S) ≃ₗ[ℂ] ↥S × ↥S where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance Q_fin (n : ℕ) : Module.Finite ℂ ↥(Q n) := by
  have : Module.Finite ℂ ↥(G3 n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 3) (R := ℂ) n)
  let f : ↥(Q n) →ₗ[ℂ] ↥(G3 n) := sub3.restrict (fun x hx => hx)
  refine Module.Finite.of_injective f ?_
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [f] at h'
  exact Subtype.ext (sub3_inj h')

instance Q_free (n : ℕ) : Module.Free ℂ ↥(Q n) := Module.Free.of_divisionRing ℂ ↥(Q n)

lemma dimE (n : ℕ) : normalizedHilbertFunction E0 n = (Module.finrank ℂ (Q n) : ℚ) := by
  unfold normalizedHilbertFunction
  rw [rank_E0]
  have : Module.finrank ℂ ↥(E0.piece n) = 2 * Module.finrank ℂ (Q n) := by
    show Module.finrank ℂ ↥((Q n).prod (Q n)) = _
    rw [(prodEq (Q n)).finrank_eq, Module.finrank_prod]
    ring
  rw [this]
  push_cast
  field_simp

lemma not_stable : ¬ IsSlopeStable E0 := by
  intro h
  have hsub : IsLowerRankSubsheaf F0 E0 := by
    refine ⟨by rw [rank_F0]; norm_num, by rw [rank_F0, rank_E0]; norm_num, ?_⟩
    show ∃ i : ↥I3 →ₗ[A3] ↥I3 × ↥I3, Function.Injective i ∧
      ∀ (n : ℕ) (m : ↥I3), m ∈ Q n → i m ∈ (Q n).prod (Q n)
    refine ⟨LinearMap.inl A3 ↥I3 ↥I3, LinearMap.inl_injective, ?_⟩
    intro n m hm
    exact ⟨hm, Submodule.zero_mem _⟩
  obtain ⟨ε, hε, N, hN⟩ := h F0 hsub
  have := hN (N + 1) (by omega)
  rw [dimE] at this
  have h2 : normalizedHilbertFunction F0 (N + 1) = (Module.finrank ℂ (Q (N + 1)) : ℚ) := by
    unfold normalizedHilbertFunction
    rw [rank_F0]
    simp
    rfl
  rw [h2, sub_self] at this
  have : (0 : ℚ) < ε * ((N + 1 : ℕ) : ℚ) := by positivity
  linarith

lemma local_gen {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hr : Module.finrank R M = 1)
    (P : Ideal R) [P.IsPrime]
    (hfree : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M)) :
    ∃ m0 : M, ∀ f : M, ∃ s : R, s ∉ P ∧ ∃ a : R, s • f = a • m0 := by
  have hp : P.primeCompl ≤ nonZeroDivisors R := Ideal.primeCompl_le_nonZeroDivisors P
  have h1 : Module.finrank (Localization.AtPrime P) (LocalizedModule P.primeCompl M) = 1 := by
    rw [IsLocalization.finrank_eq (Localization.AtPrime P) P.primeCompl hp,
      IsLocalizedModule.finrank_eq P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M) hp, hr]
  let b := Module.Free.chooseBasis (Localization.AtPrime P) (LocalizedModule P.primeCompl M)
  rw [Module.finrank_eq_card_chooseBasisIndex, Fintype.card_eq_one_iff] at h1
  obtain ⟨i0, hi0⟩ := h1
  have hspan : ∀ w, ∃ c : Localization.AtPrime P, w = c • b i0 := by
    intro w
    refine ⟨b.repr w i0, ?_⟩
    conv_lhs => rw [← b.sum_repr w]
    rw [Finset.sum_eq_single i0 (fun j _ hj => absurd (hi0 j) hj) (by simp)]
  obtain ⟨m0, s0, hb⟩ : ∃ m0 s0, b i0 = LocalizedModule.mk m0 s0 := by
    induction b i0 using LocalizedModule.induction_on with
    | h m s => exact ⟨m, s, rfl⟩
  refine ⟨m0, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hspan (LocalizedModule.mk f 1)
  obtain ⟨a, t, rfl⟩ : ∃ a t, c = Localization.mk a t := by
    induction c using Localization.induction_on with
    | H x => exact ⟨x.1, x.2, rfl⟩
  rw [hb, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq] at hc
  obtain ⟨u, hu⟩ := hc
  refine ⟨(u : R) * ((t : R) * (s0 : R)), ?_, (u : R) * a, ?_⟩
  · exact (P.primeCompl.mul_mem u.2 (P.primeCompl.mul_mem t.2 s0.2))
  · simpa [Submonoid.smul_def, smul_smul, mul_assoc] using hu


lemma comp_top_ne {q : A3} (hq : q ≠ 0) : homogeneousComponent q.totalDegree q ≠ 0 := by
  have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup q.support hne (fun s => s.sum fun _ e => e)
  intro h0
  have := congrArg (coeff d) h0
  rw [coeff_homogeneousComponent, coeff_zero] at this
  have hdeg : d.degree = q.totalDegree := by
    rw [totalDegree, hdeq, Finsupp.degree, Finsupp.sum]
    rfl
  rw [if_pos hdeg] at this
  exact (MvPolynomial.mem_support_iff.mp hd) this

lemma fr_le {V : Type} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ A3) [Module.Finite ℂ S]
    (L : V →ₗ[ℂ] A3) (hinj : Function.Injective L) (hS : ∀ v, L v ∈ S) :
    Module.finrank ℂ V ≤ Module.finrank ℂ S := by
  apply LinearMap.finrank_le_finrank_of_injective (f := L.codRestrict S hS)
  intro a b h
  exact hinj (congrArg Subtype.val h)

instance G3_fin (n : ℕ) : Module.Finite ℂ ↥(G3 n) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 3) (R := ℂ) n)

lemma key_bound (F : GradedTorsionFreeModule (A := A3) G3) (g : F.carrier →ₗ[A3] A3)
    (hg : ∀ n (f : F.carrier), f ∈ F.piece n → g f ∈ G3 n)
    (p : A3) (hp0 : p ≠ 0) (hpdeg : 1 ≤ p.totalDegree)
    (hdvd : ∀ f, p ∣ g f) (ginj : Function.Injective g) (n : ℕ) :
    Module.finrank ℂ (F.piece n) ≤ Module.finrank ℂ (G3 (n - 1)) := by
  have := F.scalarTower
  let gC : F.carrier →ₗ[ℂ] A3 := g.restrictScalars ℂ
  let mp : A3 →ₗ[ℂ] A3 := LinearMap.mulLeft ℂ p
  have mpinj : Function.Injective mp := mul_right_injective₀ hp0
  let e := LinearEquiv.ofInjective mp mpinj
  let φ : F.piece n →ₗ[ℂ] LinearMap.range mp :=
    (gC ∘ₗ (F.piece n).subtype).codRestrict (LinearMap.range mp) (fun f => by
      obtain ⟨q, hq⟩ := hdvd (f : F.carrier)
      exact ⟨q, hq.symm⟩)
  set a := p.totalDegree with ha
  let T : F.piece n →ₗ[ℂ] A3 := (LinearMap.mulLeft ℂ ((X 0 : A3) ^ (a - 1))) ∘ₗ
    (homogeneousComponent (n - a)) ∘ₗ e.symm.toLinearMap ∘ₗ φ
  have hq : ∀ f : F.piece n, p * e.symm (φ f) = g f := by
    intro f
    have h1 := congrArg Subtype.val (e.apply_symm_apply (φ f))
    rw [LinearEquiv.ofInjective_apply] at h1
    exact h1
  have hT : ∀ f, T f = (X 0 : A3) ^ (a - 1) * homogeneousComponent (n - a) (e.symm (φ f)) :=
    fun f => rfl
  -- if the quotient is nonzero then a ≤ n and its total degree is n - a
  have hdeg : ∀ f : F.piece n, e.symm (φ f) ≠ 0 →
      a ≤ n ∧ (e.symm (φ f)).totalDegree = n - a := by
    intro f hne
    have hgf : g f ∈ G3 n := hg n f f.2
    have hne2 : g f ≠ 0 := by rw [← hq f]; exact mul_ne_zero hp0 hne
    have t1 := IsHomogeneous.totalDegree hgf hne2
    rw [← hq f, totalDegree_mul_of_isDomain hp0 hne] at t1
    omega
  apply fr_le (G3 (n - 1)) T
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    rw [hT] at hf
    have hc : homogeneousComponent (n - a) (e.symm (φ f)) = 0 := by
      rcases mul_eq_zero.mp hf with h | h
      · exact absurd h (pow_ne_zero _ (X_ne_zero 0))
      · exact h
    have hq0 : e.symm (φ f) = 0 := by
      by_contra hne
      obtain ⟨_, h2⟩ := hdeg f hne
      rw [← h2] at hc
      exact comp_top_ne hne hc
    have hg0 : g f = 0 := by rw [← hq f, hq0, mul_zero]
    have : (f : F.carrier) = 0 := ginj (by rw [hg0, map_zero])
    exact Subtype.ext this
  · intro f
    rw [hT]
    by_cases hne : e.symm (φ f) = 0
    · rw [hne, map_zero, mul_zero]; exact Submodule.zero_mem _
    · obtain ⟨h1, _⟩ := hdeg f hne
      have := (isHomogeneous_X_pow (R := ℂ) (0 : Fin 3) (a - 1)).mul
        (homogeneousComponent_mem (n - a) (e.symm (φ f)))
      have hh : a - 1 + (n - a) = n - 1 := by omega
      rw [hh] at this
      exact this

/-- the monomial exponents used in the dimension count -/
noncomputable def ex (m : ℕ) (j : Fin (m + 1)) : Fin 3 →₀ ℕ :=
  Finsupp.single 2 (j.val + 1) + Finsupp.single 0 (m - j.val)

noncomputable def vv (m : ℕ) (j : Fin (m + 1)) : A3 := monomial (ex m j) 1

lemma ex_inj (m : ℕ) : Function.Injective (ex m) := by
  intro j k h
  have := congrArg (fun d => d 2) h
  simp [ex] at this
  exact Fin.ext this

lemma vv_mem_I (m : ℕ) (j : Fin (m + 1)) : vv m j ∈ I3 := by
  have : vv m j = X 2 * monomial (Finsupp.single 2 j.val + Finsupp.single 0 (m - j.val)) 1 := by
    rw [vv, X, monomial_mul, one_mul, ex]
    congr 1
    rw [← add_assoc, ← Finsupp.single_add, add_comm 1]
  rw [this]
  exact Ideal.mul_mem_right _ _ X2_mem

lemma vv_hom (m : ℕ) (j : Fin (m + 1)) : vv m j ∈ G3 (m + 1) := by
  apply isHomogeneous_monomial
  rw [ex, map_add, Finsupp.degree_single, Finsupp.degree_single]
  omega

lemma Q_lower (m : ℕ) :
    Module.finrank ℂ ↥(G3 m) + (m + 1) ≤ Module.finrank ℂ ↥(Q (m + 1)) := by
  let S := Submodule.map sub3 (Q (m + 1))
  let eS := Submodule.equivMapOfInjective sub3 sub3_inj (Q (m + 1))
  have : Module.Finite ℂ S := Module.Finite.equiv eS
  have hS : Module.finrank ℂ S = Module.finrank ℂ ↥(Q (m + 1)) := eS.finrank_eq.symm
  let L : ↥(G3 m) × (Fin (m + 1) → ℂ) →ₗ[ℂ] A3 :=
    (LinearMap.mulLeft ℂ (X 1 : A3)) ∘ₗ (G3 m).subtype ∘ₗ LinearMap.fst ℂ _ _ +
      (∑ j, (LinearMap.proj j : (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ).smulRight (vv m j)) ∘ₗ
        LinearMap.snd ℂ _ _
  have hL : ∀ x, L x = X 1 * (x.1 : A3) + ∑ j, x.2 j • vv m j := by
    intro x
    simp [L]
  have hcoeff : ∀ x k, coeff (ex m k) (L x) = x.2 k := by
    intro x k
    rw [hL, coeff_add, coeff_X_mul', if_neg (by simp [ex]), zero_add, coeff_sum]
    simp only [coeff_smul, vv, coeff_monomial, (ex_inj m).eq_iff]
    simp
  have := fr_le S L ?_ ?_
  · rw [hS, Module.finrank_prod, Module.finrank_fin_fun] at this
    exact this
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨q, c⟩ h
    have hc : c = 0 := by
      funext k
      have := hcoeff (q, c) k
      rw [h, coeff_zero] at this
      exact this.symm
    subst hc
    rw [hL] at h
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    have : (q : A3) = 0 := (mul_eq_zero.mp h).resolve_left (X_ne_zero 1)
    rw [Prod.mk_eq_zero]
    exact ⟨Subtype.ext this, rfl⟩
  · intro x
    have hI : L x ∈ I3 := by
      rw [hL]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ X1_mem) (Ideal.sum_mem _ fun j _ => ?_)
      exact Submodule.smul_of_tower_mem _ _ (vv_mem_I m j)
    have hG : L x ∈ G3 (m + 1) := by
      rw [hL]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (vv_hom m j))
      have := (isHomogeneous_X ℂ (1 : Fin 3)).mul x.1.2
      generalize (x.1 : A3) = q at this ⊢
      rw [add_comm] at this
      exact this
    exact ⟨⟨L x, hI⟩, hG, rfl⟩

noncomputable def ev0 : A3 →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 3 => if i = 0 then Polynomial.X else 0)

noncomputable def P0 : Ideal A3 := RingHom.ker ev0

instance P0_prime : P0.IsPrime := RingHom.ker_isPrime ev0

lemma I3_le_P0 : I3 ≤ P0 := by
  rw [Ideal.span_le]
  rintro x (rfl | rfl) <;> simp [P0, ev0, RingHom.mem_ker]

lemma X0_notin : (X 0 : A3) ∉ P0 := by
  simp [P0, ev0, RingHom.mem_ker, Polynomial.X_ne_zero]

lemma C_in_P0 (c : ℂ) (h : (C c : A3) ∈ P0) : c = 0 := by
  simpa [P0, ev0, RingHom.mem_ker] using h

lemma not_irr_le : ¬ (HomogeneousIdeal.irrelevant G3).toIdeal ≤ P0 := by
  intro h
  apply X0_notin
  apply h
  apply (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr
  rw [GradedRing.proj_apply]
  have := MvPolynomial.decomposition.decompose'_apply (σ := Fin 3) (R := ℂ) (X 0) 0
  erw [this]
  rw [homogeneousComponent_zero, coeff_zero_X, C_0]

lemma rhs_core (F : GradedTorsionFreeModule (A := A3) G3) (m0 : F.carrier)
    (hloc : ∀ f : F.carrier, ∃ s : A3, s ∉ P0 ∧ ∃ a : A3, s • f = a • m0)
    (g : F.carrier →ₗ[A3] A3)
    (hg : ∀ n (f : F.carrier), f ∈ F.piece n → g f ∈ G3 n)
    (hm0 : g m0 ≠ 0) (hm0P : g m0 ∈ P0) (n : ℕ) :
    Module.finrank ℂ (F.piece n) ≤ Module.finrank ℂ (G3 (n - 1)) := by
  have := F.torsionFree
  obtain ⟨p, hpf, hpP⟩ : ∃ p ∈ UniqueFactorizationMonoid.factors (g m0), p ∈ P0 := by
    apply (P0_prime.multiset_prod_mem_iff_exists_mem _).mp
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hm0
    have : (UniqueFactorizationMonoid.factors (g m0)).prod = g m0 * ↑u⁻¹ :=
      (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [this]
    exact P0.mul_mem_right _ hm0P
  have hpr : Prime p := UniqueFactorizationMonoid.prime_of_factor p hpf
  have hpdvd : p ∣ g m0 := UniqueFactorizationMonoid.dvd_of_mem_factors hpf
  have hsP : ∀ s, s ∉ P0 → s ≠ 0 := fun s hs h => hs (h ▸ P0.zero_mem)
  have hrel : ∀ f : F.carrier, ∃ s : A3, s ∉ P0 ∧ ∃ a : A3, s • f = a • m0 ∧
      s * g f = a * g m0 := by
    intro f
    obtain ⟨s, hs, a, hsa⟩ := hloc f
    refine ⟨s, hs, a, hsa, ?_⟩
    have := congrArg g hsa
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hdvd : ∀ f, p ∣ g f := by
    intro f
    obtain ⟨s, hs, a, _, h1⟩ := hrel f
    have h2 : p ∣ s * g f := h1 ▸ dvd_mul_of_dvd_right hpdvd a
    rcases hpr.dvd_or_dvd h2 with h | h
    · obtain ⟨k, rfl⟩ := h
      exact absurd (P0.mul_mem_right k hpP) hs
    · exact h
  have ginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    obtain ⟨s, hs, a, hsa, h1⟩ := hrel f
    rw [hf, mul_zero] at h1
    have ha : a = 0 := (mul_eq_zero.mp h1.symm).resolve_right hm0
    rw [ha, zero_smul] at hsa
    exact (IsRegular.of_ne_zero (hsP s hs)).smul_eq_zero_iff_right.mp hsa
  have hpdeg : 1 ≤ p.totalDegree := by
    by_contra h0
    have h00 : p.totalDegree = 0 := by omega
    have hc := totalDegree_eq_zero_iff_eq_C.mp h00
    rw [hc] at hpP
    have hc0 := C_in_P0 _ hpP
    apply hpr.ne_zero
    rw [hc, hc0, C_0]
  exact key_bound F g hg p hpr.ne_zero hpdeg hdvd ginj n

lemma rhs : ∀ F : GradedTorsionFreeModule (A := A3) G3,
    IsLowerRankSubsheaf F E0 → IsVectorBundle F → slopeLess F E0 := by
  intro F hsub hvb
  obtain ⟨hr0, hr2, i, hinj, hgr⟩ := hsub
  rw [rank_E0] at hr2
  have hr : Module.finrank A3 F.carrier = 1 := by unfold genericRank at hr0 hr2; omega
  have := F.finite
  have := F.torsionFree
  have hfree := hvb ⟨P0, P0_prime⟩ not_irr_le
  obtain ⟨m0, hloc⟩ := local_gen hr P0 hfree
  have hm0 : m0 ≠ 0 := by
    rintro rfl
    have hall : ∀ f : F.carrier, f = 0 := by
      intro f
      obtain ⟨s, hs, a, hsa⟩ := hloc f
      rw [smul_zero] at hsa
      have hs0 : s ≠ 0 := fun h => hs (h ▸ P0.zero_mem)
      exact (IsRegular.of_ne_zero hs0).smul_eq_zero_iff_right.mp hsa
    have : Subsingleton F.carrier := ⟨fun f1 f2 => by rw [hall f1, hall f2]⟩
    have := Module.finrank_zero_of_subsingleton (R := A3) (M := F.carrier)
    omega
  have him0 : i m0 ≠ 0 := fun h => hm0 (hinj (by rw [h, map_zero]))
  have hbound : ∀ n, Module.finrank ℂ (F.piece n) ≤ Module.finrank ℂ (G3 (n - 1)) := by
    by_cases h1 : ((i m0).1 : A3) ≠ 0
    · refine rhs_core F m0 hloc (I3.subtype ∘ₗ LinearMap.fst A3 _ _ ∘ₗ i) ?_ h1
        (I3_le_P0 (i m0).1.2)
      intro n f hf
      exact (Submodule.mem_prod.mp (hgr n f hf)).1
    · push Not at h1
      have h2 : ((i m0).2 : A3) ≠ 0 := by
        intro h2
        apply him0
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      refine rhs_core F m0 hloc (I3.subtype ∘ₗ LinearMap.snd A3 _ _ ∘ₗ i) ?_ h2
        (I3_le_P0 (i m0).2.2)
      intro n f hf
      exact (Submodule.mem_prod.mp (hgr n f hf)).2
  refine ⟨1, one_pos, 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Module.finrank ℂ (F.piece (m + 1)) ≤ Module.finrank ℂ (G3 m) := hbound (m + 1)
  have h2 := Q_lower m
  rw [dimE]
  unfold normalizedHilbertFunction
  rw [show genericRank F = 1 from hr]
  have h3 : Module.finrank ℂ (F.piece (m + 1)) + (m + 1) ≤ Module.finrank ℂ (Q (m + 1)) := by
    omega
  have h4 : ((Module.finrank ℂ (F.piece (m + 1)) : ℕ) : ℚ) + ((m : ℚ) + 1) ≤
      ((Module.finrank ℂ (Q (m + 1)) : ℕ) : ℚ) := by exact_mod_cast h3
  push_cast
  rw [div_one]
  linarith

end X192W8

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303680.main) := by
  intro h
  have := h (A := X192W8.A3) X192W8.G3 X192W8.polarized X192W8.E0
    (by rw [X192W8.rank_E0]; norm_num)
  exact X192W8.not_stable (this.mpr X192W8.rhs)
