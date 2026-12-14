import OMAStatements.S_mo_312186

/-!
# Counterexample to MO 312186: Finite-height prime finite generation does not imply coherence

We take `S = MvPolynomial ℕ ℂ`, `m0 = RingHom.ker (MvPolynomial.constantCoeff : S →+* ℂ)`,
`T = Localization.AtPrime m0`, and the subring `R ⊂ T` of elements whose constant term
(residue class in `T / m_T ≃ ℂ`) lies in `ℝ ⊂ ℂ`.

Then `R` is a non-Noetherian local domain with maximal ideal `m_R = m_T ∩ R = m_T`.
- For `I = (X 0)` and `J = (i * X 0)`, we have `I ∩ J = X 0 * m_R`, which is not finitely
  generated because `m_R` is not finitely generated.
- For any finitely generated proper ideal `I ⊂ m_R`, the numerators of a finite generating set
  involve only variables `< N` for some `N`, so `I ≤ Q_N` where `Q_N` is the contraction of
  `(X 0, ..., X (N-1)) T`. Since `S` over `ℂ[X_N, X_{N+1}, ...]` has `Q_N ∩ ℂ[X_N, ...] = ⊥`,
  chains of primes below `Q_N` transfer to `MvPolynomial (Fin N) (Frac(ℂ[X_N, ...]))`, which has
  finite Krull dimension, giving `I.height ≤ Q_N.height < ⊤`.
- For any prime `P` of `R` with `P.height < ⊤`, the infinite chain `Q_0 < Q_1 < ... < m_R` shows
  `P < m_R`. Choosing `s ∈ m_R \ P`, localizing at `s` satisfies `R_s = T_s` and yields a prime
  `P'' ⊂ S` of finite height. The primes `Q''_n = map ι_n (comap ι_n P'')` form an ascending
  chain below `P''`, hence stabilize at some `N`; by Hilbert's basis theorem on `Fin N`, `P''`
  and `P̃` are finitely generated over `S` and `T`. Finally, since `T = R + i * R`, any finite
  generating set `{g_j}` of `P̃ ≤ m_T` yields the finite `R`-generating set `{g_j, i * g_j}` of `P`.
-/

namespace OMA.P_mo_312186

open MvPolynomial

abbrev S : Type := MvPolynomial ℕ ℂ

noncomputable def ev0 : S →+* ℂ := MvPolynomial.constantCoeff

noncomputable def m0 : Ideal S := RingHom.ker ev0

instance m0_isPrime : m0.IsPrime := RingHom.ker_isPrime ev0

lemma mem_m0_iff {f : S} : f ∈ m0 ↔ ev0 f = 0 := Iff.rfl

abbrev T : Type := Localization.AtPrime m0

noncomputable instance : IsDomain T :=
  IsLocalization.isDomain_of_local_atPrime m0_isPrime

lemma ev0_isUnit_of_mem_primeCompl (y : m0.primeCompl) : IsUnit (ev0 (y : S)) := by
  have hy : (y : S) ∉ m0 := y.2
  rw [mem_m0_iff] at hy
  exact IsUnit.mk0 _ hy

noncomputable def evT : T →+* ℂ :=
  IsLocalization.lift ev0_isUnit_of_mem_primeCompl

@[simp]
lemma evT_algebraMap (f : S) : evT (algebraMap S T f) = ev0 f :=
  IsLocalization.lift_eq ev0_isUnit_of_mem_primeCompl f

lemma isUnit_T_iff {x : T} : IsUnit x ↔ evT x ≠ 0 := by
  constructor
  · intro hx h0
    have hunit := hx.map evT
    rw [h0] at hunit
    exact not_isUnit_zero hunit
  · intro hne
    obtain ⟨⟨f, d⟩, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl x
    have hspec : algebraMap S T (d : S) * IsLocalization.mk' T f d = algebraMap S T f :=
      IsLocalization.mk'_spec' T f d
    have hev := congrArg evT hspec
    simp only [map_mul, evT_algebraMap] at hev
    have hf0 : ev0 f ≠ 0 := by
      intro hf
      rw [hf] at hev
      rcases mul_eq_zero.mp hev with hd | hx
      · exact (ev0_isUnit_of_mem_primeCompl d).ne_zero hd
      · exact hne hx
    have hf_mem : f ∈ m0.primeCompl := hf0
    have hf_unit : IsUnit (algebraMap S T f) := IsLocalization.map_units T ⟨f, hf_mem⟩
    rw [← hspec] at hf_unit
    exact isUnit_of_mul_isUnit_right hf_unit

lemma mem_maximalIdeal_T_iff {x : T} : x ∈ IsLocalRing.maximalIdeal T ↔ evT x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_T_iff, not_not]

noncomputable def Rsub : Subring T :=
  Complex.ofRealHom.range.comap evT

abbrev R : Type := ↥Rsub

lemma mem_Rsub_iff {y : T} : y ∈ Rsub ↔ evT y ∈ Complex.ofRealHom.range := Iff.rfl

lemma mem_Rsub_of_evT_eq_zero {y : T} (hy : evT y = 0) : y ∈ Rsub := by
  rw [mem_Rsub_iff, hy]
  exact ⟨0, map_zero Complex.ofRealHom⟩

noncomputable def cT : ℂ →+* T := (algebraMap S T).comp MvPolynomial.C

@[simp]
lemma evT_cT (z : ℂ) : evT (cT z) = z := by
  simp [cT, ev0]

noncomputable def iT : T := cT Complex.I

@[simp]
lemma evT_iT : evT iT = Complex.I := by
  simp [iT]

lemma cT_real_mem_Rsub (a : ℝ) : cT (a : ℂ) ∈ Rsub := by
  rw [mem_Rsub_iff, evT_cT]
  exact ⟨a, rfl⟩

lemma exists_decomp_T (y : T) : ∃ r₁ r₂ : R, y = (r₁ : T) + iT * (r₂ : T) := by
  let z := evT y
  let m : T := y - cT z
  have hm_ev : evT m = 0 := by simp [m, z]
  have hm_mem : m ∈ Rsub := mem_Rsub_of_evT_eq_zero hm_ev
  have hr1_mem : cT (z.re : ℂ) + m ∈ Rsub := Rsub.add_mem (cT_real_mem_Rsub z.re) hm_mem
  have hr2_mem : cT (z.im : ℂ) ∈ Rsub := cT_real_mem_Rsub z.im
  refine ⟨⟨cT (z.re : ℂ) + m, hr1_mem⟩, ⟨cT (z.im : ℂ), hr2_mem⟩, ?_⟩
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    have := Complex.re_add_im z
    rwa [mul_comm] at this
  have hc : cT (z.re : ℂ) + iT * cT (z.im : ℂ) = cT z := by
    rw [iT, ← map_mul, ← map_add, hz]
  calc
    y = cT z + m := by simp [m]
    _ = (cT (z.re : ℂ) + iT * cT (z.im : ℂ)) + m := by rw [hc]
    _ = (cT (z.re : ℂ) + m) + iT * cT (z.im : ℂ) := by ring

lemma isUnit_R_iff {r : R} : IsUnit r ↔ evT (r : T) ≠ 0 := by
  constructor
  · intro hr h0
    have hunit : IsUnit (evT (r : T)) := (hr.map Rsub.subtype).map evT
    rw [h0] at hunit
    exact not_isUnit_zero hunit
  · intro hne
    have hT : IsUnit (r : T) := isUnit_T_iff.mpr hne
    obtain ⟨u, hu⟩ := hT
    obtain ⟨a, ha⟩ := (mem_Rsub_iff.mp r.2)
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ha
      exact hne ha.symm
    have hinv_ev : evT (↑u⁻¹ : T) = Complex.ofRealHom a⁻¹ := by
      have hmul : evT (u : T) * evT (↑u⁻¹ : T) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hu, ← ha] at hmul
      change (Complex.ofRealHom a) * evT (↑u⁻¹ : T) = 1 at hmul
      calc
        evT (↑u⁻¹ : T) = (Complex.ofRealHom a)⁻¹ := eq_inv_of_mul_eq_one_right hmul
        _ = Complex.ofRealHom a⁻¹ := by simp
    have hinv_mem : (↑u⁻¹ : T) ∈ Rsub := by
      rw [mem_Rsub_iff, hinv_ev]
      exact ⟨a⁻¹, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨(↑u⁻¹ : T), hinv_mem⟩, ?_⟩
    ext
    simp [hu]

noncomputable instance instIsLocalRingR : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases h : evT (a : T) = 0
    · right
      rw [isUnit_R_iff]
      simp [h]
    · left
      exact isUnit_R_iff.mpr h

lemma mem_maximalIdeal_R_iff {r : R} : r ∈ IsLocalRing.maximalIdeal R ↔ evT (r : T) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_R_iff, not_not]

lemma mem_maximalIdeal_R_iff_T {r : R} :
    r ∈ IsLocalRing.maximalIdeal R ↔ (r : T) ∈ IsLocalRing.maximalIdeal T := by
  rw [mem_maximalIdeal_R_iff, mem_maximalIdeal_T_iff]

lemma algebraMap_X_mem_Rsub (n : ℕ) : algebraMap S T (MvPolynomial.X n) ∈ Rsub := by
  apply mem_Rsub_of_evT_eq_zero
  simp [ev0]

noncomputable def xR (n : ℕ) : R := ⟨algebraMap S T (MvPolynomial.X n), algebraMap_X_mem_Rsub n⟩

lemma xR_mem_maximalIdeal (n : ℕ) : xR n ∈ IsLocalRing.maximalIdeal R := by
  rw [mem_maximalIdeal_R_iff]
  simp [xR, ev0]

noncomputable def evalY (N : ℕ) : S →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = N then Polynomial.X else 0)

lemma eval_zero_evalY (N : ℕ) (f : S) : Polynomial.eval 0 (evalY N f) = ev0 f := by
  have hcomp : (Polynomial.evalRingHom 0).comp (evalY N) = ev0 := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [evalY, ev0]
    · intro i
      by_cases hi : i = N <;> simp [evalY, ev0, hi]
  exact congrArg (fun φ : S →+* ℂ => φ f) hcomp

lemma evalY_ne_zero_of_not_mem_m0 (N : ℕ) {g : S} (hg : g ∉ m0) : evalY N g ≠ 0 := by
  intro h0
  rw [mem_m0_iff] at hg
  apply hg
  rw [← eval_zero_evalY N g, h0, Polynomial.eval_zero]

lemma evalY_eq_zero_of_vars_lt (N : ℕ) {g : S} (hg0 : g ∈ m0)
    (hgvars : ∀ i ∈ g.vars, i < N) : evalY N g = 0 := by
  rw [← MvPolynomial.support_sum_monomial_coeff g, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    have hcoeff : g.coeff 0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [mem_m0_iff, ev0, MvPolynomial.constantCoeff_eq] at hg0
    exact hcoeff hg0
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
  have hiv : i ∈ g.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
  have hi_lt : i < N := hgvars i hiv
  have hi_ne : i ≠ N := hi_lt.ne
  rw [evalY, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod,
    Finset.prod_eq_zero hi]
  · simp
  · simp [hi_ne, Finsupp.mem_support_iff.mp hi]

lemma xR_ne_zero (N : ℕ) : xR N ≠ 0 := by
  intro h0
  have hT : algebraMap S T (MvPolynomial.X N) = 0 := congrArg Subtype.val h0
  have heq : algebraMap S T (MvPolynomial.X N) = algebraMap S T 0 := by rw [hT, map_zero]
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m0.primeCompl T).mp heq
  simp only [mul_zero] at hu
  have hY := congrArg (evalY N) hu
  simp only [map_mul, evalY, MvPolynomial.eval₂Hom_X', ↓reduceIte, map_zero] at hY
  have hu0 : evalY N (u : S) ≠ 0 := evalY_ne_zero_of_not_mem_m0 N u.2
  have hX0 : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  exact mul_ne_zero hu0 hX0 hY

lemma maximalIdeal_R_not_FG : ¬ (IsLocalRing.maximalIdeal R).FG := by
  classical
  intro hfg
  obtain ⟨s, hs⟩ := hfg
  have hrep : ∀ r : s, ∃ p : S × m0.primeCompl,
      IsLocalization.mk' T p.1 p.2 = (r.1 : T) := fun r =>
    IsLocalization.mk'_surjective m0.primeCompl (r.1 : T)
  choose p hfd using hrep
  let f : s → S := fun r => (p r).1
  let d : s → m0.primeCompl := fun r => (p r).2
  let N : ℕ := (Finset.univ.sup fun r : s => (f r).vars.sup id) + 1
  have hxN : xR N ∈ Ideal.span (s : Set R) := by
    rw [hs]
    exact xR_mem_maximalIdeal N
  change xR N ∈ Submodule.span R (s : Set R) at hxN
  rw [Submodule.mem_span_finset] at hxN
  obtain ⟨c, _, hc⟩ := hxN
  have hcrep : ∀ r : s, ∃ q : S × m0.primeCompl,
      IsLocalization.mk' T q.1 q.2 = (c r : T) := fun r =>
    IsLocalization.mk'_surjective m0.primeCompl (c r : T)
  choose q hab using hcrep
  let a : s → S := fun r => (q r).1
  let b : s → m0.primeCompl := fun r => (q r).2
  have hc_T : (xR N : T) = ∑ r : s, (c r.1 : T) * (r.1 : T) := by
    have := congrArg Rsub.subtype hc
    have hc1 : (xR N : T) = ∑ r ∈ s, (c r : T) * (r : T) := by
      simpa [smul_eq_mul] using this.symm
    rw [hc1, ← Finset.sum_coe_sort s (fun r => (c r : T) * (r : T))]
  let M : m0.primeCompl := ∏ r : s, (b r * d r)
  have hM_mul : ∀ r : s, algebraMap S T (M : S) * ((c r.1 : T) * (r.1 : T)) =
      algebraMap S T ((∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S))) * (a r * f r)) := by
    intro r
    have hM_coe : (M : S) = ∏ r' : s, ((b r' : S) * (d r' : S)) := by
      simp [M]
    have hM_eq : (M : S) = (b r : S) * (d r : S) * ∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S)) := by
      rw [hM_coe, ← Finset.mul_prod_erase Finset.univ (fun r' : s => (b r' : S) * (d r' : S)) (Finset.mem_univ r)]
    have hb_spec : algebraMap S T (b r : S) * (c r.1 : T) = algebraMap S T (a r) := by
      rw [← hab r]
      exact IsLocalization.mk'_spec' T (a r) (b r)
    have hd_spec : algebraMap S T (d r : S) * (r.1 : T) = algebraMap S T (f r) := by
      rw [← hfd r]
      exact IsLocalization.mk'_spec' T (f r) (d r)
    rw [hM_eq, map_mul, map_mul]
    calc
      (algebraMap S T (b r : S) * algebraMap S T (d r : S) *
          algebraMap S T (∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S)))) *
          ((c r.1 : T) * (r.1 : T))
          = algebraMap S T (∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S))) *
              ((algebraMap S T (b r : S) * (c r.1 : T)) * (algebraMap S T (d r : S) * (r.1 : T))) := by ring
      _ = algebraMap S T (∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S))) *
              (algebraMap S T (a r) * algebraMap S T (f r)) := by rw [hb_spec, hd_spec]
      _ = algebraMap S T ((∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S))) * (a r * f r)) := by
              rw [← map_mul, ← map_mul]
  have heq_T : algebraMap S T ((M : S) * MvPolynomial.X N) =
      algebraMap S T (∑ r : s, (∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S))) * (a r * f r)) := by
    rw [map_sum]
    calc
      algebraMap S T ((M : S) * MvPolynomial.X N)
          = algebraMap S T (M : S) * (xR N : T) := by simp [xR, map_mul]
      _ = algebraMap S T (M : S) * ∑ r : s, (c r.1 : T) * (r.1 : T) := by rw [hc_T]
      _ = ∑ r : s, algebraMap S T (M : S) * ((c r.1 : T) * (r.1 : T)) := Finset.mul_sum _ _ _
      _ = ∑ r : s, algebraMap S T ((∏ r' ∈ Finset.univ.erase r, (b r' : S) * (d r' : S)) * (a r * f r)) :=
          Finset.sum_congr rfl fun r _ => hM_mul r
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m0.primeCompl T).mp heq_T
  have hY := congrArg (evalY N) hu
  have hfr_m0 : ∀ r : s, f r ∈ m0 := by
    intro r
    rw [mem_m0_iff]
    have hr_mem : r.1 ∈ IsLocalRing.maximalIdeal R := by
      rw [← hs]
      exact Ideal.subset_span r.2
    have hr_ev : evT (r.1 : T) = 0 := mem_maximalIdeal_R_iff.mp hr_mem
    have hspec : algebraMap S T (d r : S) * (r.1 : T) = algebraMap S T (f r) := by
      rw [← hfd r]
      exact IsLocalization.mk'_spec' T (f r) (d r)
    have := congrArg evT hspec
    simp only [map_mul, evT_algebraMap, hr_ev, mul_zero] at this
    exact this.symm
  have hfr_vars : ∀ r : s, ∀ i ∈ (f r).vars, i < N := by
    intro r i hi
    have hle1 : i ≤ (f r).vars.sup id := Finset.le_sup (f := id) hi
    have hle2 : (f r).vars.sup id ≤ Finset.univ.sup fun r' : s => (f r').vars.sup id :=
      Finset.le_sup (f := fun r' : s => (f r').vars.sup id) (Finset.mem_univ r)
    exact Nat.lt_succ_of_le (hle1.trans hle2)
  have hRHS_zero : evalY N (∑ r : s, (∏ r' ∈ Finset.univ.erase r, ((b r' : S) * (d r' : S))) * (a r * f r)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [map_mul, evalY_eq_zero_of_vars_lt N (hfr_m0 r) (hfr_vars r), mul_zero]
  rw [map_mul, map_mul, map_mul, hRHS_zero, mul_zero] at hY
  have hu0 : evalY N (u : S) ≠ 0 := evalY_ne_zero_of_not_mem_m0 N u.2
  have hM0 : evalY N (M : S) ≠ 0 := evalY_ne_zero_of_not_mem_m0 N M.2
  have hX0 : evalY N (MvPolynomial.X N) ≠ 0 := by
    simp [evalY, Polynomial.X_ne_zero]
  exact mul_ne_zero hu0 (mul_ne_zero hM0 hX0) hY

lemma not_isNoetherianRing_R : ¬ IsNoetherianRing R := by
  intro hnoeth
  rw [isNoetherianRing_iff_ideal_fg] at hnoeth
  exact maximalIdeal_R_not_FG (hnoeth (IsLocalRing.maximalIdeal R))

lemma non_coherent_R : ∃ I J : Ideal R, I.FG ∧ J.FG ∧ ¬ (I ⊓ J).FG := by
  classical
  let ix0_T : T := iT * (xR 0 : T)
  have hix0_ev : evT ix0_T = 0 := by
    simp [ix0_T, mem_maximalIdeal_R_iff.mp (xR_mem_maximalIdeal 0)]
  let ix0 : R := ⟨ix0_T, mem_Rsub_of_evT_eq_zero hix0_ev⟩
  refine ⟨Ideal.span {xR 0}, Ideal.span {ix0}, ⟨{xR 0}, by simp⟩, ⟨{ix0}, by simp⟩, ?_⟩
  intro hfg
  have hinter : ∀ r : R, r ∈ Ideal.span {xR 0} ⊓ Ideal.span {ix0} ↔
      ∃ m ∈ IsLocalRing.maximalIdeal R, r = xR 0 * m := by
    intro r
    constructor
    · rintro ⟨hrI, hrJ⟩
      change r ∈ Ideal.span {xR 0} at hrI
      change r ∈ Ideal.span {ix0} at hrJ
      rw [Ideal.mem_span_singleton] at hrI hrJ
      obtain ⟨r₁, rfl⟩ := hrI
      obtain ⟨r₂, hr₂⟩ := hrJ
      have hx0_ne : (xR 0 : T) ≠ 0 := fun h => xR_ne_zero 0 (Subtype.ext h)
      have heq_T : (xR 0 : T) * (r₁ : T) = (xR 0 : T) * (iT * (r₂ : T)) := by
        have := congrArg Rsub.subtype hr₂
        change (xR 0 : T) * (r₁ : T) = (iT * (xR 0 : T)) * (r₂ : T) at this
        simpa [mul_assoc, mul_left_comm] using this
      have hr1_eq : (r₁ : T) = iT * (r₂ : T) := mul_left_cancel₀ hx0_ne heq_T
      have hev := congrArg evT hr1_eq
      rw [map_mul, evT_iT] at hev
      obtain ⟨a₁, ha₁⟩ := mem_Rsub_iff.mp r₁.2
      obtain ⟨a₂, ha₂⟩ := mem_Rsub_iff.mp r₂.2
      have ha_eq : (a₁ : ℂ) = Complex.I * (a₂ : ℂ) := by
        rw [← ha₁, ← ha₂] at hev
        exact hev
      have ha2_zero : a₂ = 0 := by
        have him := congrArg Complex.im ha_eq
        simpa using him.symm
      have hr1_zero : evT (r₁ : T) = 0 := by
        rw [hev, ← ha₂, ha2_zero, map_zero, mul_zero]
      exact ⟨r₁, mem_maximalIdeal_R_iff.mpr hr1_zero, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨Ideal.mem_span_singleton.mpr ⟨m, rfl⟩, Ideal.mem_span_singleton.mpr ?_⟩
      have hc_ev : evT ((-iT) * (m : T)) = 0 := by
        simp [mem_maximalIdeal_R_iff.mp hm]
      refine ⟨⟨(-iT) * (m : T), mem_Rsub_of_evT_eq_zero hc_ev⟩, ?_⟩
      ext
      have hi2 : iT * iT = -1 := by
        rw [iT, ← map_mul, Complex.I_mul_I, map_neg, map_one]
      calc
        (xR 0 : T) * (m : T) = -(iT * iT) * ((xR 0 : T) * (m : T)) := by rw [hi2]; ring
        _ = (iT * (xR 0 : T)) * ((-iT) * (m : T)) := by ring
  obtain ⟨s, hs⟩ := hfg
  have hs_mem : ∀ g : s, ∃ m ∈ IsLocalRing.maximalIdeal R, (g : R) = xR 0 * m := fun g => by
    have hg : (g : R) ∈ Ideal.span {xR 0} ⊓ Ideal.span {ix0} := by
      rw [← hs]
      exact Ideal.subset_span g.2
    exact (hinter (g : R)).mp hg
  choose mg hmg_mem hmg_eq using hs_mem
  apply maximalIdeal_R_not_FG
  refine ⟨Finset.univ.image mg, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
    exact hmg_mem g
  · intro m hm
    have hxm : xR 0 * m ∈ Ideal.span (s : Set R) := by
      rw [hs]
      exact (hinter (xR 0 * m)).mpr ⟨m, hm, rfl⟩
    change xR 0 * m ∈ Submodule.span R (s : Set R) at hxm
    rw [Submodule.mem_span_finset] at hxm
    obtain ⟨c, _, hc⟩ := hxm
    have hc' : xR 0 * m = xR 0 * ∑ g : s, c g.1 * mg g := by
      have hc1 : xR 0 * m = ∑ g : s, c g.1 * (g : R) := by
        rw [← hc, ← Finset.sum_coe_sort s (fun g => c g • g)]
        simp [smul_eq_mul]
      rw [hc1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hmg_eq g]
      ring
    have hm_eq : m = ∑ g : s, c g.1 * mg g := mul_left_cancel₀ (xR_ne_zero 0) hc'
    rw [hm_eq]
    refine Ideal.sum_mem _ fun g _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem mg (Finset.mem_univ g))

/-! ## Height transfer and Krull dimension bounds -/

lemma height_le_of_strictMono_map {A B : Type*} [CommRing A] [CommRing B]
    (Q_top : Ideal A) (f : Ideal A → Ideal B)
    (hf_prime : ∀ P : Ideal A, P.IsPrime → P ≤ Q_top → (f P).IsPrime)
    (hf_strict : ∀ P₁ P₂ : Ideal A, P₁.IsPrime → P₂.IsPrime → P₂ ≤ Q_top → P₁ < P₂ → f P₁ < f P₂) :
    ∀ (k : ℕ) (P : Ideal A), P.IsPrime → P ≤ Q_top → (f P).height ≤ k → P.height ≤ k := by
  intro k
  induction k with
  | zero =>
    intro P hP hPQ hle
    rw [Ideal.height_le_iff]
    intro q hq hqP
    have hqQ : q ≤ Q_top := hqP.le.trans hPQ
    have hfp := hf_prime P hP hPQ
    have hfq := hf_prime q hq hqQ
    have hlt := (Ideal.height_le_iff.mp hle) (f q) hfq (hf_strict q P hq hP hPQ hqP)
    exact (not_lt_zero hlt).elim
  | succ k ih =>
    intro P hP hPQ hle
    rw [Ideal.height_le_iff]
    intro q hq hqP
    have hqQ : q ≤ Q_top := hqP.le.trans hPQ
    have hfp := hf_prime P hP hPQ
    have hfq := hf_prime q hq hqQ
    have hlt := (Ideal.height_le_iff.mp hle) (f q) hfq (hf_strict q P hq hP hPQ hqP)
    have hle' : (f q).height ≤ k := by
      rw [Nat.cast_add, Nat.cast_one] at hlt
      exact ENat.lt_natCast_add_one_iff.mp hlt
    have hq_le := ih q hq hqQ hle'
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.lt_natCast_add_one_iff.mpr hq_le

lemma exists_nat_ringKrullDim_le_mvPolynomial (F : Type*) [Field F] (N : ℕ) :
    ∃ M : ℕ, ringKrullDim (MvPolynomial (Fin N) F) ≤ ((M : ℕ∞) : WithBot ℕ∞) := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    have heq := ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).toRingEquiv
    rw [heq, ringKrullDim_eq_zero_of_isField (Field.toIsField F)]
    simp
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨2 * M + 1, ?_⟩
    have heq := ringKrullDim_eq_of_ringEquiv (MvPolynomial.finSuccEquiv F n).toRingEquiv
    rw [heq]
    calc
      ringKrullDim (Polynomial (MvPolynomial (Fin n) F))
          ≤ 2 * ringKrullDim (MvPolynomial (Fin n) F) + 1 := Polynomial.ringKrullDim_le
      _ ≤ 2 * ((M : ℕ∞) : WithBot ℕ∞) + 1 := by
          gcongr
      _ = (((2 * M + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
          norm_cast

/-! ## Ideals Q'_N in S and Q_N in R -/

noncomputable def dropLT (N : ℕ) : S →+* S :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i < N then 0 else MvPolynomial.X i)

noncomputable def Q' (N : ℕ) : Ideal S :=
  Ideal.span (MvPolynomial.X '' {i : ℕ | i < N})

lemma dropLT_mem_eq_zero (N : ℕ) {f : S} (hf : f ∈ Q' N) : dropLT N f = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩
    have hi' : i < N := hi
    simp [dropLT, hi']
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

lemma Q'_eq_ker_dropLT (N : ℕ) : Q' N = RingHom.ker (dropLT N) := by
  classical
  apply le_antisymm
  · intro f hf
    exact dropLT_mem_eq_zero N hf
  · intro f hf
    rw [RingHom.mem_ker] at hf
    let s1 := f.support.filter (fun m => ∃ i ∈ m.support, i < N)
    let s2 := f.support.filter (fun m => ¬ ∃ i ∈ m.support, i < N)
    have hs_disj : Disjoint s1 s2 :=
      Finset.disjoint_left.mpr fun m hm1 hm2 => (Finset.mem_filter.mp hm2).2 (Finset.mem_filter.mp hm1).2
    have hs_union : s1 ∪ s2 = f.support := by
      ext m
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : ∃ i ∈ m.support, i < N
      · exact ⟨fun H => H.elim And.left And.left, fun hm => Or.inl ⟨hm, h⟩⟩
      · exact ⟨fun H => H.elim And.left And.left, fun hm => Or.inr ⟨hm, h⟩⟩
    have hsum1 : ∀ m ∈ s1, MvPolynomial.monomial m (f.coeff m) ∈ Q' N := by
      intro m hm
      obtain ⟨i, hi_supp, hi_lt⟩ := (Finset.mem_filter.mp hm).2
      have hmi : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp))
      let m' : ℕ →₀ ℕ := m - Finsupp.single i 1
      have hm_eq : m = Finsupp.single i 1 + m' := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [m', Nat.add_sub_of_le hmi]
        · simp [m', hj]
      have hmul : MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.X i * MvPolynomial.monomial m' (f.coeff m) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← hm_eq]
      rw [hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi_lt, rfl⟩)
    have hdrop1 : ∀ m ∈ s1, dropLT N (MvPolynomial.monomial m (f.coeff m)) = 0 := fun m hm =>
      dropLT_mem_eq_zero N (hsum1 m hm)
    have hdrop2 : ∀ m ∈ s2, dropLT N (MvPolynomial.monomial m (f.coeff m)) =
        MvPolynomial.monomial m (f.coeff m) := by
      intro m hm
      have hge : ∀ i ∈ m.support, ¬ i < N := by
        have hnot := (Finset.mem_filter.mp hm).2
        push Not at hnot
        exact fun i hi => not_lt.mpr (hnot i hi)
      rw [dropLT, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      have hprod : (m.prod fun i k => (if i < N then (0 : S) else MvPolynomial.X i) ^ k) =
          MvPolynomial.monomial m (1 : ℂ) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [hge i hi]
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
    have hf_eq : f = ∑ m ∈ s1, MvPolynomial.monomial m (f.coeff m) +
        ∑ m ∈ s2, MvPolynomial.monomial m (f.coeff m) := by
      rw [← Finset.sum_union hs_disj, hs_union, MvPolynomial.support_sum_monomial_coeff]
    have hs2_sum : (∑ m ∈ s2, MvPolynomial.monomial m (f.coeff m)) = 0 := by
      have h1 := congrArg (dropLT N) hf_eq
      rw [hf, map_add, map_sum, map_sum,
        Finset.sum_eq_zero (fun m hm => hdrop1 m hm), zero_add,
        Finset.sum_congr rfl (fun m hm => hdrop2 m hm)] at h1
      exact h1.symm
    rw [hf_eq, hs2_sum, add_zero]
    exact Ideal.sum_mem _ hsum1

lemma Q'_isPrime (N : ℕ) : (Q' N).IsPrime := by
  rw [Q'_eq_ker_dropLT]
  exact RingHom.ker_isPrime (dropLT N)

lemma Q'_le_m0 (N : ℕ) : Q' N ≤ m0 := by
  rw [Q', Ideal.span_le]
  rintro _ ⟨i, _, rfl⟩
  simp [mem_m0_iff, ev0]

lemma Q'_mono {n m : ℕ} (h : n ≤ m) : Q' n ≤ Q' m := by
  rw [Q', Q']
  refine Ideal.span_mono ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, lt_of_lt_of_le hi h, rfl⟩

lemma X_not_mem_Q' (N : ℕ) : MvPolynomial.X N ∉ Q' N := by
  rw [Q'_eq_ker_dropLT, RingHom.mem_ker]
  simp [dropLT]

lemma X_mem_Q'_succ (N : ℕ) : MvPolynomial.X N ∈ Q' (N + 1) :=
  Ideal.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩

noncomputable def QT (N : ℕ) : Ideal T :=
  Ideal.map (algebraMap S T) (Q' N)

lemma QT_isPrime (N : ℕ) : (QT N).IsPrime := by
  refine IsLocalization.isPrime_of_isPrime_disjoint m0.primeCompl T (Q' N) (Q'_isPrime N) ?_
  exact Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (Q'_le_m0 N hx2)

lemma comap_QT (N : ℕ) : Ideal.comap (algebraMap S T) (QT N) = Q' N := by
  change Ideal.under S (QT N) = Q' N
  refine IsLocalization.under_map_of_isPrime_disjoint m0.primeCompl T (Q'_isPrime N) ?_
  exact Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (Q'_le_m0 N hx2)

noncomputable def Q (N : ℕ) : Ideal R :=
  Ideal.comap Rsub.subtype (QT N)

lemma Q_isPrime (N : ℕ) : (Q N).IsPrime := by
  have := QT_isPrime N
  exact Ideal.IsPrime.comap Rsub.subtype

lemma Q_mono {n m : ℕ} (h : n ≤ m) : Q n ≤ Q m := by
  intro r hr
  exact Ideal.map_mono (Q'_mono h) hr

lemma Q_lt_succ (N : ℕ) : Q N < Q (N + 1) := by
  refine lt_of_le_of_ne (Q_mono (Nat.le_succ N)) ?_
  intro heq
  have hx1 : xR N ∈ Q (N + 1) := by
    change (xR N : T) ∈ QT (N + 1)
    exact Ideal.mem_map_of_mem _ (X_mem_Q'_succ N)
  rw [← heq] at hx1
  have hx2 : MvPolynomial.X N ∈ Ideal.comap (algebraMap S T) (QT N) := hx1
  rw [comap_QT N] at hx2
  exact X_not_mem_Q' N hx2

lemma Q_lt_maximalIdeal (N : ℕ) : Q N < IsLocalRing.maximalIdeal R := by
  have := Q_isPrime (N + 1)
  have hle : Q (N + 1) ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (Q_isPrime (N + 1)).ne_top
  exact (Q_lt_succ N).trans_le hle

/-! ## Lifting ideals between R and T via a maximal ideal element outside P -/

lemma pow_mul_mem_Rsub {s : R} (hs : s ∈ IsLocalRing.maximalIdeal R)
    (n : ℕ) (hn : 1 ≤ n) (y : T) : (s : T) ^ n * y ∈ Rsub := by
  apply mem_Rsub_of_evT_eq_zero
  have hs0 : evT (s : T) = 0 := mem_maximalIdeal_R_iff.mp hs
  rw [map_mul, map_pow, hs0, zero_pow (Nat.ne_of_gt hn), zero_mul]

noncomputable def liftToT (s : R) (hs : s ∈ IsLocalRing.maximalIdeal R) (P : Ideal R) : Ideal T where
  carrier := { y : T | ∃ n : ℕ, ∃ z : R, (z : T) = (s : T) ^ (n + 1) * y ∧ z ∈ P }
  zero_mem' := ⟨0, 0, by simp, P.zero_mem⟩
  add_mem' := by
    rintro y₁ y₂ ⟨n₁, z₁, hz₁, hp₁⟩ ⟨n₂, z₂, hz₂, hp₂⟩
    refine ⟨n₁ + n₂ + 1, s ^ (n₂ + 1) * z₁ + s ^ (n₁ + 1) * z₂, ?_,
      P.add_mem (P.mul_mem_left _ hp₁) (P.mul_mem_left _ hp₂)⟩
    simp only [Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow]
    rw [hz₁, hz₂]
    ring
  smul_mem' := by
    rintro t y ⟨n, z, hz, hp⟩
    have hst : (s : T) * t ∈ Rsub := by
      simpa [pow_one] using pow_mul_mem_Rsub hs 1 le_rfl t
    refine ⟨n + 1, ⟨(s : T) * t, hst⟩ * z, ?_, P.mul_mem_left _ hp⟩
    change ((s : T) * t) * (z : T) = (s : T) ^ (n + 1 + 1) * (t * y)
    rw [hz]
    ring

lemma liftToT_isPrime {s : R} (hs : s ∈ IsLocalRing.maximalIdeal R)
    {P : Ideal R} (hP : P.IsPrime) (hsP : s ∉ P) : (liftToT s hs P).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : T) ∈ liftToT s hs P := by
      rw [htop]
      exact Submodule.mem_top
    rcases h1 with ⟨n, z, hz, hzP⟩
    have hz_eq : z = s ^ (n + 1) := by
      ext
      simpa using hz
    rw [hz_eq] at hzP
    exact hsP (hP.mem_of_pow_mem (n + 1) hzP)
  · intro y₁ y₂ hy
    rcases hy with ⟨n, z, hz, hzP⟩
    have hy1_mem : (s : T) ^ (n + 1) * y₁ ∈ Rsub :=
      pow_mul_mem_Rsub hs (n + 1) (Nat.succ_pos n) y₁
    have hy2_mem : (s : T) ^ (n + 1) * y₂ ∈ Rsub :=
      pow_mul_mem_Rsub hs (n + 1) (Nat.succ_pos n) y₂
    let z₁ : R := ⟨(s : T) ^ (n + 1) * y₁, hy1_mem⟩
    let z₂ : R := ⟨(s : T) ^ (n + 1) * y₂, hy2_mem⟩
    have hprod : z₁ * z₂ ∈ P := by
      have heq : z₁ * z₂ = s ^ (n + 1) * z := by
        ext
        simp only [z₁, z₂, Subring.coe_mul, SubmonoidClass.coe_pow]
        rw [hz]
        ring
      rw [heq]
      exact P.mul_mem_left _ hzP
    rcases hP.mem_or_mem hprod with h | h
    · left
      exact ⟨n, z₁, rfl, h⟩
    · right
      exact ⟨n, z₂, rfl, h⟩

lemma comap_liftToT {s : R} (hs : s ∈ IsLocalRing.maximalIdeal R)
    {P : Ideal R} (hP : P.IsPrime) (hsP : s ∉ P) :
    Ideal.comap Rsub.subtype (liftToT s hs P) = P := by
  apply le_antisymm
  · intro r hr
    rcases hr with ⟨n, z, hz, hzP⟩
    have hz_eq : z = s ^ (n + 1) * r := by
      ext
      simpa using hz
    rw [hz_eq] at hzP
    rcases hP.mem_or_mem hzP with hpow | hrP
    · exact (hsP (hP.mem_of_pow_mem (n + 1) hpow)).elim
    · exact hrP
  · intro r hr
    exact ⟨0, s * r, by simp, P.mul_mem_left _ hr⟩

lemma liftToT_strictMono {s : R} (hs : s ∈ IsLocalRing.maximalIdeal R)
    {P₁ P₂ : Ideal R} (hP₁ : P₁.IsPrime) (hP₂ : P₂.IsPrime) (hsP₂ : s ∉ P₂)
    (hlt : P₁ < P₂) : liftToT s hs P₁ < liftToT s hs P₂ := by
  have hle : liftToT s hs P₁ ≤ liftToT s hs P₂ := by
    rintro y ⟨n, z, hz, hy⟩
    exact ⟨n, z, hz, hlt.le hy⟩
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1 : s ∉ P₁ := fun h => hsP₂ (hlt.le h)
  have hc := congrArg (Ideal.comap Rsub.subtype) heq
  rw [comap_liftToT hs hP₁ h1, comap_liftToT hs hP₂ hsP₂] at hc
  exact hlt.ne hc

lemma liftToT_le_maximalIdeal {s : R} (hs : s ∈ IsLocalRing.maximalIdeal R)
    {P : Ideal R} (hP : P.IsPrime) (hsP : s ∉ P) :
    liftToT s hs P ≤ IsLocalRing.maximalIdeal T :=
  IsLocalRing.le_maximalIdeal (liftToT_isPrime hs hP hsP).ne_top

/-! ## Splitting S into Fin N and {i | N ≤ i} for (**) -/

abbrev A_rest (N : ℕ) : Type := MvPolynomial {i : ℕ // N ≤ i} ℂ
abbrev B_split (N : ℕ) : Type := MvPolynomial (Fin N) (A_rest N)
abbrev F_rest (N : ℕ) : Type := FractionRing (A_rest N)
abbrev C_split (N : ℕ) : Type := MvPolynomial (Fin N) (F_rest N)

noncomputable def splitTo (N : ℕ) : S →+* B_split N :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => if h : i < N then MvPolynomial.X ⟨i, h⟩ else MvPolynomial.C (MvPolynomial.X ⟨i, Nat.le_of_not_lt h⟩))

noncomputable def splitFrom (N : ℕ) : B_split N →+* S :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X j.1))
    (fun i => MvPolynomial.X i.1)

lemma splitFrom_comp_splitTo (N : ℕ) : (splitFrom N).comp (splitTo N) = RingHom.id S := by
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [RingHom.comp_apply, splitTo, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      splitFrom, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
  · intro i
    rw [RingHom.comp_apply, splitTo, MvPolynomial.eval₂Hom_X']
    by_cases h : i < N
    · rw [dif_pos h, splitFrom, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    · rw [dif_neg h, splitFrom, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply]

lemma splitTo_comp_splitFrom (N : ℕ) : (splitTo N).comp (splitFrom N) = RingHom.id (B_split N) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, splitFrom, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    have hcomp : (splitTo N).comp (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j : {i : ℕ // N ≤ i} => MvPolynomial.X j.1)) = MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro z
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, splitTo, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      · intro j
        have hnot : ¬ j.1 < N := not_lt_of_ge j.2
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', splitTo, MvPolynomial.eval₂Hom_X', dif_neg hnot]
    exact congrArg (fun φ : A_rest N →+* B_split N => φ a) hcomp
  · intro i
    rw [RingHom.comp_apply, splitFrom, MvPolynomial.eval₂Hom_X', splitTo, MvPolynomial.eval₂Hom_X',
      dif_pos i.2, RingHom.id_apply]

noncomputable def splitEquiv (N : ℕ) : S ≃+* B_split N where
  toFun := splitTo N
  invFun := splitFrom N
  left_inv f := congrArg (fun φ : S →+* S => φ f) (splitFrom_comp_splitTo N)
  right_inv g := congrArg (fun φ : B_split N →+* B_split N => φ g) (splitTo_comp_splitFrom N)
  map_mul' := (splitTo N).map_mul
  map_add' := (splitTo N).map_add

lemma map_splitEquiv_Q'_le_ker (N : ℕ) :
    Ideal.map (splitEquiv N).toRingHom (Q' N) ≤ RingHom.ker MvPolynomial.constantCoeff := by
  rw [Q', Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have hi' : i < N := hi
  change MvPolynomial.constantCoeff (splitTo N (MvPolynomial.X i)) = 0
  rw [splitTo, MvPolynomial.eval₂Hom_X', dif_pos hi', MvPolynomial.constantCoeff_X]

lemma exists_clear_denom_mvPoly {A : Type*} [CommRing A] [IsDomain A] (n : ℕ)
    (h : MvPolynomial (Fin n) (FractionRing A)) :
    ∃ d : A, d ≠ 0 ∧ ∃ h' : MvPolynomial (Fin n) A,
      MvPolynomial.map (algebraMap A (FractionRing A)) (MvPolynomial.C d) * h =
        MvPolynomial.map (algebraMap A (FractionRing A)) h' := by
  let φ := MvPolynomial.map (algebraMap A (FractionRing A)) (σ := Fin n)
  induction h using MvPolynomial.induction_on with
  | C α =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) α
    refine ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb, MvPolynomial.C a, ?_⟩
    simp only [MvPolynomial.map_C]
    rw [← MvPolynomial.C_mul, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, p', hp'⟩ := hp
    obtain ⟨d₂, hd₂, q', hq'⟩ := hq
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, MvPolynomial.C d₂ * p' + MvPolynomial.C d₁ * q', ?_⟩
    have hC1 : φ (MvPolynomial.C (d₁ * d₂)) = φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) := by
      simp [φ, map_mul]
    rw [hC1, mul_add]
    have t1 : φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * p = φ (MvPolynomial.C d₂ * p') := by
      calc
        φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * p
            = φ (MvPolynomial.C d₂) * (φ (MvPolynomial.C d₁) * p) := by ring
        _ = φ (MvPolynomial.C d₂) * φ p' := by rw [hp']
        _ = φ (MvPolynomial.C d₂ * p') := by simp [φ]
    have t2 : φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * q = φ (MvPolynomial.C d₁ * q') := by
      calc
        φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * q
            = φ (MvPolynomial.C d₁) * (φ (MvPolynomial.C d₂) * q) := by ring
        _ = φ (MvPolynomial.C d₁) * φ q' := by rw [hq']
        _ = φ (MvPolynomial.C d₁ * q') := by simp [φ]
    rw [t1, t2, map_add]
  | mul_X p i hp =>
    obtain ⟨d, hd, p', hp'⟩ := hp
    refine ⟨d, hd, p' * MvPolynomial.X i, ?_⟩
    calc
      φ (MvPolynomial.C d) * (p * MvPolynomial.X i)
          = (φ (MvPolynomial.C d) * p) * MvPolynomial.X i := by ring
      _ = φ p' * φ (MvPolynomial.X i) := by rw [hp']; simp [φ]
      _ = φ (p' * MvPolynomial.X i) := by simp [φ]

lemma clear_denom_mem_map {A : Type*} [CommRing A] [IsDomain A] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) A))
    {x : MvPolynomial (Fin n) (FractionRing A)}
    (hx : x ∈ Ideal.map (MvPolynomial.map (algebraMap A (FractionRing A))) P) :
    ∃ d : A, d ≠ 0 ∧ ∃ y ∈ P,
      MvPolynomial.map (algebraMap A (FractionRing A)) (MvPolynomial.C d) * x =
        MvPolynomial.map (algebraMap A (FractionRing A)) y := by
  let φ := MvPolynomial.map (algebraMap A (FractionRing A)) (σ := Fin n)
  rw [Ideal.map] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨q, hq, rfl⟩
    exact ⟨1, one_ne_zero, q, hq, by simp⟩
  | zero =>
    exact ⟨1, one_ne_zero, 0, P.zero_mem, by simp⟩
  | add z₁ z₂ _ _ hz₁ hz₂ =>
    obtain ⟨d₁, hd₁, y₁, hy₁, h₁⟩ := hz₁
    obtain ⟨d₂, hd₂, y₂, hy₂, h₂⟩ := hz₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, MvPolynomial.C d₂ * y₁ + MvPolynomial.C d₁ * y₂,
      P.add_mem (P.mul_mem_left _ hy₁) (P.mul_mem_left _ hy₂), ?_⟩
    have hC : φ (MvPolynomial.C (d₁ * d₂)) = φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) := by
      simp [φ]
    rw [hC, mul_add]
    calc
      φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * z₁ +
          φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * z₂
          = φ (MvPolynomial.C d₂) * (φ (MvPolynomial.C d₁) * z₁) +
            φ (MvPolynomial.C d₁) * (φ (MvPolynomial.C d₂) * z₂) := by ring
      _ = φ (MvPolynomial.C d₂) * φ y₁ + φ (MvPolynomial.C d₁) * φ y₂ := by rw [h₁, h₂]
      _ = φ (MvPolynomial.C d₂ * y₁ + MvPolynomial.C d₁ * y₂) := by simp [φ]
  | smul h z _ hz =>
    obtain ⟨d₁, hd₁, y₁, hy₁, h₁⟩ := hz
    obtain ⟨d₂, hd₂, h', hh'⟩ := exists_clear_denom_mvPoly n h
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, h' * y₁, P.mul_mem_left _ hy₁, ?_⟩
    have hC : φ (MvPolynomial.C (d₁ * d₂)) = φ (MvPolynomial.C d₂) * φ (MvPolynomial.C d₁) := by
      simp [φ, mul_comm]
    change φ (MvPolynomial.C (d₁ * d₂)) * (h * z) = φ (h' * y₁)
    calc
      φ (MvPolynomial.C (d₁ * d₂)) * (h * z)
          = (φ (MvPolynomial.C d₂) * h) * (φ (MvPolynomial.C d₁) * z) := by rw [hC]; ring
      _ = φ h' * φ y₁ := by rw [hh', h₁]
      _ = φ (h' * y₁) := by simp [φ]

lemma comap_map_fractionRing {A : Type*} [CommRing A] [IsDomain A] (n : ℕ)
    {P : Ideal (MvPolynomial (Fin n) A)} (hP : P.IsPrime)
    (hPC : Ideal.comap MvPolynomial.C P = ⊥) :
    Ideal.comap (MvPolynomial.map (algebraMap A (FractionRing A)))
      (Ideal.map (MvPolynomial.map (algebraMap A (FractionRing A))) P) = P := by
  let φ := MvPolynomial.map (algebraMap A (FractionRing A)) (σ := Fin n)
  apply le_antisymm
  · intro p hp
    obtain ⟨d, hd, y, hy, heq⟩ := clear_denom_mem_map n P hp
    have heq' : φ (MvPolynomial.C d * p) = φ y := by
      simpa [φ] using heq
    have hinj : Function.Injective φ :=
      MvPolynomial.map_injective _ (IsFractionRing.injective A (FractionRing A))
    have hmul : MvPolynomial.C d * p = y := hinj heq'
    have hmem : MvPolynomial.C d * p ∈ P := hmul ▸ hy
    rcases hP.mem_or_mem hmem with hdP | hpP
    · have hd0 : d ∈ Ideal.comap MvPolynomial.C P := hdP
      rw [hPC, Ideal.mem_bot] at hd0
      exact (hd hd0).elim
    · exact hpP
  · exact Ideal.le_comap_map

lemma isPrime_map_fractionRing {A : Type*} [CommRing A] [IsDomain A] (n : ℕ)
    {P : Ideal (MvPolynomial (Fin n) A)} (hP : P.IsPrime)
    (hPC : Ideal.comap MvPolynomial.C P = ⊥) :
    (Ideal.map (MvPolynomial.map (algebraMap A (FractionRing A))) P).IsPrime := by
  let φ := MvPolynomial.map (algebraMap A (FractionRing A)) (σ := Fin n)
  constructor
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) A) ∈ Ideal.comap φ (Ideal.map φ P) := by
      change φ 1 ∈ Ideal.map φ P
      rw [map_one, htop]
      exact Submodule.mem_top
    rw [comap_map_fractionRing n hP hPC] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  · intro u v huv
    obtain ⟨d₁, hd₁, u', hu'⟩ := exists_clear_denom_mvPoly n u
    obtain ⟨d₂, hd₂, v', hv'⟩ := exists_clear_denom_mvPoly n v
    have huv' : φ (u' * v') ∈ Ideal.map φ P := by
      have heq : φ (u' * v') = φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * (u * v) := by
        calc
          φ (u' * v') = φ u' * φ v' := by simp [φ]
          _ = (φ (MvPolynomial.C d₁) * u) * (φ (MvPolynomial.C d₂) * v) := by rw [hu', hv']
          _ = φ (MvPolynomial.C d₁) * φ (MvPolynomial.C d₂) * (u * v) := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ huv
    have huv_P : u' * v' ∈ Ideal.comap φ (Ideal.map φ P) := huv'
    rw [comap_map_fractionRing n hP hPC] at huv_P
    rcases hP.mem_or_mem huv_P with huP | hvP
    · left
      have hCu : φ (MvPolynomial.C d₁) * u ∈ Ideal.map φ P := by
        rw [hu']
        exact Ideal.mem_map_of_mem _ huP
      have hunit : IsUnit (φ (MvPolynomial.C d₁)) := by
        simp only [φ, MvPolynomial.map_C]
        exact (IsUnit.mk0 (algebraMap A (FractionRing A) d₁)
          ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hd₁)).map _
      exact (Ideal.unit_mul_mem_iff_mem _ hunit).mp hCu
    · right
      have hCv : φ (MvPolynomial.C d₂) * v ∈ Ideal.map φ P := by
        rw [hv']
        exact Ideal.mem_map_of_mem _ hvP
      have hunit : IsUnit (φ (MvPolynomial.C d₂)) := by
        simp only [φ, MvPolynomial.map_C]
        exact (IsUnit.mk0 (algebraMap A (FractionRing A) d₂)
          ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hd₂)).map _
      exact (Ideal.unit_mul_mem_iff_mem _ hunit).mp hCv

lemma Q_height_lt_top (N : ℕ) : (Q N).height < ⊤ := by
  let s := xR N
  have hs : s ∈ IsLocalRing.maximalIdeal R := xR_mem_maximalIdeal N
  have hsQ : s ∉ Q N := by
    intro hmem
    have hx : MvPolynomial.X N ∈ Ideal.comap (algebraMap S T) (QT N) := hmem
    rw [comap_QT N] at hx
    exact X_not_mem_Q' N hx
  let φ := MvPolynomial.map (algebraMap (A_rest N) (F_rest N)) (σ := Fin N)
  let f : Ideal R → Ideal (C_split N) := fun P =>
    Ideal.map φ (Ideal.map (splitEquiv N).toRingHom
      (Ideal.comap (algebraMap S T) (liftToT s hs P)))
  have hf_le_ker : ∀ P : Ideal R, P ≤ Q N →
      Ideal.map (splitEquiv N).toRingHom
        (Ideal.comap (algebraMap S T) (liftToT s hs P)) ≤ RingHom.ker MvPolynomial.constantCoeff := by
    intro P hPQ
    have h1 : liftToT s hs P ≤ QT N := by
      rintro y ⟨n, z, hz, hzP⟩
      have hyQ : z ∈ Q N := hPQ hzP
      have hyQT : (s : T) ^ (n + 1) * y ∈ QT N := by
        rw [← hz]
        exact hyQ
      have hsQT : (s : T) ∉ QT N := fun h => hsQ h
      rcases (QT_isPrime N).mem_or_mem hyQT with hpow | hy_mem
      · exact (hsQT ((QT_isPrime N).mem_of_pow_mem (n + 1) hpow)).elim
      · exact hy_mem
    have h2 : Ideal.comap (algebraMap S T) (liftToT s hs P) ≤ Q' N := by
      rw [← comap_QT N]
      exact Ideal.comap_mono h1
    exact (Ideal.map_mono h2).trans (map_splitEquiv_Q'_le_ker N)
  have hf_comap_C : ∀ P : Ideal R, P ≤ Q N →
      Ideal.comap MvPolynomial.C
        (Ideal.map (splitEquiv N).toRingHom
          (Ideal.comap (algebraMap S T) (liftToT s hs P))) = ⊥ := by
    intro P hPQ
    rw [eq_bot_iff]
    intro a ha
    have ha_ker : MvPolynomial.C a ∈ RingHom.ker (MvPolynomial.constantCoeff : B_split N →+* A_rest N) :=
      (hf_le_ker P hPQ) ha
    simpa [RingHom.mem_ker] using ha_ker
  have hf_prime : ∀ P : Ideal R, P.IsPrime → P ≤ Q N → (f P).IsPrime := by
    intro P hP hPQ
    have hsP : s ∉ P := fun h => hsQ (hPQ h)
    have hT : (liftToT s hs P).IsPrime := liftToT_isPrime hs hP hsP
    have hS : (Ideal.comap (algebraMap S T) (liftToT s hs P)).IsPrime :=
      Ideal.IsPrime.comap (algebraMap S T)
    have hB : (Ideal.map (splitEquiv N).toRingHom
        (Ideal.comap (algebraMap S T) (liftToT s hs P))).IsPrime :=
      Ideal.map_isPrime_of_equiv (splitEquiv N)
    exact isPrime_map_fractionRing N hB (hf_comap_C P hPQ)
  have hf_strict : ∀ P₁ P₂ : Ideal R, P₁.IsPrime → P₂.IsPrime → P₂ ≤ Q N → P₁ < P₂ → f P₁ < f P₂ := by
    intro P₁ P₂ hP₁ hP₂ hP₂Q hlt
    have hsP₂ : s ∉ P₂ := fun h => hsQ (hP₂Q h)
    have hT_lt : liftToT s hs P₁ < liftToT s hs P₂ := liftToT_strictMono hs hP₁ hP₂ hsP₂ hlt
    have hS_lt : Ideal.comap (algebraMap S T) (liftToT s hs P₁) <
        Ideal.comap (algebraMap S T) (liftToT s hs P₂) := by
      refine lt_of_le_of_ne (Ideal.comap_mono hT_lt.le) ?_
      intro heq
      have hmap := congrArg (Ideal.map (algebraMap S T)) heq
      change Ideal.map (algebraMap S T) (Ideal.under S (liftToT s hs P₁)) =
        Ideal.map (algebraMap S T) (Ideal.under S (liftToT s hs P₂)) at hmap
      rw [IsLocalization.map_under m0.primeCompl T _, IsLocalization.map_under m0.primeCompl T _] at hmap
      exact hT_lt.ne hmap
    have hB_lt : Ideal.map (splitEquiv N).toRingHom
        (Ideal.comap (algebraMap S T) (liftToT s hs P₁)) <
        Ideal.map (splitEquiv N).toRingHom
        (Ideal.comap (algebraMap S T) (liftToT s hs P₂)) := by
      refine lt_of_le_of_ne (Ideal.map_mono hS_lt.le) ?_
      intro heq
      have hcomap := congrArg (Ideal.comap (splitEquiv N).toRingHom) heq
      rw [Ideal.comap_map_of_bijective (splitEquiv N).toRingHom (splitEquiv N).bijective,
        Ideal.comap_map_of_bijective (splitEquiv N).toRingHom (splitEquiv N).bijective] at hcomap
      exact hS_lt.ne hcomap
    have hB1 : (Ideal.map (splitEquiv N).toRingHom
        (Ideal.comap (algebraMap S T) (liftToT s hs P₁))).IsPrime := by
      have := liftToT_isPrime hs hP₁ (fun h => hsP₂ (hlt.le h))
      have := Ideal.IsPrime.comap (algebraMap S T) (K := liftToT s hs P₁)
      exact Ideal.map_isPrime_of_equiv (splitEquiv N)
    have hB2 : (Ideal.map (splitEquiv N).toRingHom
        (Ideal.comap (algebraMap S T) (liftToT s hs P₂))).IsPrime := by
      have := liftToT_isPrime hs hP₂ hsP₂
      have := Ideal.IsPrime.comap (algebraMap S T) (K := liftToT s hs P₂)
      exact Ideal.map_isPrime_of_equiv (splitEquiv N)
    refine lt_of_le_of_ne (Ideal.map_mono hB_lt.le) ?_
    intro heq
    have hcomap := congrArg (Ideal.comap φ) heq
    rw [comap_map_fractionRing N hB1 (hf_comap_C P₁ (hlt.le.trans hP₂Q)),
      comap_map_fractionRing N hB2 (hf_comap_C P₂ hP₂Q)] at hcomap
    exact hB_lt.ne hcomap
  obtain ⟨M, hM⟩ := exists_nat_ringKrullDim_le_mvPolynomial (F_rest N) N
  have := hf_prime (Q N) (Q_isPrime N) le_rfl
  have hkrull : (((f (Q N)).height : ℕ∞) : WithBot ℕ∞) ≤ ((M : ℕ∞) : WithBot ℕ∞) :=
    (Ideal.height_le_ringKrullDim_of_isPrime (I := f (Q N))).trans hM
  have hf_le : (f (Q N)).height ≤ M := WithBot.coe_le_coe.mp hkrull
  have hQ_le := height_le_of_strictMono_map (Q N) f hf_prime hf_strict M (Q N) (Q_isPrime N) le_rfl hf_le
  exact lt_of_le_of_lt hQ_le (WithTop.coe_lt_top M)

lemma Q_height_ge (n : ℕ) : (n : ℕ∞) ≤ (Q n).height := by
  induction n with
  | zero => simp
  | succ k ih =>
    have := Q_isPrime k
    have := Q_isPrime (k + 1)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (Q_lt_succ k)
    calc
      ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
      _ ≤ (Q k).height + 1 := by gcongr
      _ ≤ (Q (k + 1)).height := h1

/-! ## Proof of (**) -/

lemma fg_proper_height_lt_top (I : Ideal R) (hI_ne : I ≠ ⊤) (hI_fg : I.FG) : I.height < ⊤ := by
  have hI_max : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI_ne
  obtain ⟨s, hs⟩ := hI_fg
  have hrep : ∀ r : s, ∃ p : S × m0.primeCompl,
      IsLocalization.mk' T p.1 p.2 = (r.1 : T) := fun r =>
    IsLocalization.mk'_surjective m0.primeCompl (r.1 : T)
  choose p hfd using hrep
  let f : s → S := fun r => (p r).1
  let d : s → m0.primeCompl := fun r => (p r).2
  let N : ℕ := (Finset.univ.sup fun r : s => (f r).vars.sup id) + 1
  have hI_le_Q : I ≤ Q N := by
    rw [← hs, Ideal.span_le]
    intro r hr
    have hr_max : r ∈ IsLocalRing.maximalIdeal R := hI_max (hs ▸ Ideal.subset_span hr)
    have hr_ev : evT (r : T) = 0 := mem_maximalIdeal_R_iff.mp hr_max
    let rs : s := ⟨r, hr⟩
    have hspec : algebraMap S T (d rs : S) * (r : T) = algebraMap S T (f rs) := by
      rw [← hfd rs]
      exact IsLocalization.mk'_spec' T (f rs) (d rs)
    have hf_m0 : f rs ∈ m0 := by
      rw [mem_m0_iff]
      have := congrArg evT hspec
      simp only [map_mul, evT_algebraMap, hr_ev, mul_zero] at this
      exact this.symm
    have hf_in_Q' : f rs ∈ Q' N := by
      rw [← MvPolynomial.support_sum_monomial_coeff (f rs)]
      refine Ideal.sum_mem _ fun m hm => ?_
      have hm0 : m ≠ 0 := by
        intro h0
        subst h0
        have hcoeff : (f rs).coeff 0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        rw [mem_m0_iff, ev0, MvPolynomial.constantCoeff_eq] at hf_m0
        exact hcoeff hf_m0
      obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hi_vars : i ∈ (f rs).vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi_supp⟩
      have hi_lt : i < N := by
        have h1 : i ≤ (f rs).vars.sup id := Finset.le_sup (f := id) hi_vars
        have h2 : (f rs).vars.sup id ≤ Finset.univ.sup fun r' : s => (f r').vars.sup id :=
          Finset.le_sup (f := fun r' : s => (f r').vars.sup id) (Finset.mem_univ rs)
        exact Nat.lt_succ_of_le (h1.trans h2)
      have hmi : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp))
      let m' : ℕ →₀ ℕ := m - Finsupp.single i 1
      have hm_eq : m = Finsupp.single i 1 + m' := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [m', Nat.add_sub_of_le hmi]
        · simp [m', hj]
      have hmul : MvPolynomial.monomial m ((f rs).coeff m) =
          MvPolynomial.X i * MvPolynomial.monomial m' ((f rs).coeff m) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← hm_eq]
      rw [hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi_lt, rfl⟩)
    change (r : T) ∈ QT N
    have hprod_mem : algebraMap S T (d rs : S) * (r : T) ∈ QT N := by
      rw [hspec]
      exact Ideal.mem_map_of_mem _ hf_in_Q'
    have hunit : IsUnit (algebraMap S T (d rs : S)) := IsLocalization.map_units T (d rs)
    exact (Ideal.unit_mul_mem_iff_mem _ hunit).mp hprod_mem
  exact (Ideal.height_mono hI_le_Q).trans_lt (Q_height_lt_top N)

/-! ## Proof of (*) -/

noncomputable def ι (n : ℕ) : MvPolynomial (Fin n) ℂ →+* S :=
  (MvPolynomial.rename Fin.val).toRingHom

noncomputable def trunc (n : ℕ) : S →+* MvPolynomial (Fin n) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0)

lemma ι_trunc_eq_of_vars_lt (n : ℕ) {f : S} (hf : ∀ i ∈ f.vars, i < n) :
    ι n (trunc n f) = f := by
  rw [← MvPolynomial.support_sum_monomial_coeff f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_lt : ∀ i ∈ m.support, i < n := fun i hi =>
    hf i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)
  change ι n (trunc n (MvPolynomial.monomial m (f.coeff m))) = MvPolynomial.monomial m (f.coeff m)
  rw [trunc, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, map_mul]
  have hC : ι n (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by
    simp [ι]
  have hprod : ι n (m.prod fun i k => (if h : i < n then MvPolynomial.X ⟨i, h⟩ else (0 : MvPolynomial (Fin n) ℂ)) ^ k) =
      MvPolynomial.monomial m (1 : ℂ) := by
    rw [map_finsuppProd, MvPolynomial.monomial_eq, map_one, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_lt := hm_lt i hi
    simp [hi_lt, ι]
  rw [hC, hprod, MvPolynomial.C_mul_monomial, mul_one]

noncomputable def splitBTo (n : ℕ) : S →+* MvPolynomial {i : ℕ // n ≤ i} (MvPolynomial (Fin n) ℂ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => if h : i < n then MvPolynomial.C (MvPolynomial.X ⟨i, h⟩) else MvPolynomial.X ⟨i, Nat.le_of_not_lt h⟩)

noncomputable def splitBFrom (n : ℕ) : MvPolynomial {i : ℕ // n ≤ i} (MvPolynomial (Fin n) ℂ) →+* S :=
  MvPolynomial.eval₂Hom (ι n) (fun j => MvPolynomial.X j.1)

lemma splitBFrom_comp_splitBTo (n : ℕ) : (splitBFrom n).comp (splitBTo n) = RingHom.id S := by
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [RingHom.comp_apply, splitBTo, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      splitBFrom, MvPolynomial.eval₂Hom_C, ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, RingHom.id_apply]
  · intro i
    rw [RingHom.comp_apply, splitBTo, MvPolynomial.eval₂Hom_X']
    by_cases h : i < n
    · rw [dif_pos h, splitBFrom, MvPolynomial.eval₂Hom_C, ι, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_X, RingHom.id_apply]
    · rw [dif_neg h, splitBFrom, MvPolynomial.eval₂Hom_X', RingHom.id_apply]

lemma splitBTo_comp_splitBFrom (n : ℕ) :
    (splitBTo n).comp (splitBFrom n) = RingHom.id (MvPolynomial {i : ℕ // n ≤ i} (MvPolynomial (Fin n) ℂ)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, splitBFrom, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    have hcomp : (splitBTo n).comp (ι n) = MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro z
        rw [RingHom.comp_apply, ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, splitBTo, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      · intro i
        rw [RingHom.comp_apply, ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, splitBTo, MvPolynomial.eval₂Hom_X', dif_pos i.2]
    exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →+* _ => φ a) hcomp
  · intro j
    have hnot : ¬ j.1 < n := not_lt_of_ge j.2
    rw [RingHom.comp_apply, splitBFrom, MvPolynomial.eval₂Hom_X', splitBTo, MvPolynomial.eval₂Hom_X',
      dif_neg hnot, RingHom.id_apply]

noncomputable def splitBEquiv (n : ℕ) :
    S ≃+* MvPolynomial {i : ℕ // n ≤ i} (MvPolynomial (Fin n) ℂ) where
  toFun := splitBTo n
  invFun := splitBFrom n
  left_inv f := congrArg (fun φ : S →+* S => φ f) (splitBFrom_comp_splitBTo n)
  right_inv g := congrArg (fun φ : _ →+* _ => φ g) (splitBTo_comp_splitBFrom n)
  map_mul' := (splitBTo n).map_mul
  map_add' := (splitBTo n).map_add

lemma ideal_map_C_eq_ker {σ A : Type*} [CommRing A] (I : Ideal A) :
    Ideal.map (MvPolynomial.C : A →+* MvPolynomial σ A) I =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I) : MvPolynomial σ A →+* MvPolynomial σ (A ⧸ I)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.C a) = 0
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun m _ => ?_
    have hcoeff : f.coeff m ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := congrArg (fun p : MvPolynomial σ (A ⧸ I) => p.coeff m) hf
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      exact this
    have heq : MvPolynomial.monomial m (f.coeff m) = MvPolynomial.monomial m 1 * MvPolynomial.C (f.coeff m) := by
      rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul, add_zero, one_mul]
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hcoeff)

lemma isPrime_map_ι {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} (hI : I.IsPrime) :
    (Ideal.map (ι n) I).IsPrime := by
  have hcomp : (splitBEquiv n).toRingHom.comp (ι n) = MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C]
      change splitBTo n (MvPolynomial.C z) = MvPolynomial.C (MvPolynomial.C z)
      rw [splitBTo, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    · intro i
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      change splitBTo n (MvPolynomial.X i.1) = MvPolynomial.C (MvPolynomial.X i)
      rw [splitBTo, MvPolynomial.eval₂Hom_X', dif_pos i.2]
  have hmap : Ideal.map (splitBEquiv n).toRingHom (Ideal.map (ι n) I) = Ideal.map MvPolynomial.C I := by
    rw [Ideal.map_map, hcomp]
  have hprime_C : (Ideal.map (MvPolynomial.C : MvPolynomial (Fin n) ℂ →+*
      MvPolynomial {i : ℕ // n ≤ i} (MvPolynomial (Fin n) ℂ)) I).IsPrime := by
    rw [ideal_map_C_eq_ker]
    have : IsDomain (MvPolynomial (Fin n) ℂ ⧸ I) := Ideal.Quotient.isDomain I
    exact RingHom.ker_isPrime _
  rw [← hmap] at hprime_C
  have hback := Ideal.IsPrime.comap (splitBEquiv n).toRingHom
    (K := Ideal.map (splitBEquiv n).toRingHom (Ideal.map (ι n) I))
  rwa [Ideal.comap_map_of_bijective (splitBEquiv n).toRingHom (splitBEquiv n).bijective] at hback

lemma prime_finiteHeight_FG (P : Ideal R) (hP : P.IsPrime) (hP_lt : P.height < ⊤) : P.FG := by
  classical
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hP_lt.ne
  have hP_le_h : P.height ≤ h := le_of_eq hh.symm
  have hP_ne_max : P ≠ IsLocalRing.maximalIdeal R := by
    intro heq
    have hlt := Q_lt_maximalIdeal (h + 1)
    rw [← heq] at hlt
    have h1 := Q_height_ge (h + 1)
    have h2 : (Q (h + 1)).height ≤ P.height := Ideal.height_mono hlt.le
    have h3 : ((h + 1 : ℕ) : ℕ∞) ≤ (h : ℕ∞) := h1.trans (h2.trans hP_le_h)
    have h4 : h + 1 ≤ h := Nat.cast_le.mp h3
    omega
  have hP_lt_max : P < IsLocalRing.maximalIdeal R :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP.ne_top) hP_ne_max
  obtain ⟨s, hs_max, hsP⟩ := SetLike.exists_of_lt hP_lt_max
  let P_tilde : Ideal T := liftToT s hs_max P
  have hP_tilde_prime : P_tilde.IsPrime := liftToT_isPrime hs_max hP hsP
  have hP_tilde_max : P_tilde ≤ IsLocalRing.maximalIdeal T := liftToT_le_maximalIdeal hs_max hP hsP
  have hP_tilde_comap : Ideal.comap Rsub.subtype P_tilde = P := comap_liftToT hs_max hP hsP
  let P'' : Ideal S := Ideal.comap (algebraMap S T) P_tilde
  have hP''_prime : P''.IsPrime := Ideal.IsPrime.comap (algebraMap S T)
  have hP''_map : Ideal.map (algebraMap S T) P'' = P_tilde :=
    IsLocalization.map_under m0.primeCompl T P_tilde
  have hs_not_P_tilde : (s : T) ∉ P_tilde := by
    intro hmem
    have hmem' : s ∈ Ideal.comap Rsub.subtype P_tilde := hmem
    rw [hP_tilde_comap] at hmem'
    exact hsP hmem'
  let g : Ideal S → Ideal R := fun q => Ideal.comap Rsub.subtype (Ideal.map (algebraMap S T) q)
  have hg_prime : ∀ q : Ideal S, q.IsPrime → q ≤ P'' → (g q).IsPrime := by
    intro q hq hqP
    have hq_m0 : q ≤ m0 := by
      intro x hx
      rw [mem_m0_iff, ← evT_algebraMap]
      exact mem_maximalIdeal_T_iff.mp (hP_tilde_max (hqP hx))
    have : (Ideal.map (algebraMap S T) q).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint m0.primeCompl T q hq
        (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hq_m0 hx2))
    exact Ideal.IsPrime.comap Rsub.subtype
  have hg_strict : ∀ q₁ q₂ : Ideal S, q₁.IsPrime → q₂.IsPrime → q₂ ≤ P'' → q₁ < q₂ → g q₁ < g q₂ := by
    intro q₁ q₂ hq₁ hq₂ hq₂P hlt
    have hq₂_m0 : q₂ ≤ m0 := by
      intro x hx
      rw [mem_m0_iff, ← evT_algebraMap]
      exact mem_maximalIdeal_T_iff.mp (hP_tilde_max (hq₂P hx))
    have hq₁_m0 : q₁ ≤ m0 := hlt.le.trans hq₂_m0
    let qt₁ := Ideal.map (algebraMap S T) q₁
    let qt₂ := Ideal.map (algebraMap S T) q₂
    have hqt₁_prime : qt₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m0.primeCompl T q₁ hq₁
      (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hq₁_m0 hx2))
    have hqt_lt : qt₁ < qt₂ := by
      refine lt_of_le_of_ne (Ideal.map_mono hlt.le) ?_
      intro heq
      have hc := congrArg (Ideal.comap (algebraMap S T)) heq
      change Ideal.under S qt₁ = Ideal.under S qt₂ at hc
      rw [IsLocalization.under_map_of_isPrime_disjoint m0.primeCompl T hq₁
          (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hq₁_m0 hx2)),
        IsLocalization.under_map_of_isPrime_disjoint m0.primeCompl T hq₂
          (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hq₂_m0 hx2))] at hc
      exact hlt.ne hc
    refine lt_of_le_of_ne (Ideal.comap_mono hqt_lt.le) ?_
    intro heq
    obtain ⟨y, hy₂, hy₁⟩ := SetLike.exists_of_lt hqt_lt
    have hsy_mem : (s : T) * y ∈ Rsub := by
      simpa using pow_mul_mem_Rsub hs_max 1 le_rfl y
    let sy : R := ⟨(s : T) * y, hsy_mem⟩
    have hsy_in2 : sy ∈ g q₂ := Ideal.mul_mem_left qt₂ (s : T) hy₂
    rw [← heq] at hsy_in2
    have hsy_in1 : (s : T) * y ∈ qt₁ := hsy_in2
    have hs_not_qt1 : (s : T) ∉ qt₁ := by
      intro hmem
      have hqt2_le : qt₂ ≤ P_tilde := by
        rw [← hP''_map]
        exact Ideal.map_mono hq₂P
      exact hs_not_P_tilde (hqt2_le (hqt_lt.le hmem))
    rcases hqt₁_prime.mem_or_mem hsy_in1 with hs1 | hy1
    · exact hs_not_qt1 hs1
    · exact hy₁ hy1
  have hg_P'' : g P'' = P := by
    dsimp [g]
    rw [hP''_map, hP_tilde_comap]
  have hP''_le_h : P''.height ≤ h := by
    apply height_le_of_strictMono_map P'' g hg_prime hg_strict h P'' hP''_prime le_rfl
    rw [hg_P'']
    exact hP_le_h
  let Q'' : ℕ → Ideal S := fun n => Ideal.map (ι n) (Ideal.comap (ι n) P'')
  have hQ''_prime : ∀ n, (Q'' n).IsPrime := fun n =>
    isPrime_map_ι (Ideal.IsPrime.comap (ι n) (K := P''))
  have hQ''_le : ∀ n, Q'' n ≤ P'' := fun n => Ideal.map_comap_le
  have hQ''_mono : Monotone Q'' := by
    intro m n hmn
    rcases Nat.le.dest hmn with ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (Nat.le_add_right m k)).trans ?_
      have hcomp : ι (m + k) = (ι (m + k + 1)).comp (MvPolynomial.rename Fin.castSucc).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro z
          simp [ι]
        · intro i
          simp [ι]
      dsimp [Q'']
      rw [hcomp, ← Ideal.map_map]
      refine Ideal.map_mono ?_
      rw [← Ideal.comap_comap]
      exact Ideal.map_comap_le
  have hQ''_ht_le : ∀ n, (Q'' n).height ≤ h := fun n =>
    (Ideal.height_mono (hQ''_le n)).trans hP''_le_h
  let ht : ℕ → ℕ := fun n => ((Q'' n).height).toNat
  have hht_eq : ∀ n, (ht n : ℕ∞) = (Q'' n).height := fun n => by
    have hne : (Q'' n).height ≠ ⊤ := ((hQ''_ht_le n).trans_lt (WithTop.coe_lt_top h)).ne
    exact ENat.natCast_toNat hne
  have hht_le : ∀ n, ht n ≤ h := fun n => by
    have := hQ''_ht_le n
    rw [← hht_eq n] at this
    exact Nat.cast_le.mp this
  let s_hts : Finset ℕ := (Finset.range (h + 1)).filter (fun m => ∃ n, ht n = m)
  have hs_ne : s_hts.Nonempty :=
    ⟨ht 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hht_le 0)), ⟨0, rfl⟩⟩⟩
  obtain ⟨m_max, hm_mem, hm_max⟩ := Finset.exists_max_image s_hts id hs_ne
  obtain ⟨N, hN⟩ := (Finset.mem_filter.mp hm_mem).2
  have hstab : ∀ n ≥ N, Q'' n = Q'' N := by
    intro n hn
    apply le_antisymm _ (hQ''_mono hn)
    by_contra hnot
    have hlt : Q'' N < Q'' n := lt_of_le_of_ne (hQ''_mono hn) (fun heq => hnot (le_of_eq heq.symm))
    have := hQ''_prime N
    have := hQ''_prime n
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [← hht_eq N, ← hht_eq n, hN] at hstep
    have hle_n : m_max + 1 ≤ ht n := by
      have : ((m_max + 1 : ℕ) : ℕ∞) ≤ (ht n : ℕ∞) := by simpa using hstep
      exact Nat.cast_le.mp this
    have hn_mem : ht n ∈ s_hts :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hht_le n)), ⟨n, rfl⟩⟩
    have hn_le := hm_max (ht n) hn_mem
    dsimp at hn_le
    omega
  have hP''_eq : P'' = Q'' N := by
    apply le_antisymm _ (hQ''_le N)
    intro f hf
    let n := max N (f.vars.sup id + 1)
    have hvars : ∀ i ∈ f.vars, i < n := fun i hi =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _)
    have htrunc : trunc n f ∈ Ideal.comap (ι n) P'' := by
      change ι n (trunc n f) ∈ P''
      rw [ι_trunc_eq_of_vars_lt n hvars]
      exact hf
    have hf_Qn : f ∈ Q'' n := by
      rw [← ι_trunc_eq_of_vars_lt n hvars]
      exact Ideal.mem_map_of_mem _ htrunc
    rwa [hstab n (le_max_left _ _)] at hf_Qn
  have hP_N_fg : (Ideal.comap (ι N) P'').FG :=
    (isNoetherianRing_iff_ideal_fg (MvPolynomial (Fin N) ℂ)).mp inferInstance _
  have hP''_fg : P''.FG := by
    rw [hP''_eq]
    exact hP_N_fg.map (ι N)
  have hP_tilde_fg : P_tilde.FG := by
    rw [← hP''_map]
    exact hP''_fg.map (algebraMap S T)
  obtain ⟨G, hG⟩ := hP_tilde_fg
  have hG_Rsub : ∀ g : G, (g : T) ∈ Rsub := fun g => by
    have hg : (g : T) ∈ P_tilde := hG ▸ Ideal.subset_span g.2
    exact mem_Rsub_of_evT_eq_zero (mem_maximalIdeal_T_iff.mp (hP_tilde_max hg))
  have hGi_Rsub : ∀ g : G, iT * (g : T) ∈ Rsub := fun g => by
    have hg : (g : T) ∈ P_tilde := hG ▸ Ideal.subset_span g.2
    have hev : evT (iT * (g : T)) = 0 := by
      simp [mem_maximalIdeal_T_iff.mp (hP_tilde_max hg)]
    exact mem_Rsub_of_evT_eq_zero hev
  let gR : G → R := fun g => ⟨(g : T), hG_Rsub g⟩
  let giR : G → R := fun g => ⟨iT * (g : T), hGi_Rsub g⟩
  refine ⟨Finset.univ.image gR ∪ Finset.univ.image giR, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro r hr
    rw [← hP_tilde_comap]
    change (r : T) ∈ P_tilde
    rw [Finset.mem_coe, Finset.mem_union] at hr
    rcases hr with hr | hr
    · rcases Finset.mem_image.mp hr with ⟨g, _, rfl⟩
      exact hG ▸ Ideal.subset_span g.2
    · rcases Finset.mem_image.mp hr with ⟨g, _, rfl⟩
      exact P_tilde.mul_mem_left iT (hG ▸ Ideal.subset_span g.2)
  · intro r hr
    have hr_T : (r : T) ∈ Ideal.span (G : Set T) := by
      rw [hG]
      rw [← hP_tilde_comap] at hr
      exact hr
    change (r : T) ∈ Submodule.span T (G : Set T) at hr_T
    rw [Submodule.mem_span_finset] at hr_T
    obtain ⟨c, _, hc⟩ := hr_T
    choose r1 r2 hr12 using fun g : G => exists_decomp_T (c (g : T))
    have hr_sum : r = ∑ g : G, (r1 g * gR g + r2 g * giR g) := by
      ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_add, Subring.coe_mul]
      have hc1 : (r : T) = ∑ g : G, c (g : T) * (g : T) := by
        have := hc.symm
        rw [← Finset.sum_coe_sort G (fun g => c g • g)] at this
        simpa [smul_eq_mul] using this
      rw [hc1]
      refine Finset.sum_congr rfl fun g _ => ?_
      change c (g : T) * (g : T) = (r1 g : T) * (g : T) + (r2 g : T) * (iT * (g : T))
      rw [hr12 g]
      ring
    rw [hr_sum]
    refine Ideal.sum_mem _ fun g _ => Ideal.add_mem _ ?_ ?_
    · refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem gR (Finset.mem_univ g)))
    · refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem giR (Finset.mem_univ g)))

end OMA.P_mo_312186

theorem OMA.solution : type_of% @OMA.S_mo_312186.main := by
  refine ⟨OMA.P_mo_312186.R, inferInstance, inferInstance, OMA.P_mo_312186.instIsLocalRingR,
    OMA.P_mo_312186.not_isNoetherianRing_R, ?_, ?_, OMA.P_mo_312186.non_coherent_R⟩
  · intro P hP hP_lt
    exact OMA.P_mo_312186.prime_finiteHeight_FG P hP hP_lt
  · intro I hI_ne hI_fg
    exact OMA.P_mo_312186.fg_proper_height_lt_top I hI_ne hI_fg
