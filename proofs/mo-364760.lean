import OMAStatements.S_mo_364760
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Div

namespace OMA.S_mo_364760_sol

open OMA.S_mo_364760 Polynomial

private lemma inFlatFamily_zero : InFlatFamily 0 := by
  simp [InFlatFamily]

private lemma inFlatFamily_one : InFlatFamily 1 := by
  simp [InFlatFamily, Polynomial.coeff_one]

private lemma inFlatFamily_famT : InFlatFamily famT := by
  simp [InFlatFamily, famT]

private lemma inFlatFamily_famX : InFlatFamily famX := by
  simp [InFlatFamily, famX]

private lemma inFlatFamily_famY : InFlatFamily famY := by
  simp [InFlatFamily, famY]

private lemma inFlatFamily_famZ : InFlatFamily famZ := by
  simp [InFlatFamily, famZ]

private lemma inFlatFamily_add {p q : Qtu} (hp : InFlatFamily p) (hq : InFlatFamily q) :
    InFlatFamily (p + q) := by
  simp only [InFlatFamily, coeff_add] at hp hq ⊢
  rw [hp, hq, add_zero]

private lemma inFlatFamily_neg {p : Qtu} (hp : InFlatFamily p) :
    InFlatFamily (-p) := by
  simp only [InFlatFamily, coeff_neg] at hp ⊢
  rw [hp, neg_zero]

private lemma coeff_one_mul {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

private lemma inFlatFamily_mul {p q : Qtu} (hp : InFlatFamily p) (hq : InFlatFamily q) :
    InFlatFamily (p * q) := by
  simp only [InFlatFamily, coeff_one_mul, coeff_add, mul_coeff_zero] at hp hq ⊢
  rw [hp, hq]; simp

private lemma specFiberProj_coeff (p : Qtu) (n : ℕ) :
    (specFiberProj p).coeff n = (p.coeff n).coeff 0 := by
  simp [specFiberProj]

private lemma inCuspidalCubic_specFiberProj {p : Qtu} (hp : InFlatFamily p) :
    InCuspidalCubic (specFiberProj p) := by
  simp only [InCuspidalCubic, specFiberProj_coeff]
  exact hp

private lemma specFiber_mul {p q : Qtu} (hp : InFlatFamily p) (hq : InFlatFamily q) :
    (specFiberProj (p * q), specFiberNilp (p * q)) =
      specialFiberMul (specFiberProj p, specFiberNilp p) (specFiberProj q, specFiberNilp q) := by
  ext1
  · simp [specFiberProj, specialFiberMul, Polynomial.map_mul]
  · simp only [specFiberNilp, specialFiberMul, specFiberProj_coeff]
    rw [coeff_one_mul, coeff_add, coeff_one_mul, coeff_one_mul]
    simp only [InFlatFamily] at hp hq
    rw [hp, hq]
    ring

private lemma famT_mul_coeff (r : Qtu) (n : ℕ) :
    (famT * r).coeff n = Polynomial.X * r.coeff n := by
  simp [famT]

private noncomputable def liftC (f : Polynomial ℚ → Polynomial ℚ) (p : Qtu) : Qtu :=
  Finset.sum p.support (fun n => Polynomial.monomial n (f (p.coeff n)))

private lemma liftC_coeff (f : Polynomial ℚ → Polynomial ℚ) (hf : f 0 = 0) (p : Qtu) (n : ℕ) :
    (liftC f p).coeff n = f (p.coeff n) := by
  simp only [liftC, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, hf]

private lemma specFiber_ker {p : Qtu} (hp : InFlatFamily p) :
    (specFiberProj p = 0 ∧ specFiberNilp p = 0) ↔
      ∃ r : Qtu, InFlatFamily r ∧ p = famT * r := by
  constructor
  · rintro ⟨hproj, hnilp⟩
    have hf : Polynomial.divX (0 : Polynomial ℚ) = 0 := by
      ext n; simp
    refine ⟨liftC Polynomial.divX p, ?_, ?_⟩
    · simp only [InFlatFamily, liftC_coeff _ hf, coeff_divX, zero_add]
      exact hnilp
    · ext1 n
      rw [famT_mul_coeff, liftC_coeff _ hf]
      have h0 : (p.coeff n).coeff 0 = 0 := by
        simpa [specFiberProj_coeff] using congr_arg (fun f : Polynomial ℚ => f.coeff n) hproj
      have hx := Polynomial.X_mul_divX_add (p.coeff n)
      rw [h0, C_0, add_zero] at hx
      exact hx.symm
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, ?_⟩
    · ext n
      rw [specFiberProj_coeff, famT_mul_coeff, mul_comm, coeff_mul_X_zero]
      simp
    · simp only [specFiberNilp, famT_mul_coeff]
      rw [mul_comm, coeff_mul_X]
      exact hr

private lemma specFiber_surj (q : Polynomial ℚ) (c : ℚ) (hq : InCuspidalCubic q) :
    ∃ p : Qtu, InFlatFamily p ∧ specFiberProj p = q ∧ specFiberNilp p = c := by
  refine ⟨q.map Polynomial.C + Polynomial.monomial 1 (Polynomial.C c * Polynomial.X), ?_, ?_, ?_⟩
  · simp only [InFlatFamily, coeff_add, coeff_map, coeff_monomial, if_true]
    rw [hq]
    simp
  · ext n
    rw [specFiberProj_coeff, coeff_add, coeff_map, coeff_monomial]
    split_ifs with h
    · subst h
      simp [InCuspidalCubic] at hq
      simp [hq]
    · simp
  · simp only [specFiberNilp, coeff_add, coeff_map, coeff_monomial, if_true]
    rw [hq]
    simp

private lemma evalAt_surj (t0 : ℚ) (ht0 : t0 ≠ 0) (q : Polynomial ℚ) :
    ∃ p : Qtu, InFlatFamily p ∧ evalAt t0 p = q := by
  refine ⟨q.map Polynomial.C - Polynomial.monomial 1 (Polynomial.C (q.coeff 1)) +
      Polynomial.monomial 1 (Polynomial.C (q.coeff 1 / t0) * Polynomial.X), ?_, ?_⟩
  · simp [InFlatFamily]
  · ext n
    simp only [evalAt, coeff_map, coe_evalRingHom,
      coeff_add, coeff_sub, coeff_monomial]
    split_ifs with h
    · subst h
      simp [ht0]
    · simp

private lemma evalAt_ker (t0 : ℚ) (ht0 : t0 ≠ 0) (p : Qtu) (hp : InFlatFamily p) :
    evalAt t0 p = 0 ↔ ∃ r : Qtu, InFlatFamily r ∧ p = (famT - Polynomial.C (Polynomial.C t0)) * r := by
  have hfam : famT - Polynomial.C (Polynomial.C t0) = Polynomial.C (Polynomial.X - Polynomial.C t0) := by
    simp [famT, map_sub]
  constructor
  · intro hev
    have hroot : ∀ n, (p.coeff n).IsRoot t0 := by
      intro n
      simpa [IsRoot, evalAt] using congr_arg (fun g : Polynomial ℚ => g.coeff n) hev
    have hf : (0 : Polynomial ℚ) /ₘ (Polynomial.X - Polynomial.C t0) = 0 := Polynomial.zero_divByMonic _
    have hr : ∀ n, (liftC (fun f => f /ₘ (Polynomial.X - Polynomial.C t0)) p).coeff n
        = (p.coeff n) /ₘ (Polynomial.X - Polynomial.C t0) :=
      fun n => liftC_coeff _ hf p n
    refine ⟨liftC (fun f => f /ₘ (Polynomial.X - Polynomial.C t0)) p, ?_, ?_⟩
    · have h1 : (p.coeff 1).coeff 0 = ((Polynomial.X - Polynomial.C t0) *
          ((p.coeff 1) /ₘ (Polynomial.X - Polynomial.C t0))).coeff 0 := by
        rw [Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hroot 1)]
      rw [hp, mul_coeff_zero] at h1
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h1
      have hne : -t0 ≠ 0 := neg_ne_zero.mpr ht0
      have hres := eq_zero_of_ne_zero_of_mul_left_eq_zero hne h1.symm
      simp only [InFlatFamily, hr]
      exact hres
    · ext1 n
      rw [hfam, coeff_C_mul, hr]
      exact (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hroot n)).symm
  · rintro ⟨r, _, rfl⟩
    ext n
    simp [evalAt, hfam]

private lemma cohomology_les_dims (HK HX HC : CohomologyPair)
    (e : CohomologyLES HK HX HC) (hK : IsLengthOneSkyscraper HK) :
    h0 HX = h0 HC + 1 ∧ h1 HX = h1 HC := by
  have hsub : Subsingleton HK.H1 := (Module.finrank_eq_zero_iff_of_free ℚ HK.H1).mp hK.2
  have hdelta : e.delta = 0 := by
    ext x
    exact Subsingleton.elim _ _
  have hker_delta : LinearMap.ker e.delta = ⊤ := by
    rw [hdelta, LinearMap.ker_zero]
  have hrange_p0 : LinearMap.range e.p0 = ⊤ := by
    rw [e.exact_at_HC0, hker_delta]
  have hrange_i1 : LinearMap.range e.i1 = ⊥ := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
    · rintro rfl
      exact ⟨0, map_zero _⟩
  have hker_p1 : LinearMap.ker e.p1 = ⊥ := by
    rw [← e.exact_at_HX1, hrange_i1]
  have hp1_inj : Function.Injective e.p1 := LinearMap.ker_eq_bot.mp hker_p1
  have hp1_equiv : HX.H1 ≃ₗ[ℚ] HC.H1 := LinearEquiv.ofBijective e.p1 ⟨hp1_inj, e.p1_surjective⟩
  constructor
  · have hrn := e.p0.finrank_range_add_finrank_ker
    rw [hrange_p0, finrank_top, ← e.exact_at_HX0,
      LinearMap.finrank_range_of_inj e.i0_injective] at hrn
    change h0 HC + h0 HK = h0 HX at hrn
    rw [hK.1] at hrn
    exact hrn.symm
  · exact hp1_equiv.finrank_eq

private lemma part2_conclusions (HK HX0 HC HXt : ℤ → CohomologyPair)
    (hLES : ∀ m : ℤ, Nonempty (CohomologyLES (HK m) (HX0 m) (HC m)))
    (hK : ∀ m : ℤ, IsLengthOneSkyscraper (HK m))
    (hC : IsPlaneCubicCohomology HC)
    (hXt : IsTwistedCubicCohomology HXt) :
    (∀ m : ℤ, h0 (HX0 m) = h0 (HC m) + 1 ∧ h1 (HX0 m) = h1 (HC m)) ∧
      h0 (HXt 0) = 1 ∧ h1 (HXt 0) = 0 ∧
      h0 (HX0 0) = 2 ∧ h1 (HX0 0) = 1 ∧
      h0 (HXt 0) < h0 (HX0 0) ∧ h1 (HXt 0) < h1 (HX0 0) ∧
      (∀ m : ℤ, chi (HX0 m) = 3 * m + 1 ∧ chi (HXt m) = 3 * m + 1) ∧
      (∀ m : ℤ, 1 ≤ m → h0 (HX0 m) = h0 (HXt m) ∧ h1 (HX0 m) = h1 (HXt m)) ∧
      (∀ m : ℤ, m ≤ 0 → h0 (HX0 m) = h0 (HXt m) + 1 ∧ h1 (HX0 m) = h1 (HXt m) + 1) := by
  have hdim : ∀ m : ℤ, h0 (HX0 m) = h0 (HC m) + 1 ∧ h1 (HX0 m) = h1 (HC m) := by
    intro m
    obtain ⟨e⟩ := hLES m
    exact cohomology_les_dims (HK m) (HX0 m) (HC m) e (hK m)
  have hXt0 := hXt.1 0 (le_refl 0)
  have hXt0_0 : h0 (HXt 0) = 1 := by simpa using hXt0.1
  have hXt0_1 : h1 (HXt 0) = 0 := hXt0.2
  have hX0_0_0 : h0 (HX0 0) = 2 := by
    rw [(hdim 0).1, hC.1.1]
  have hX0_0_1 : h1 (HX0 0) = 1 := by
    rw [(hdim 0).2, hC.1.2]
  refine ⟨hdim, hXt0_0, hXt0_1, hX0_0_0, hX0_0_1, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro m
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hm1 : m ≤ -1 := by omega
      have hCm := hC.2.2 m hm1
      have hXtm := hXt.2 m hm1
      have hX0m := hdim m
      simp only [chi]
      rw [hX0m.1, hX0m.2, hCm.1, hCm.2, hXtm.1, hXtm.2]
      omega
    · simp only [chi]
      rw [hX0_0_0, hX0_0_1, hXt0_0, hXt0_1]
      omega
    · have hm1 : 1 ≤ m := by omega
      have hCm := hC.2.1 m hm1
      have hXtm := hXt.1 m (by omega)
      have hX0m := hdim m
      simp only [chi]
      rw [hX0m.1, hX0m.2, hCm.1, hCm.2, hXtm.1, hXtm.2]
      omega
  · intro m hm
    have hCm := hC.2.1 m hm
    have hXtm := hXt.1 m (by omega)
    have hX0m := hdim m
    rw [hX0m.1, hX0m.2, hCm.1, hCm.2, hXtm.1, hXtm.2]
    omega
  · intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm_lt
    · omega
    · have hm1 : m ≤ -1 := by omega
      have hCm := hC.2.2 m hm1
      have hXtm := hXt.2 m hm1
      have hX0m := hdim m
      rw [hX0m.1, hX0m.2, hCm.1, hCm.2, hXtm.1, hXtm.2]
      omega

private def mkPair (n0 n1 : ℕ) : CohomologyPair where
  H0 := Fin n0 → ℚ
  H1 := Fin n1 → ℚ
  addCommGroup0 := inferInstance
  moduleRat0 := inferInstance
  finiteDim0 := inferInstance
  addCommGroup1 := inferInstance
  moduleRat1 := inferInstance
  finiteDim1 := inferInstance

private lemma h0_mkPair (a b : ℕ) : h0 (mkPair a b) = a :=
  Module.finrank_fin_fun ℚ

private lemma h1_mkPair (a b : ℕ) : h1 (mkPair a b) = b :=
  Module.finrank_fin_fun ℚ

private def realHK (_ : ℤ) : CohomologyPair := mkPair 1 0

private def dC0 (m : ℤ) : ℕ := if m = 0 then 1 else if 1 ≤ m then (3 * m).toNat else 0
private def dC1 (m : ℤ) : ℕ := if m = 0 then 1 else if 1 ≤ m then 0 else (-3 * m).toNat

private def realHC (m : ℤ) : CohomologyPair := mkPair (dC0 m) (dC1 m)

private def realHX0 (m : ℤ) : CohomologyPair where
  H0 := (Fin 1 → ℚ) × (realHC m).H0
  H1 := (realHC m).H1
  addCommGroup0 := inferInstance
  moduleRat0 := inferInstance
  finiteDim0 := inferInstance
  addCommGroup1 := inferInstance
  moduleRat1 := inferInstance
  finiteDim1 := inferInstance

private def realHXt (m : ℤ) : CohomologyPair :=
  mkPair (if 0 ≤ m then (3 * m + 1).toNat else 0) (if 0 ≤ m then 0 else (-3 * m - 1).toNat)

private lemma part3_realization :
    ∃ (HK HX0 HC HXt : ℤ → CohomologyPair),
      (∀ m : ℤ, Nonempty (CohomologyLES (HK m) (HX0 m) (HC m))) ∧
      (∀ m : ℤ, IsLengthOneSkyscraper (HK m)) ∧
      IsPlaneCubicCohomology HC ∧
      IsTwistedCubicCohomology HXt := by
  refine ⟨realHK, realHX0, realHC, realHXt, ?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨{
      i0 := LinearMap.inl ℚ (realHK m).H0 (realHC m).H0
      p0 := LinearMap.snd ℚ (realHK m).H0 (realHC m).H0
      delta := 0
      i1 := 0
      p1 := LinearMap.id
      i0_injective := fun _ _ h => congr_arg Prod.fst h
      exact_at_HX0 := (LinearMap.ker_snd ℚ (realHK m).H0 (realHC m).H0).symm
      exact_at_HC0 := by
        unfold IsExactAt
        rw [LinearMap.ker_zero]
        exact LinearMap.range_eq_top.mpr (fun y => ⟨(0, y), rfl⟩)
      exact_at_HK1 := by
        unfold IsExactAt
        ext x
        constructor
        · intro _
          exact LinearMap.mem_ker.mpr (LinearMap.zero_apply x)
        · intro _
          exact LinearMap.mem_range.mpr ⟨0,
            (show ∀ a b : Fin 0 → ℚ, a = b from fun a b => funext (fun i => Fin.elim0 i)) _ _⟩
      exact_at_HX1 := by
        unfold IsExactAt
        rw [LinearMap.range_zero]
        exact (LinearMap.ker_eq_bot.mpr (fun _ _ h => h)).symm
      p1_surjective := Function.surjective_id
    }⟩
  · intro m
    exact ⟨h0_mkPair 1 0, h1_mkPair 1 0⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [realHC, h0_mkPair, h1_mkPair, dC0, dC1]
    · intro m hm
      have hne : m ≠ 0 := by omega
      simp [realHC, h0_mkPair, h1_mkPair, dC0, dC1, hne, hm]
    · intro m hm
      have hne : m ≠ 0 := by omega
      have hnot : ¬ (1 ≤ m) := by omega
      simp [realHC, h0_mkPair, h1_mkPair, dC0, dC1, hne, hnot]
  · refine ⟨?_, ?_⟩
    · intro m hm
      simp [realHXt, h0_mkPair, h1_mkPair, hm]
    · intro m hm
      have hnot : ¬ (0 ≤ m) := by omega
      simp [realHXt, h0_mkPair, h1_mkPair, hnot]

end OMA.S_mo_364760_sol

theorem OMA.solution : type_of% @OMA.S_mo_364760.main := by
  refine ⟨?_, ?_, OMA.S_mo_364760_sol.part3_realization⟩
  · refine ⟨OMA.S_mo_364760_sol.inFlatFamily_zero,
      OMA.S_mo_364760_sol.inFlatFamily_one,
      OMA.S_mo_364760_sol.inFlatFamily_famT,
      OMA.S_mo_364760_sol.inFlatFamily_famX,
      OMA.S_mo_364760_sol.inFlatFamily_famY,
      OMA.S_mo_364760_sol.inFlatFamily_famZ,
      fun p q hp hq => ⟨OMA.S_mo_364760_sol.inFlatFamily_add hp hq,
        OMA.S_mo_364760_sol.inFlatFamily_neg hp,
        OMA.S_mo_364760_sol.inFlatFamily_mul hp hq⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_364760.famX, OMA.S_mo_364760.famY]; ring
    · simp [OMA.S_mo_364760.famT, OMA.S_mo_364760.famX, OMA.S_mo_364760.famY, OMA.S_mo_364760.famZ]; ring
    · simp [OMA.S_mo_364760.famT, OMA.S_mo_364760.famX, OMA.S_mo_364760.famY, OMA.S_mo_364760.famZ]; ring
    · simp [OMA.S_mo_364760.famT, OMA.S_mo_364760.famY, OMA.S_mo_364760.famZ]; ring
    · intro p _ htp
      have hne : OMA.S_mo_364760.famT ≠ 0 := by
        simp [OMA.S_mo_364760.famT]
      exact (mul_eq_zero.mp htp).resolve_left hne
    · intro p q hp hq
      exact ⟨OMA.S_mo_364760_sol.inCuspidalCubic_specFiberProj hp,
        OMA.S_mo_364760_sol.specFiber_mul hp hq,
        OMA.S_mo_364760_sol.specFiber_ker hp⟩
    · exact OMA.S_mo_364760_sol.specFiber_surj
    · ext n; simp [OMA.S_mo_364760.specFiberProj, OMA.S_mo_364760.famZ]
    · simp [OMA.S_mo_364760.specFiberNilp, OMA.S_mo_364760.famZ]
    · ext1 <;> simp [OMA.S_mo_364760.specialFiberMul, OMA.S_mo_364760.specFiberProj,
        OMA.S_mo_364760.specFiberNilp, OMA.S_mo_364760.famZ]
    · ext1 <;> simp [OMA.S_mo_364760.specialFiberMul, OMA.S_mo_364760.specFiberProj,
        OMA.S_mo_364760.specFiberNilp, OMA.S_mo_364760.famX, OMA.S_mo_364760.famZ]
    · ext1 <;> simp [OMA.S_mo_364760.specialFiberMul, OMA.S_mo_364760.specFiberProj,
        OMA.S_mo_364760.specFiberNilp, OMA.S_mo_364760.famY, OMA.S_mo_364760.famZ]
    · intro t0 ht0
      exact ⟨OMA.S_mo_364760_sol.evalAt_surj t0 ht0,
        OMA.S_mo_364760_sol.evalAt_ker t0 ht0⟩
  · exact OMA.S_mo_364760_sol.part2_conclusions
