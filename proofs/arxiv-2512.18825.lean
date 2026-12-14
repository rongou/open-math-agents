import OMAStatements.S_arxiv_2512_18825
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log

namespace Arxiv251218825Proof

open Filter Topology Polynomial

/-! ### Section 1: Gleason polynomials `cPoly`, iterated polynomials `PInt` and `PF` -/

noncomputable def cPoly : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => (cPoly n) ^ 2 + X

lemma cPoly_monic_and_deg (n : ℕ) :
    (cPoly (n + 1)).Monic ∧ (cPoly (n + 1)).natDegree = 2 ^ n := by
  induction n with
  | zero =>
    simp [cPoly, monic_X]
  | succ n ih =>
    rcases ih with ⟨hm, hd⟩
    have hm2 : ((cPoly (n + 1)) ^ 2).Monic := hm.pow 2
    have hd2 : ((cPoly (n + 1)) ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [hm.natDegree_pow, hd]; ring
    have hlt : (X : ℤ[X]).natDegree < ((cPoly (n + 1)) ^ 2).natDegree := by
      rw [natDegree_X, hd2]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hdeg_lt : (X : ℤ[X]).degree < ((cPoly (n + 1)) ^ 2).degree :=
      degree_lt_degree hlt
    refine ⟨?_, ?_⟩
    · simpa [cPoly] using hm2.add_of_left hdeg_lt
    · rw [cPoly, natDegree_add_eq_left_of_natDegree_lt hlt, hd2]

lemma cPoly_monic (n : ℕ) : (cPoly (n + 1)).Monic := (cPoly_monic_and_deg n).1

lemma cPoly_natDegree (n : ℕ) : (cPoly (n + 1)).natDegree = 2 ^ n := (cPoly_monic_and_deg n).2

lemma cPoly_coeff_zero_one (n : ℕ) :
    (cPoly (n + 1)).coeff 0 = 0 ∧ (cPoly (n + 1)).coeff 1 = 1 := by
  induction n with
  | zero => simp [cPoly]
  | succ n ih =>
    rcases ih with ⟨h0, _⟩
    have hsq0 : ((cPoly (n + 1)) ^ 2).coeff 0 = 0 := by
      rw [sq, Polynomial.mul_coeff_zero, h0, mul_zero]
    have hsq1 : ((cPoly (n + 1)) ^ 2).coeff 1 = 0 := by
      rw [sq, coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
      simp [h0]
    constructor
    · rw [cPoly, coeff_add, hsq0, coeff_X_zero, add_zero]
    · rw [cPoly, coeff_add, hsq1, coeff_X_one, zero_add]

lemma cPoly_separable_C (n : ℕ) :
    ((cPoly (n + 1)).map (Int.castRingHom ℂ)).Separable := by
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun a =>
    or_iff_not_imp_left.2 fun h h' => ?_
  rw [derivative_map, ← algebraMap_int_eq, aeval_map_algebraMap, not_not] at *
  have hx : IsIntegral ℤ (aeval a (cPoly n * derivative (cPoly n))) :=
    adjoin_le_integralClosure ⟨_, cPoly_monic n, h⟩ (aeval_mem_adjoin_singleton ℤ a)
  simp [cPoly, derivative_pow, map_ofNat] at h'
  rw [show aeval a (cPoly n * derivative (cPoly n)) = algebraMap ℚ ℂ (-1 / 2) by
    simp; linear_combination h' / 2,
    isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective, IsIntegrallyClosed.isIntegral_iff] at hx
  obtain ⟨y, hy⟩ := hx
  have : ((2 * y + 1 : ℤ) : ℚ) = 0 := by push_cast; simp at hy; linarith
  norm_cast at this; omega

lemma exists_good_tau (n : ℕ) :
    ∃ τ : ℂ, ((cPoly (n + 1)).map (Int.castRingHom ℂ)).IsRoot τ ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ ((cPoly k).map (Int.castRingHom ℂ)).IsRoot τ := by
  set f : ℂ[X] := (cPoly (n + 1)).map (Int.castRingHom ℂ)
  have hf_monic : f.Monic := (cPoly_monic n).map _
  have hf_deg : f.natDegree = 2 ^ n := by
    rw [(cPoly_monic n).natDegree_map (Int.castRingHom ℂ), cPoly_natDegree]
  have hf_sep : f.Separable := cPoly_separable_C n
  have hf_splits : f.Splits := IsAlgClosed.splits f
  have hf_card : f.roots.toFinset.card = 2 ^ n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf_sep)]
    rw [← Polynomial.Splits.natDegree_eq_card_roots hf_splits, hf_deg]
  let bad : Finset ℂ :=
    (Finset.Icc 1 n).biUnion fun k => ((cPoly k).map (Int.castRingHom ℂ)).roots.toFinset
  have hbad_card : bad.card < 2 ^ n := by
    have h1 : bad.card ≤ ∑ k ∈ Finset.Icc 1 n, (((cPoly k).map (Int.castRingHom ℂ)).roots.toFinset).card :=
      Finset.card_biUnion_le
    have h2 : ∀ k ∈ Finset.Icc 1 n,
        (((cPoly k).map (Int.castRingHom ℂ)).roots.toFinset).card ≤ 2 ^ (k - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hle1 := Multiset.toFinset_card_le ((cPoly (m + 1)).map (Int.castRingHom ℂ)).roots
      have hle2 := Polynomial.card_roots' ((cPoly (m + 1)).map (Int.castRingHom ℂ))
      have hdeg : ((cPoly (m + 1)).map (Int.castRingHom ℂ)).natDegree = 2 ^ m := by
        rw [(cPoly_monic m).natDegree_map (Int.castRingHom ℂ), cPoly_natDegree]
      simpa [hdeg] using le_trans hle1 hle2
    have h3 : ∑ k ∈ Finset.Icc 1 n, 2 ^ (k - 1) = 2 ^ n - 1 := by
      clear h1 h2 bad hf_card hf_splits hf_sep hf_deg hf_monic f
      induction n with
      | zero => simp
      | succ m ihm =>
        by_cases hm : m = 0
        · subst hm; decide
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
          rw [Finset.sum_Icc_succ_top (by omega), ihm, Nat.add_sub_cancel]
          have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          omega
    have h4 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    calc bad.card ≤ ∑ k ∈ Finset.Icc 1 n, 2 ^ (k - 1) := le_trans h1 (Finset.sum_le_sum h2)
      _ = 2 ^ n - 1 := h3
      _ < 2 ^ n := by omega
  have hlt : bad.card < f.roots.toFinset.card := by omega
  obtain ⟨τ, hτ_mem, hτ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨τ, ?_, ?_⟩
  · exact (Polynomial.mem_roots hf_monic.ne_zero).mp (Multiset.mem_toFinset.mp hτ_mem)
  · intro k hk1 hkn hroot
    apply hτ_not_bad
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hne : ((cPoly (m + 1)).map (Int.castRingHom ℂ)) ≠ 0 := ((cPoly_monic m).map _).ne_zero
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)

/-! ### Iterated polynomials `PInt` over `ℂ[X]` and `PF` over `F = FractionRing ℂ[X]` -/

abbrev F : Type := FractionRing (Polynomial ℂ)

noncomputable def tF : F := algebraMap (Polynomial ℂ) F Polynomial.X

noncomputable def PInt : ℕ → (Polynomial ℂ)[X]
  | 0 => X
  | n + 1 => (PInt n) ^ 2 + C (Polynomial.X : Polynomial ℂ)

lemma PInt_monic_and_deg (n : ℕ) : (PInt n).Monic ∧ (PInt n).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [PInt, monic_X]
  | succ n ih =>
    rcases ih with ⟨hm, hd⟩
    have hm2 : ((PInt n) ^ 2).Monic := hm.pow 2
    have hd2 : ((PInt n) ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [hm.natDegree_pow, hd]; ring
    have hlt : (C (Polynomial.X : Polynomial ℂ)).natDegree < ((PInt n) ^ 2).natDegree := by
      rw [natDegree_C, hd2]; positivity
    exact ⟨by simpa [PInt] using hm2.add_of_left (degree_lt_degree hlt),
      by rw [PInt, natDegree_add_eq_left_of_natDegree_lt hlt, hd2]⟩

lemma PInt_monic (n : ℕ) : (PInt n).Monic := (PInt_monic_and_deg n).1
lemma PInt_natDegree (n : ℕ) : (PInt n).natDegree = 2 ^ n := (PInt_monic_and_deg n).2

lemma PInt_comp (n : ℕ) :
    PInt (n + 1) = (PInt n).comp (X ^ 2 + C (Polynomial.X : Polynomial ℂ)) := by
  induction n with
  | zero => simp [PInt]
  | succ n ih =>
    change (PInt (n + 1)) ^ 2 + C (Polynomial.X : Polynomial ℂ) =
      ((PInt n) ^ 2 + C (Polynomial.X : Polynomial ℂ)).comp (X ^ 2 + C (Polynomial.X : Polynomial ℂ))
    rw [ih]
    simp only [add_comp, pow_comp, C_comp]

lemma PInt_coeff_zero (n : ℕ) :
    (PInt n).coeff 0 = (cPoly n).map (Int.castRingHom ℂ) := by
  induction n with
  | zero => simp [PInt, cPoly]
  | succ n ih =>
    rw [PInt, coeff_add, coeff_C_zero, sq, Polynomial.mul_coeff_zero, ih]
    simp [cPoly, sq]

lemma PInt_eval_X (n : ℕ) :
    (PInt n).eval (Polynomial.X : Polynomial ℂ) = (cPoly (n + 1)).map (Int.castRingHom ℂ) := by
  induction n with
  | zero => simp [PInt, cPoly]
  | succ n ih =>
    simp only [PInt, eval_add, eval_pow, eval_C, ih, cPoly, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X]

lemma PInt_coeff_dvd_X (n : ℕ) (hn : 1 ≤ n) :
    ∀ k < 2 ^ n, (Polynomial.X : Polynomial ℂ) ∣ (PInt n).coeff k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    intro k hk
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · simp [PInt]
    · simp [PInt, coeff_X_pow]
  | succ m ihm =>
    intro k hk
    rw [PInt, coeff_add]
    have hdvdC : (Polynomial.X : Polynomial ℂ) ∣ (C (Polynomial.X : Polynomial ℂ)).coeff k := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [coeff_C, hk0]
    refine dvd_add ?_ hdvdC
    rw [sq, coeff_mul]
    refine Finset.dvd_sum fun ab hab => ?_
    have hab_eq : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < 2 ^ (m + 1)
    · exact dvd_mul_of_dvd_left (ihm ab.1 h1) _
    · have h2 : ab.2 < 2 ^ (m + 1) := by
        have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
        omega
      exact dvd_mul_of_dvd_right (ihm ab.2 h2) _

lemma PInt_irreducible (n : ℕ) (hn : 1 ≤ n) : Irreducible (PInt n) := by
  let P : Ideal (Polynomial ℂ) := Ideal.span {(Polynomial.X : Polynomial ℂ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [(PInt_monic n).leadingCoeff]
    exact fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  · intro k hk
    have hk_nat : k < 2 ^ n := by
      rw [← PInt_natDegree n]
      exact (Polynomial.degree_eq_natDegree (PInt_monic n).ne_zero ▸ hk |> Nat.cast_lt.mp)
    exact Ideal.mem_span_singleton.mpr (PInt_coeff_dvd_X n hn k hk_nat)
  · rw [Polynomial.degree_eq_natDegree (PInt_monic n).ne_zero, PInt_natDegree n]
    have : 0 < 2 ^ n := by positivity
    exact_mod_cast this
  · rw [PInt_coeff_zero n]
    intro hmem
    have hP2 : P ^ 2 = Ideal.span {((Polynomial.X : Polynomial ℂ) ^ 2)} := by
      simp [P, Ideal.span_singleton_pow]
    rw [hP2, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    have hc1 : ((cPoly n).map (Int.castRingHom ℂ)).coeff 1 = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [coeff_map, (cPoly_coeff_zero_one m).2]; simp
    have hq1 : ((Polynomial.X : Polynomial ℂ) ^ 2 * q).coeff 1 = 0 := by
      rw [coeff_X_pow_mul']
      simp
    rw [hq, hq1] at hc1
    norm_num at hc1
  · exact (PInt_monic n).isPrimitive

noncomputable def PF (n : ℕ) : F[X] := (PInt n).map (algebraMap (Polynomial ℂ) F)

lemma PF_zero : PF 0 = X := by simp [PF, PInt]

lemma PF_succ (n : ℕ) : PF (n + 1) = (PF n) ^ 2 + C tF := by
  simp [PF, PInt, tF]

lemma PF_comp (n : ℕ) : PF (n + 1) = (PF n).comp (X ^ 2 + C tF) := by
  rw [PF, PInt_comp, Polynomial.map_comp]
  simp [PF, tF]

lemma PF_monic (n : ℕ) : (PF n).Monic := (PInt_monic n).map _

lemma PF_natDegree (n : ℕ) : (PF n).natDegree = 2 ^ n := by
  unfold PF
  rw [(PInt_monic n).natDegree_map _, PInt_natDegree]

lemma PF_irreducible (n : ℕ) (hn : 1 ≤ n) : Irreducible (PF n) :=
  ((PInt_monic n).irreducible_iff_irreducible_map_fraction_map (K := F)).mp (PInt_irreducible n hn)

lemma PF_separable (n : ℕ) : (PF n).Separable := by
  cases n with
  | zero => rw [PF_zero]; exact Polynomial.separable_X
  | succ m => exact (PF_irreducible (m + 1) (by omega)).separable

lemma fiber_eq_PF (K : Type) [Field K] [Algebra F K] (n : ℕ) :
    OMA.S_arxiv_2512_18825.fiber (X ^ 2 + C (algebraMap F K tF)) 1 2 0 1 n =
      (PF n).map (algebraMap F K) := by
  have hpair : ∀ k, OMA.S_arxiv_2512_18825.iteratePair (X ^ 2 + C (algebraMap F K tF)) 1 2 k =
      ((PF k).map (algebraMap F K), 1) := by
    intro k
    induction k with
    | zero => simp [OMA.S_arxiv_2512_18825.iteratePair, PF_zero]
    | succ k ih =>
      simp only [OMA.S_arxiv_2512_18825.iteratePair, ih, OMA.S_arxiv_2512_18825.homogeneousEval,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      ext m
      · simp [PF_succ, coeff_X_pow, coeff_C]; ring
      · simp [coeff_one]
  simp [OMA.S_arxiv_2512_18825.fiber, hpair n]

/-! ### Section 2: PowerSeries Hensel lift, IsDomain, and valuation order -/

noncomputable def psOrder (f : PowerSeries ℂ) (hf : f ≠ 0) : ℕ :=
  Nat.find (not_forall.mp (mt PowerSeries.ext hf))

lemma psOrder_spec (f : PowerSeries ℂ) (hf : f ≠ 0) :
    PowerSeries.coeff (psOrder f hf) f ≠ 0 := by
  unfold psOrder
  exact Nat.find_spec (not_forall.mp (mt PowerSeries.ext hf))

lemma psOrder_lt (f : PowerSeries ℂ) (hf : f ≠ 0) {j : ℕ} (hj : j < psOrder f hf) :
    PowerSeries.coeff j f = 0 := by
  have h := Nat.find_min (not_forall.mp (mt PowerSeries.ext hf)) hj
  simpa using h

lemma ps_mul_ne_zero {f g : PowerSeries ℂ} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  intro h0
  set mf := psOrder f hf
  set mg := psOrder g hg
  have hne : PowerSeries.coeff (mf + mg) (f * g) ≠ 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (mf, mg)]
    · exact mul_ne_zero (psOrder_spec f hf) (psOrder_spec g hg)
    · intro ab hab hneq
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < mf
      · rw [psOrder_lt f hf h1, zero_mul]
      · have h2 : ab.2 < mg := by
          by_contra hge
          apply hneq; ext <;> omega
        rw [psOrder_lt g hg h2, mul_zero]
    · intro h
      have hmem : (mf, mg) ∈ Finset.antidiagonal (mf + mg) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem h
  exact hne (by rw [h0, map_zero])

instance instNoZeroDivisorsPowerSeriesC : NoZeroDivisors (PowerSeries ℂ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    by_contra hne
    rw [not_or] at hne
    exact ps_mul_ne_zero hne.1 hne.2 h

instance instIsDomainPowerSeriesC : IsDomain (PowerSeries ℂ) := {}

lemma psOrder_mul (f g : PowerSeries ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
    psOrder (f * g) (mul_ne_zero hf hg) = psOrder f hf + psOrder g hg := by
  set mf := psOrder f hf
  set mg := psOrder g hg
  have hne : PowerSeries.coeff (mf + mg) (f * g) ≠ 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (mf, mg)]
    · exact mul_ne_zero (psOrder_spec f hf) (psOrder_spec g hg)
    · intro ab hab hneq
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < mf
      · rw [psOrder_lt f hf h1, zero_mul]
      · have h2 : ab.2 < mg := by
          by_contra hge
          apply hneq; ext <;> omega
        rw [psOrder_lt g hg h2, mul_zero]
    · intro h
      have hmem : (mf, mg) ∈ Finset.antidiagonal (mf + mg) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem h
  have hlt : ∀ j < mf + mg, PowerSeries.coeff j (f * g) = 0 := by
    intro j hj
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < mf
    · rw [psOrder_lt f hf h1, zero_mul]
    · rw [psOrder_lt g hg (by omega), mul_zero]
  have hle : psOrder (f * g) (mul_ne_zero hf hg) ≤ mf + mg :=
    Nat.find_min' (not_forall.mp (mt PowerSeries.ext (mul_ne_zero hf hg))) (by simpa using hne)
  have hge : mf + mg ≤ psOrder (f * g) (mul_ne_zero hf hg) := by
    by_contra h
    exact psOrder_spec (f * g) (mul_ne_zero hf hg) (hlt _ (by omega))
  omega

lemma not_isSquare_of_coeff_zero_one (u : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u ≠ 0) :
    ¬ IsSquare (algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) u) := by
  rintro ⟨y, hy⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries ℂ)) y
  have hb : (b : PowerSeries ℂ) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hu : u ≠ 0 := fun h => h1 (by simp [h])
  have heq_frac :
      algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) ((b : PowerSeries ℂ) * (b : PowerSeries ℂ) * u) =
      algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (a * a) := by
    simp only [map_mul, hy]
    calc algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (b : PowerSeries ℂ) *
          algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (b : PowerSeries ℂ) * (y * y)
        = (y * algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (b : PowerSeries ℂ)) *
          (y * algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (b : PowerSeries ℂ)) := by ring
      _ = algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) a *
          algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) a := by rw [hab]
  have heq : (b : PowerSeries ℂ) * (b : PowerSeries ℂ) * u = a * a :=
    IsFractionRing.injective (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) heq_frac
  have ha : a ≠ 0 := by
    intro ha0
    have : (b : PowerSeries ℂ) * (b : PowerSeries ℂ) * u = 0 := by rw [heq, ha0, mul_zero]
    exact mul_ne_zero (mul_ne_zero hb hb) hu this
  have hord_u : psOrder u hu = 1 := by
    have hle : psOrder u hu ≤ 1 :=
      Nat.find_min' (not_forall.mp (mt PowerSeries.ext hu)) (by simpa using h1)
    have hne0 : psOrder u hu ≠ 0 := by
      intro h0'
      exact (h0' ▸ psOrder_spec u hu) h0
    omega
  have hord_eq : psOrder ((b : PowerSeries ℂ) * (b : PowerSeries ℂ) * u)
      (mul_ne_zero (mul_ne_zero hb hb) hu) = psOrder (a * a) (mul_ne_zero ha ha) := by
    congr 1
  rw [psOrder_mul _ _ (mul_ne_zero hb hb) hu, psOrder_mul _ _ hb hb,
    psOrder_mul _ _ ha ha, hord_u] at hord_eq
  omega

noncomputable def psShift (τ : ℂ) : Polynomial ℂ →+* PowerSeries ℂ :=
  (Polynomial.aeval (PowerSeries.C τ + PowerSeries.X : PowerSeries ℂ)).toRingHom

lemma psShift_X (τ : ℂ) : psShift τ Polynomial.X = PowerSeries.C τ + PowerSeries.X := by
  simp [psShift]

lemma psShift_C (τ c : ℂ) : psShift τ (Polynomial.C c) = PowerSeries.C c := by
  simp [psShift, PowerSeries.C_eq_algebraMap]

lemma psShift_injective (τ : ℂ) : Function.Injective (psShift τ) := by
  intro p q hpq
  have hcoe : ∀ r : Polynomial ℂ,
      psShift τ r = ((r.comp (X + C τ) : Polynomial ℂ) : PowerSeries ℂ) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, add_comp, ha, hb]
    | monomial k c =>
      simp only [psShift, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial,
        monomial_comp, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_add, Polynomial.coe_X, ← PowerSeries.C_eq_algebraMap]
      rw [add_comm (PowerSeries.X : PowerSeries ℂ)]
  rw [hcoe p, hcoe q] at hpq
  have hcomp : p.comp (X + C τ) = q.comp (X + C τ) := by
    ext k
    have hk := congrArg (PowerSeries.coeff k) hpq
    simpa [Polynomial.coeff_coe] using hk
  have hback := congrArg (fun r => r.comp (X - C τ)) hcomp
  simpa [Polynomial.comp_assoc] using hback

lemma psShift_coeff_zero_one (τ : ℂ) (f : Polynomial ℂ) :
    PowerSeries.coeff 0 (psShift τ f) = f.eval τ ∧
    PowerSeries.coeff 1 (psShift τ f) = (Polynomial.derivative f).eval τ := by
  induction f using Polynomial.induction_on' with
  | add f1 f2 ih1 ih2 =>
    simp [map_add, ih1.1, ih2.1, ih1.2, ih2.2]
  | monomial k c =>
    have hpow : ∀ m : ℕ,
        PowerSeries.coeff 0 ((PowerSeries.C τ + PowerSeries.X) ^ m) = τ ^ m ∧
        PowerSeries.coeff 1 ((PowerSeries.C τ + PowerSeries.X) ^ m) = (m : ℂ) * τ ^ (m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ]
        have h0 : PowerSeries.coeff 0 ((PowerSeries.C τ + PowerSeries.X) ^ m * (PowerSeries.C τ + PowerSeries.X)) =
            τ ^ (m + 1) := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_add,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ihm.1]
          simp [pow_succ]
        have h1 : PowerSeries.coeff 1 ((PowerSeries.C τ + PowerSeries.X) ^ m * (PowerSeries.C τ + PowerSeries.X)) =
            ((m + 1 : ℕ) : ℂ) * τ ^ m := by
          rw [PowerSeries.coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
          simp only [Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, and_false,
            not_false_eq_true, Finset.sum_singleton, ihm.1, ihm.2, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_X, one_ne_zero, ↓reduceIte, zero_add, add_zero, mul_one]
          cases m with
          | zero => simp
          | succ m' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
        exact ⟨h0, h1⟩
    constructor
    · simp only [psShift, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial, eval_monomial,
        ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C_mul, (hpow k).1]
    · simp only [psShift, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial,
        derivative_monomial, eval_monomial, ← PowerSeries.C_eq_algebraMap,
        PowerSeries.coeff_C_mul, (hpow k).2]
      ring

noncomputable def fracShift (τ : ℂ) : F →+* FractionRing (PowerSeries ℂ) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ))
    (g := (algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))).comp (psShift τ))
    (fun y => by
      have hy : (y : Polynomial ℂ) ≠ 0 := nonZeroDivisors.ne_zero y.2
      have hne : psShift τ y ≠ 0 := fun h0 => hy (psShift_injective τ (by rw [h0, map_zero]))
      have hne2 : (algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (psShift τ y)) ≠ 0 := by
        intro h0
        exact hne (IsFractionRing.injective (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
          (by rw [h0, map_zero]))
      exact isUnit_iff_ne_zero.mpr hne2)

lemma fracShift_algebraMap (τ : ℂ) (p : Polynomial ℂ) :
    fracShift τ (algebraMap (Polynomial ℂ) F p) =
      algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (psShift τ p) := by
  simp [fracShift]

lemma ps_eval_add_C_mul_X_pow (g : (PowerSeries ℂ)[X]) (p : PowerSeries ℂ) (d : ℂ) (m : ℕ)
    (hm : 1 ≤ m) :
    (∀ j < m, PowerSeries.coeff j (g.eval (p + PowerSeries.C d * PowerSeries.X ^ m)) =
      PowerSeries.coeff j (g.eval p)) ∧
    PowerSeries.coeff m (g.eval (p + PowerSeries.C d * PowerSeries.X ^ m)) =
      PowerSeries.coeff m (g.eval p) +
        d * (Polynomial.derivative (g.map PowerSeries.constantCoeff)).eval
          (PowerSeries.constantCoeff p) := by
  set δ : PowerSeries ℂ := PowerSeries.C d * PowerSeries.X ^ m
  have hδ_lt : ∀ j < m, PowerSeries.coeff j δ = 0 := by
    intro j hj
    simp [δ, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hj.ne]
  have hδ_m : PowerSeries.coeff m δ = d := by
    simp [δ, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have hmul_δ : ∀ (q : PowerSeries ℂ),
      (∀ j < m, PowerSeries.coeff j (q * δ) = 0) ∧
      PowerSeries.coeff m (q * δ) = PowerSeries.constantCoeff q * d := by
    intro q
    constructor
    · intro j hj
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hle : ab.2 ≤ j := by
        have := Finset.mem_antidiagonal.mp hab; omega
      rw [hδ_lt ab.2 (lt_of_le_of_lt hle hj), mul_zero]
    · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, m)]
      · simp [hδ_m]
      · intro ab hab hne
        have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
        by_cases h2 : ab.2 = m
        · exfalso; apply hne; ext <;> omega
        · rw [hδ_lt ab.2 (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hmul_zero : ∀ (r s : PowerSeries ℂ),
      (∀ j < m, PowerSeries.coeff j r = 0) → (∀ j < m, PowerSeries.coeff j s = 0) →
      ∀ j ≤ m, PowerSeries.coeff j (r * s) = 0 := by
    intro r s hr hs j hj
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < m
    · rw [hr ab.1 h1, zero_mul]
    · have h2 : ab.2 < m := by omega
      rw [hs ab.2 h2, mul_zero]
  have hpow_step : ∀ k : ℕ,
      (∀ j < m, PowerSeries.coeff j ((p + δ) ^ k) = PowerSeries.coeff j (p ^ k)) ∧
      PowerSeries.coeff m ((p + δ) ^ k) =
        PowerSeries.coeff m (p ^ k) +
          (k : ℂ) * (PowerSeries.constantCoeff p) ^ (k - 1) * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨ih_lt, ih_m⟩
      set Δ : PowerSeries ℂ := (p + δ) ^ k - p ^ k
      have hΔ_lt : ∀ j < m, PowerSeries.coeff j Δ = 0 := fun j hj => by
        simp [Δ, ih_lt j hj]
      have hΔ_m : PowerSeries.coeff m Δ = (k : ℂ) * (PowerSeries.constantCoeff p) ^ (k - 1) * d := by
        simp [Δ, ih_m]
      have hid : (p + δ) ^ (k + 1) = p ^ (k + 1) + p ^ k * δ + Δ * p + Δ * δ := by
        simp only [Δ, pow_succ]; ring
      have hΔp : (∀ j < m, PowerSeries.coeff j (Δ * p) = 0) ∧
          PowerSeries.coeff m (Δ * p) = PowerSeries.coeff m Δ * PowerSeries.constantCoeff p := by
        constructor
        · intro j hj
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have hsum := Finset.mem_antidiagonal.mp hab
          rw [hΔ_lt ab.1 (by omega), zero_mul]
        · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
          · simp
          · intro ab hab hne
            have hsum := Finset.mem_antidiagonal.mp hab
            by_cases h1 : ab.1 = m
            · exfalso; apply hne; ext <;> omega
            · rw [hΔ_lt ab.1 (by omega), zero_mul]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
      constructor
      · intro j hj
        rw [hid]
        simp only [map_add, (hmul_δ (p ^ k)).1 j hj, hΔp.1 j hj,
          hmul_zero Δ δ hΔ_lt hδ_lt j (le_of_lt hj), add_zero]
      · rw [hid]
        simp only [map_add, (hmul_δ (p ^ k)).2, hΔp.2, hΔ_m,
          hmul_zero Δ δ hΔ_lt hδ_lt m le_rfl, add_zero, map_pow]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring
  induction g using Polynomial.induction_on' with
  | add g1 g2 ih1 ih2 =>
    constructor
    · intro j hj; simp [eval_add, ih1.1 j hj, ih2.1 j hj]
    · simp only [eval_add, map_add, Polynomial.map_add, ih1.2, ih2.2]
      ring
  | monomial k c =>
    rcases hpow_step k with ⟨h_lt, h_m⟩
    set Δ : PowerSeries ℂ := (p + δ) ^ k - p ^ k
    have hΔ_lt : ∀ j < m, PowerSeries.coeff j Δ = 0 := fun j hj => by simp [Δ, h_lt j hj]
    have hΔ_m : PowerSeries.coeff m Δ = (k : ℂ) * (PowerSeries.constantCoeff p) ^ (k - 1) * d := by
      simp [Δ, h_m]
    have hcΔ : (∀ j < m, PowerSeries.coeff j (c * Δ) = 0) ∧
        PowerSeries.coeff m (c * Δ) = PowerSeries.constantCoeff c * PowerSeries.coeff m Δ := by
      constructor
      · intro j hj
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        rw [hΔ_lt ab.2 (by omega), mul_zero]
      · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, m)]
        · simp
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases h2 : ab.2 = m
          · exfalso; apply hne; ext <;> omega
          · rw [hΔ_lt ab.2 (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    have hid : c * (p + δ) ^ k = c * p ^ k + c * Δ := by simp only [Δ]; ring
    constructor
    · intro j hj
      simp only [eval_monomial, hid, map_add, hcΔ.1 j hj, add_zero]
    · simp only [eval_monomial, hid, map_add, hcΔ.2, hΔ_m, map_monomial, derivative_monomial]
      ring

lemma ps_eval_congr_le (g : (PowerSeries ℂ)[X]) (p q : PowerSeries ℂ) (k : ℕ)
    (h : ∀ j ≤ k, PowerSeries.coeff j p = PowerSeries.coeff j q) :
    ∀ j ≤ k, PowerSeries.coeff j (g.eval p) = PowerSeries.coeff j (g.eval q) := by
  have hmul : ∀ (r1 r2 s1 s2 : PowerSeries ℂ),
      (∀ j ≤ k, PowerSeries.coeff j r1 = PowerSeries.coeff j r2) →
      (∀ j ≤ k, PowerSeries.coeff j s1 = PowerSeries.coeff j s2) →
      ∀ j ≤ k, PowerSeries.coeff j (r1 * s1) = PowerSeries.coeff j (r2 * s2) := by
    intro r1 r2 s1 s2 hr hs j hj
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [hr ab.1 (by omega), hs ab.2 (by omega)]
  have hpow : ∀ m : ℕ, ∀ j ≤ k, PowerSeries.coeff j (p ^ m) = PowerSeries.coeff j (q ^ m) := by
    intro m
    induction m with
    | zero => intro j _; rfl
    | succ m ihm =>
      intro j hj
      rw [pow_succ, pow_succ]
      exact hmul (p ^ m) (q ^ m) p q ihm h j hj
  induction g using Polynomial.induction_on' with
  | add g1 g2 ih1 ih2 =>
    intro j hj; simp [eval_add, ih1 j hj, ih2 j hj]
  | monomial m c =>
    intro j hj
    simp only [eval_monomial]
    exact hmul c c (p ^ m) (q ^ m) (fun _ _ => rfl) (hpow m) j hj

lemma ps_constantCoeff_eval (g : (PowerSeries ℂ)[X]) (a : PowerSeries ℂ) :
    PowerSeries.constantCoeff (g.eval a) =
      (g.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
  induction g using Polynomial.induction_on' with
  | add g1 g2 ih1 ih2 =>
    rw [eval_add, Polynomial.map_add, eval_add, map_add, ih1, ih2]
  | monomial k c =>
    rw [eval_monomial, Polynomial.map_monomial, eval_monomial, map_mul, map_pow]

theorem hensel_lift (g : (PowerSeries ℂ)[X]) (a₀ : ℂ)
    (hroot : (g.map PowerSeries.constantCoeff).eval a₀ = 0)
    (hderiv : (Polynomial.derivative (g.map PowerSeries.constantCoeff)).eval a₀ ≠ 0) :
    ∃ a : PowerSeries ℂ, PowerSeries.constantCoeff a = a₀ ∧ g.eval a = 0 := by
  set D : ℂ := (Polynomial.derivative (g.map PowerSeries.constantCoeff)).eval a₀
  let approx : ℕ → PowerSeries ℂ := Nat.rec (PowerSeries.C a₀) fun k prev =>
    prev + PowerSeries.C (-(PowerSeries.coeff (k + 1) (g.eval prev)) / D) *
      PowerSeries.X ^ (k + 1)
  have hconst : ∀ k, PowerSeries.constantCoeff (approx k) = a₀ := by
    intro k
    induction k with
    | zero => simp [approx]
    | succ k ih =>
      simp only [approx, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero, ih]
  have hvanish : ∀ k, ∀ j ≤ k, PowerSeries.coeff j (g.eval (approx k)) = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ps_constantCoeff_eval]
      simpa [approx] using hroot
    | succ k ih =>
      intro j hj
      have hpert := ps_eval_add_C_mul_X_pow g (approx k)
        (-(PowerSeries.coeff (k + 1) (g.eval (approx k))) / D) (k + 1) (by omega)
      by_cases hjk : j < k + 1
      · rw [show approx (k + 1) = _ from rfl, hpert.1 j hjk]
        exact ih j (by omega)
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        rw [show approx (k + 1) = _ from rfl, hpert.2, hconst k]
        change PowerSeries.coeff (k + 1) (g.eval (approx k)) +
          (-(PowerSeries.coeff (k + 1) (g.eval (approx k))) / D) * D = 0
        rw [div_mul_cancel₀ _ hderiv]
        ring
  have hstab : ∀ k m, k ≤ m → ∀ j ≤ k,
      PowerSeries.coeff j (approx m) = PowerSeries.coeff j (approx k) := by
    intro k m hkm
    induction hkm with
    | refl => intro j _; rfl
    | @step m hkm ih =>
      intro j hj
      have hlt : j < m + 1 := Nat.lt_succ_of_le (le_trans hj hkm)
      have hne : j ≠ m + 1 := ne_of_lt hlt
      have hstep : PowerSeries.coeff j (approx (m + 1)) = PowerSeries.coeff j (approx m) := by
        change PowerSeries.coeff j (approx m + _ * PowerSeries.X ^ (m + 1)) = _
        rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne,
          mul_zero, add_zero]
      rw [hstep, ih j hj]
  let a : PowerSeries ℂ := PowerSeries.mk fun k => PowerSeries.coeff k (approx k)
  refine ⟨a, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [a, approx]
  · ext k
    rw [map_zero]
    have hcongr : ∀ j ≤ k, PowerSeries.coeff j a = PowerSeries.coeff j (approx k) := by
      intro j hj
      simp only [a, PowerSeries.coeff_mk]
      exact (hstab j k hj j le_rfl).symm
    rw [ps_eval_congr_le g a (approx k) k hcongr k le_rfl]
    exact hvanish k k le_rfl

/-! ### Section 3: Splitting Field Tower `L n ⊆ Ω` and Kummer Degree `2 ^ (2 ^ n)` -/

abbrev Ω : Type := AlgebraicClosure F

noncomputable def L (n : ℕ) : IntermediateField F Ω :=
  IntermediateField.adjoin F ((PF n).rootSet Ω)

lemma PF_splits_Ω (n : ℕ) : ((PF n).map (algebraMap F Ω)).Splits :=
  IsAlgClosed.splits _

instance L_isSplittingField (n : ℕ) : (PF n).IsSplittingField F (L n) := by
  unfold L
  exact IntermediateField.adjoin_rootSet_isSplittingField (PF_splits_Ω n)

instance L_finiteDimensional (n : ℕ) : FiniteDimensional F (L n) :=
  Polynomial.IsSplittingField.finiteDimensional (L n) (PF n)

instance L_isGalois (n : ℕ) : IsGalois F (L n) :=
  IsGalois.of_separable_splitting_field (PF_separable n)

/-- Helper: `aeval` on an `IntermediateField` element vanishes iff it vanishes in `Ω`. -/
lemma aeval_mem_eq_zero {K₀ : Type*} [Field K₀] [Algebra K₀ Ω] (M : IntermediateField K₀ Ω)
    (p : K₀[X]) (x : M) : aeval x p = 0 ↔ aeval (x : Ω) p = 0 := by
  constructor
  · intro h
    have h1 := congrArg M.val h
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
    exact h1
  · intro h
    apply Subtype.ext
    change M.val (aeval x p) = M.val 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact h

/-- Helper: an `AlgEquiv` preserves roots of `p`. -/
lemma aeval_algEquiv_eq_zero {K₀ E : Type*} [Field K₀] [Field E] [Algebra K₀ E]
    (σ : E ≃ₐ[K₀] E) (p : K₀[X]) {x : E} (hx : aeval x p = 0) : aeval (σ x) p = 0 := by
  rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hx, map_zero]

lemma L_mono_step (n : ℕ) : L n ≤ L (n + 1) := by
  unfold L
  rw [IntermediateField.adjoin_le_iff]
  intro α hα
  have hα_root : aeval α (PF n) = 0 := (Polynomial.mem_rootSet.mp hα).2
  obtain ⟨β, hβ_eq⟩ : ∃ β, β ^ 2 + algebraMap F Ω tF = α := by
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (α - algebraMap F Ω tF) two_pos
    exact ⟨β, by rw [hβ]; ring⟩
  have hβ_mem : β ∈ (PF (n + 1)).rootSet Ω := by
    rw [Polynomial.mem_rootSet]
    refine ⟨(PF_monic (n + 1)).ne_zero, ?_⟩
    rw [PF_comp n, Polynomial.aeval_comp]
    simpa [hβ_eq] using hα_root
  have hβ_L : β ∈ IntermediateField.adjoin F ((PF (n + 1)).rootSet Ω) :=
    IntermediateField.subset_adjoin F _ hβ_mem
  have ht_L : algebraMap F Ω tF ∈ IntermediateField.adjoin F ((PF (n + 1)).rootSet Ω) :=
    IntermediateField.algebraMap_mem _ tF
  rw [← hβ_eq]
  exact add_mem (pow_mem hβ_L 2) ht_L

lemma L_mono : Monotone L := monotone_nat_of_le_succ L_mono_step

lemma rootSet_PF_card (n : ℕ) : Nat.card ((PF n).rootSet Ω) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree (PF_separable n) (PF_splits_Ω n),
    PF_natDegree]

lemma adjoin_sqroot_step (M : IntermediateField F Ω) [FiniteDimensional F M] (x : Ω)
    (hx2 : x ^ 2 ∈ M) (hx : x ∉ M) :
    let M' : IntermediateField F Ω := IntermediateField.adjoin F ((M : Set Ω) ∪ {x})
    FiniteDimensional F M' ∧
    Module.finrank F M' = 2 * Module.finrank F M ∧
    (∀ y ∈ M', ∃ u ∈ M, ∃ v ∈ M, y = u + v * x) := by
  intro M'
  let S : Set Ω := {y | ∃ u ∈ M, ∃ v ∈ M, y = u + v * x}
  have hM_le_S : (M : Set Ω) ⊆ S := fun u hu => ⟨u, hu, 0, zero_mem M, by simp⟩
  have hx_S : x ∈ S := ⟨0, zero_mem M, 1, one_mem M, by simp⟩
  have hS_inv : ∀ y ∈ S, y⁻¹ ∈ S := by
    rintro y ⟨u, hu, v, hv, rfl⟩
    by_cases hy0 : u + v * x = 0
    · rw [hy0, inv_zero]; exact ⟨0, zero_mem M, 0, zero_mem M, by simp⟩
    · set d : Ω := u ^ 2 - v ^ 2 * x ^ 2
      have hdM : d ∈ M := sub_mem (pow_mem hu 2) (mul_mem (pow_mem hv 2) hx2)
      have hd0 : d ≠ 0 := by
        intro h0
        have hfac : (u + v * x) * (u - v * x) = 0 := by
          calc (u + v * x) * (u - v * x) = u ^ 2 - v ^ 2 * x ^ 2 := by ring
            _ = 0 := h0
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact hy0 h1
        · by_cases hv0 : v = 0
          · rw [hv0, zero_mul, sub_zero] at h2; exact hy0 (by simp [h2, hv0])
          · apply hx
            have hxeq : x = u * v⁻¹ := by
              have : v * x = u := (sub_eq_zero.mp h2).symm
              rw [← this]; field_simp [hv0]
            rw [hxeq]; exact mul_mem hu (inv_mem hv)
      refine ⟨u * d⁻¹, mul_mem hu (inv_mem hdM), -(v * d⁻¹), neg_mem (mul_mem hv (inv_mem hdM)), ?_⟩
      apply mul_left_cancel₀ hy0
      rw [mul_inv_cancel₀ hy0]
      have : (u + v * x) * (u * d⁻¹ + -(v * d⁻¹) * x) = d * d⁻¹ := by
        simp only [d]; ring
      rw [this, mul_inv_cancel₀ hd0]
  let KS : IntermediateField F Ω :=
    { carrier := S
      add_mem' := by
        rintro _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
        exact ⟨u1 + u2, add_mem hu1 hu2, v1 + v2, add_mem hv1 hv2, by ring⟩
      zero_mem' := ⟨0, zero_mem M, 0, zero_mem M, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
        exact ⟨u1 * u2 + v1 * v2 * x ^ 2,
          add_mem (mul_mem hu1 hu2) (mul_mem (mul_mem hv1 hv2) hx2),
          u1 * v2 + v1 * u2,
          add_mem (mul_mem hu1 hv2) (mul_mem hv1 hu2), by ring⟩
      one_mem' := ⟨1, one_mem M, 0, zero_mem M, by simp⟩
      inv_mem' := hS_inv
      algebraMap_mem' := fun c => hM_le_S (IntermediateField.algebraMap_mem M c) }
  have hM'_eq : M' = KS := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro y (hyM | rfl)
      · exact hM_le_S hyM
      · exact hx_S
    · rintro y ⟨u, hu, v, hv, rfl⟩
      have hu' : u ∈ M' := IntermediateField.subset_adjoin F _ (Or.inl hu)
      have hv' : v ∈ M' := IntermediateField.subset_adjoin F _ (Or.inl hv)
      have hx' : x ∈ M' := IntermediateField.subset_adjoin F _ (Or.inr rfl)
      exact add_mem hu' (mul_mem hv' hx')
  have hrep : ∀ y ∈ M', ∃ u ∈ M, ∃ v ∈ M, y = u + v * x := fun y hy => by
    rw [hM'_eq] at hy; exact hy
  let fLin : (↥M × ↥M) →ₗ[F] ↥M' :=
    { toFun := fun uv => ⟨uv.1.1 + uv.2.1 * x, by
        rw [hM'_eq]; exact ⟨uv.1.1, uv.1.2, uv.2.1, uv.2.2, rfl⟩⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) * x = (a.1.1 + a.2.1 * x) + (b.1.1 + b.2.1 * x)
        ring
      map_smul' := fun c a => by
        apply Subtype.ext
        dsimp only
        rw [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
        simp only [Algebra.smul_def]
        change (algebraMap F Ω c * a.1.1) + (algebraMap F Ω c * a.2.1) * x =
          algebraMap F Ω c * (a.1.1 + a.2.1 * x)
        ring }
  have hf_bij : Function.Bijective fLin := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u1, hu1⟩, ⟨v1, hv1⟩⟩ ⟨⟨u2, hu2⟩, ⟨v2, hv2⟩⟩ h
      have heq : u1 + v1 * x = u2 + v2 * x := congrArg Subtype.val h
      have hv : v1 = v2 := by
        by_contra hne
        have hsub : v1 - v2 ≠ 0 := sub_ne_zero.mpr hne
        apply hx
        have hxeq : x = (u2 - u1) * (v1 - v2)⁻¹ := by
          have : (v1 - v2) * x = u2 - u1 := by linear_combination heq
          rw [← this]; field_simp [hsub]
        rw [hxeq]; exact mul_mem (sub_mem hu2 hu1) (inv_mem (sub_mem hv1 hv2))
      have hu : u1 = u2 := by subst hv; linear_combination heq
      ext <;> simp [hu, hv]
    · rintro ⟨y, hy⟩
      rcases hrep y hy with ⟨u, hu, v, hv, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), by apply Subtype.ext; rfl⟩
  let e : (↥M × ↥M) ≃ₗ[F] ↥M' := LinearEquiv.ofBijective fLin hf_bij
  refine ⟨Module.Finite.equiv e, ?_, hrep⟩
  rw [← e.finrank_eq, Module.finrank_prod]
  ring

private noncomputable def kummerMk (M : IntermediateField F Ω) {m : ℕ} (r : Fin m → Ω) (k : ℕ) :
    IntermediateField F Ω :=
  IntermediateField.adjoin F ((M : Set Ω) ∪ {y | ∃ i : Fin m, i.val < k ∧ r i = y})

lemma kummer_finrank (M : IntermediateField F Ω) [FiniteDimensional F M] {m : ℕ}
    (f : Fin m → Ω) (r : Fin m → Ω)
    (hfM : ∀ i, f i ∈ M) (hr2 : ∀ i, r i ^ 2 = f i)
    (hnsq : ∀ S : Finset (Fin m), S.Nonempty → ¬ ∃ y ∈ M, y ^ 2 = ∏ i ∈ S, f i) :
    Module.finrank F (IntermediateField.adjoin F ((M : Set Ω) ∪ Set.range r)) =
      2 ^ m * Module.finrank F M := by
  have hmain : ∀ k ≤ m,
      FiniteDimensional F (kummerMk M r k) ∧
      Module.finrank F (kummerMk M r k) = 2 ^ k * Module.finrank F M ∧
      (∀ a ∈ M, (∃ y ∈ kummerMk M r k, y ^ 2 = a) →
        ∃ S : Finset (Fin m), (∀ i ∈ S, i.val < k) ∧ ∃ z ∈ M, z ^ 2 = a * ∏ i ∈ S, f i) := by
    intro k hk
    induction k with
    | zero =>
      have hM0 : kummerMk M r 0 = M := by
        apply le_antisymm
        · unfold kummerMk; rw [IntermediateField.adjoin_le_iff]
          rintro y (hy | ⟨i, hi, _⟩)
          · exact hy
          · omega
        · intro y hy; exact IntermediateField.subset_adjoin F _ (Or.inl hy)
      refine ⟨by rw [hM0]; infer_instance, by rw [hM0]; simp,
        fun a _ ⟨y, hy, hy2⟩ => ⟨∅, by simp, y, hM0 ▸ hy, by simpa using hy2⟩⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨ih_fin, ih_deg, ih_sq⟩
      let ik : Fin m := ⟨k, hk⟩
      have hMk_step : kummerMk M r (k + 1) = IntermediateField.adjoin F ((kummerMk M r k : Set Ω) ∪ {r ik}) := by
        apply le_antisymm
        · unfold kummerMk; rw [IntermediateField.adjoin_le_iff]
          rintro y (hyM | ⟨i, hi, rfl⟩)
          · exact IntermediateField.subset_adjoin F _ (Or.inl (IntermediateField.subset_adjoin F _ (Or.inl hyM)))
          · by_cases hik : i.val < k
            · exact IntermediateField.subset_adjoin F _ (Or.inl (IntermediateField.subset_adjoin F _ (Or.inr ⟨i, hik, rfl⟩)))
            · have heq : i = ik := Fin.ext (by show i.val = k; omega)
              rw [heq]; exact IntermediateField.subset_adjoin F _ (Or.inr rfl)
        · rw [IntermediateField.adjoin_le_iff]
          rintro y (hy | rfl)
          · have hsub : kummerMk M r k ≤ kummerMk M r (k + 1) := by
              unfold kummerMk; rw [IntermediateField.adjoin_le_iff]
              rintro z (hz | ⟨i, hi, rfl⟩)
              · exact IntermediateField.subset_adjoin F _ (Or.inl hz)
              · exact IntermediateField.subset_adjoin F _ (Or.inr ⟨i, by omega, rfl⟩)
            exact hsub hy
          · exact IntermediateField.subset_adjoin F _ (Or.inr ⟨ik, Nat.lt_succ_self k, rfl⟩)
      have hrk_not_mem : r ik ∉ kummerMk M r k := by
        intro hmem
        obtain ⟨S, hS_lt, z, hzM, hz2⟩ := ih_sq (f ik) (hfM ik) ⟨r ik, hmem, hr2 ik⟩
        have hik_not : ik ∉ S := fun h => absurd (hS_lt ik h) (lt_irrefl k)
        apply hnsq (insert ik S) (Finset.insert_nonempty ik S)
        refine ⟨z, hzM, ?_⟩
        rw [Finset.prod_insert hik_not]
        exact hz2
      have hrk2_mem : r ik ^ 2 ∈ kummerMk M r k := by
        rw [hr2 ik]; exact IntermediateField.subset_adjoin F _ (Or.inl (hfM ik))
      have : FiniteDimensional F (kummerMk M r k) := ih_fin
      obtain ⟨hfin_step, hdeg_step, hrep⟩ := adjoin_sqroot_step (kummerMk M r k) (r ik) hrk2_mem hrk_not_mem
      refine ⟨hMk_step ▸ hfin_step, ?_, ?_⟩
      · rw [hMk_step, hdeg_step, ih_deg]; ring
      · intro a haM ⟨y, hy, hy2⟩
        rw [hMk_step] at hy
        obtain ⟨u, hu, v, hv, rfl⟩ := hrep y hy
        have hexp : u ^ 2 + v ^ 2 * f ik + (2 * u * v) * r ik = a := by
          calc u ^ 2 + v ^ 2 * f ik + (2 * u * v) * r ik
              = (u + v * r ik) ^ 2 - v ^ 2 * (r ik ^ 2 - f ik) := by ring
            _ = (u + v * r ik) ^ 2 := by rw [hr2 ik, sub_self, mul_zero, sub_zero]
            _ = a := hy2
        have huv0 : 2 * u * v = 0 := by
          by_contra hne
          apply hrk_not_mem
          have hreq : r ik = (a - (u ^ 2 + v ^ 2 * f ik)) * (2 * u * v)⁻¹ := by
            have : (2 * u * v) * r ik = a - (u ^ 2 + v ^ 2 * f ik) := by linear_combination hexp
            rw [← this, mul_comm (2 * u * v) (r ik), mul_assoc, mul_inv_cancel₀ hne, mul_one]
          rw [hreq]
          have ha_Mk : a ∈ kummerMk M r k := IntermediateField.subset_adjoin F _ (Or.inl haM)
          have hfik_Mk : f ik ∈ kummerMk M r k := IntermediateField.subset_adjoin F _ (Or.inl (hfM ik))
          have h2_Mk : (2 : Ω) ∈ kummerMk M r k := by
            rw [show (2 : Ω) = 1 + 1 by norm_num]; exact add_mem (one_mem _) (one_mem _)
          exact mul_mem (sub_mem ha_Mk (add_mem (pow_mem hu 2) (mul_mem (pow_mem hv 2) hfik_Mk)))
            (inv_mem (mul_mem (mul_mem h2_Mk hu) hv))
        have h2ne : (2 : Ω) ≠ 0 := two_ne_zero
        rcases mul_eq_zero.mp huv0 with h2u | hv0
        · have hu0 : u = 0 := (mul_eq_zero.mp h2u).resolve_left h2ne
          have hvf : (v * f ik) ^ 2 = a * f ik := by
            have h1 : v ^ 2 * f ik = a := by simpa [hu0] using hexp
            calc (v * f ik) ^ 2 = (v ^ 2 * f ik) * f ik := by ring
              _ = a * f ik := by rw [h1]
          have hvf_mem : v * f ik ∈ kummerMk M r k :=
            mul_mem hv (IntermediateField.subset_adjoin F _ (Or.inl (hfM ik)))
          obtain ⟨S, hS_lt, z, hzM, hz2⟩ := ih_sq (a * f ik) (mul_mem haM (hfM ik)) ⟨v * f ik, hvf_mem, hvf⟩
          have hik_not : ik ∉ S := fun h => absurd (hS_lt ik h) (lt_irrefl k)
          refine ⟨insert ik S, fun i hi => ?_, z, hzM, ?_⟩
          · rcases Finset.mem_insert.mp hi with rfl | hiS
            · exact Nat.lt_succ_self k
            · exact Nat.lt_succ_of_lt (hS_lt i hiS)
          · rw [Finset.prod_insert hik_not, ← mul_assoc]; exact hz2
        · have hu2 : u ^ 2 = a := by simpa [hv0] using hexp
          obtain ⟨S, hS_lt, z, hzM, hz2⟩ := ih_sq a haM ⟨u, hu, hu2⟩
          exact ⟨S, fun i hi => Nat.lt_succ_of_lt (hS_lt i hi), z, hzM, hz2⟩
  have hMm : kummerMk M r m = IntermediateField.adjoin F ((M : Set Ω) ∪ Set.range r) := by
    unfold kummerMk; congr 1; ext y; simp
  rw [← hMm]
  exact (hmain m le_rfl).2.1

/-- Polynomial `P_n` evaluated at `t = τ` over `ℂ`. -/
noncomputable def PComplex (τ : ℂ) : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => (PComplex τ n) ^ 2 + C τ

lemma PComplex_map_PInt (τ : ℂ) (n : ℕ) :
    (PInt n).map (Polynomial.evalRingHom τ) = PComplex τ n := by
  induction n with
  | zero => simp [PInt, PComplex]
  | succ n ih => simp [PInt, PComplex, ih]

lemma PComplex_eval_zero (τ : ℂ) (n : ℕ) :
    (PComplex τ n).eval 0 = ((cPoly n).map (Int.castRingHom ℂ)).eval τ := by
  induction n with
  | zero => simp [PComplex, cPoly]
  | succ n ih => simp [PComplex, cPoly, ih]

lemma PComplex_deriv (τ : ℂ) (n : ℕ) :
    Polynomial.derivative (PComplex τ n) =
      C ((2 : ℂ) ^ n) * ∏ k ∈ Finset.range n, PComplex τ k := by
  induction n with
  | zero => simp [PComplex]
  | succ n ih =>
    rw [PComplex, derivative_add, derivative_pow, derivative_C, add_zero, ih, Finset.prod_range_succ]
    simp only [Nat.cast_ofNat, pow_succ, map_mul]
    ring

lemma PComplex_deriv_ne_zero_of_good_tau (n : ℕ) (τ : ℂ)
    (hgood : ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ ((cPoly k).map (Int.castRingHom ℂ)).IsRoot τ)
    (a₀ : ℂ) (hroot : (PComplex τ n).eval a₀ = 0) :
    (Polynomial.derivative (PComplex τ n)).eval a₀ ≠ 0 := by
  rw [PComplex_deriv, eval_mul, eval_C, Polynomial.eval_prod]
  refine mul_ne_zero (pow_ne_zero n two_ne_zero) ?_
  rw [Finset.prod_ne_zero_iff]
  intro k hk hzero
  have hkn : k < n := Finset.mem_range.mp hk
  have hiter : ∀ m : ℕ, (PComplex τ (k + m)).eval a₀ = (PComplex τ m).eval ((PComplex τ k).eval a₀) := by
    intro m
    induction m with
    | zero => simp [PComplex]
    | succ m ihm =>
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      simp only [PComplex, eval_add, eval_pow, eval_C, ihm]
  have h1 : (PComplex τ (n - k)).eval 0 = 0 := by
    have h2 := hiter (n - k)
    rw [hzero, show k + (n - k) = n by omega, hroot] at h2
    exact h2.symm
  rw [PComplex_eval_zero] at h1
  exact hgood (n - k) (by omega) (by omega) h1

/-- Transitivity of `L n ≃ₐ[F] L n` on roots of irreducible `PF n` (`n ≥ 1`). -/
lemma exists_algEquiv_root_to_root (n : ℕ) (hn : 1 ≤ n) (α β : L n)
    (hα : aeval (α : Ω) (PF n) = 0) (hβ : aeval (β : Ω) (PF n) = 0) :
    ∃ σ : L n ≃ₐ[F] L n, σ α = β := by
  have hirr : Irreducible (PF n) := PF_irreducible n hn
  have hmon : (PF n).Monic := PF_monic n
  have hα_L : aeval α (PF n) = 0 := (aeval_mem_eq_zero (L n) (PF n) α).mpr hα
  have hβ_L : aeval β (PF n) = 0 := (aeval_mem_eq_zero (L n) (PF n) β).mpr hβ
  have hintα : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hintβ : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  let pbα := IntermediateField.adjoin.powerBasis hintα
  let pbβ := IntermediateField.adjoin.powerBasis hintβ
  have hgenα : (pbα.gen : L n) = α := by simp [pbα, IntermediateField.adjoin.powerBasis_gen]
  have hgenβ : (pbβ.gen : L n) = β := by simp [pbβ, IntermediateField.adjoin.powerBasis_gen]
  have hpbα_root : aeval pbα.gen (PF n) = 0 := by
    apply Subtype.ext
    change (IntermediateField.adjoin F ({α} : Set (L n))).val (aeval pbα.gen (PF n)) =
      (IntermediateField.adjoin F ({α} : Set (L n))).val 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    change aeval (pbα.gen : L n) (PF n) = 0
    rw [hgenα]; exact hα_L
  have hpbβ_root : aeval pbβ.gen (PF n) = 0 := by
    apply Subtype.ext
    change (IntermediateField.adjoin F ({β} : Set (L n))).val (aeval pbβ.gen (PF n)) =
      (IntermediateField.adjoin F ({β} : Set (L n))).val 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    change aeval (pbβ.gen : L n) (PF n) = 0
    rw [hgenβ]; exact hβ_L
  have hpb_min : minpoly F pbα.gen = minpoly F pbβ.gen := by
    rw [(minpoly.eq_of_irreducible_of_monic hirr hpbα_root hmon).symm,
      (minpoly.eq_of_irreducible_of_monic hirr hpbβ_root hmon).symm]
  let eSub : IntermediateField.adjoin F ({α} : Set (L n)) ≃ₐ[F]
      IntermediateField.adjoin F ({β} : Set (L n)) :=
    pbα.equivOfMinpoly pbβ hpb_min
  have heSub_gen : (eSub ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : L n) = β := by
    have h := pbα.equivOfMinpoly_gen pbβ hpb_min
    have h1 : (eSub pbα.gen : L n) = (pbβ.gen : L n) := congrArg Subtype.val h
    have h2 : pbα.gen = ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ := Subtype.ext hgenα
    rw [h2, hgenβ] at h1
    exact h1
  let σ : L n ≃ₐ[F] L n := eSub.liftNormal (L n)
  refine ⟨σ, ?_⟩
  have hcomm := eSub.liftNormal_commutes (L n) ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
  simpa [σ, heSub_gen] using hcomm

/-- For any nonempty subset `S` of roots of `PF n`, `∏_{α ∈ S} (α - tF)` is not a square in `L n`. -/
lemma prod_sub_tF_not_isSquare (n : ℕ) (S : Finset Ω) (hS_ne : S.Nonempty)
    (hS_sub : (S : Set Ω) ⊆ (PF n).rootSet Ω) :
    ¬ ∃ y ∈ L n, y ^ 2 = ∏ α ∈ S, (α - algebraMap F Ω tF) := by
  classical
  cases n with
  | zero =>
    have hS0 : S = {0} := by
      ext α
      constructor
      · intro hα
        have hr := hS_sub hα
        rw [Polynomial.mem_rootSet, PF_zero] at hr
        simpa using hr.2
      · intro hα
        obtain ⟨β, hβ⟩ := hS_ne
        have hr := hS_sub hβ
        rw [Polynomial.mem_rootSet, PF_zero] at hr
        have hβ0 : β = 0 := by simpa using hr.2
        have hα0 : α = 0 := Finset.mem_singleton.mp hα
        rw [hα0, ← hβ0]; exact hβ
    rintro ⟨y, hyL, hy2⟩
    have hL0 : L 0 = ⊥ := by
      apply le_antisymm
      · unfold L; rw [IntermediateField.adjoin_le_iff]
        intro x hx; rw [Polynomial.mem_rootSet, PF_zero] at hx
        have : x = 0 := by simpa using hx.2
        rw [this]; exact zero_mem _
      · exact bot_le
    rw [hL0, IntermediateField.mem_bot] at hyL
    rcases hyL with ⟨yF, rfl⟩
    rw [hS0, Finset.prod_singleton, zero_sub] at hy2
    have hF2 : yF ^ 2 = -tF := by
      apply (algebraMap F Ω).injective
      simpa using hy2
    have hsq : IsSquare (algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (-PowerSeries.X)) := by
      refine ⟨fracShift 0 yF, ?_⟩
      have h1 : fracShift 0 (-tF) = fracShift 0 (yF * yF) := by rw [← sq, hF2]
      rw [map_mul, map_neg] at h1
      rw [← h1, tF, fracShift_algebraMap, psShift_X]
      simp
    exact not_isSquare_of_coeff_zero_one (-PowerSeries.X) (by simp) (by simp) hsq
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    obtain ⟨τ, hτ_root, hτ_good⟩ := exists_good_tau n
    let g : (PowerSeries ℂ)[X] := (PInt n).map (psShift τ)
    have hg_monic : g.Monic := (PInt_monic n).map _
    have hg_const : g.map PowerSeries.constantCoeff = PComplex τ n := by
      rw [← PComplex_map_PInt τ n, Polynomial.map_map]
      congr 1
      ext
      · simp [psShift_C]
      · simp [psShift_X]
    have hg0_monic : (PComplex τ n).Monic := by
      rw [← hg_const]; exact hg_monic.map _
    have hg0_deg : (PComplex τ n).natDegree = 2 ^ n := by
      rw [← hg_const, hg_monic.natDegree_map _, (PInt_monic n).natDegree_map _, PInt_natDegree n]
    have hg0_sep : (PComplex τ n).Separable :=
      (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun a => by
        simpa [or_iff_not_imp_left] using PComplex_deriv_ne_zero_of_good_tau n τ hτ_good a
    have hlifts : ∀ a₀ ∈ (PComplex τ n).roots.toFinset,
        ∃ a : PowerSeries ℂ, PowerSeries.constantCoeff a = a₀ ∧ g.eval a = 0 := by
      intro a₀ ha₀
      have hroot : (PComplex τ n).eval a₀ = 0 :=
        (Polynomial.mem_roots hg0_monic.ne_zero).mp (Multiset.mem_toFinset.mp ha₀)
      have hderiv := PComplex_deriv_ne_zero_of_good_tau n τ hτ_good a₀ hroot
      exact hensel_lift g a₀ (hg_const.symm ▸ hroot) (hg_const.symm ▸ hderiv)
    let liftMap : ℂ → PowerSeries ℂ := fun a₀ =>
      if h : a₀ ∈ (PComplex τ n).roots.toFinset then (hlifts a₀ h).choose else 0
    have hlift_const : ∀ a₀ ∈ (PComplex τ n).roots.toFinset, PowerSeries.constantCoeff (liftMap a₀) = a₀ := by
      intro a₀ ha₀; simp only [liftMap, dif_pos ha₀]; exact (hlifts a₀ ha₀).choose_spec.1
    have hlift_root : ∀ a₀ ∈ (PComplex τ n).roots.toFinset, g.eval (liftMap a₀) = 0 := by
      intro a₀ ha₀; simp only [liftMap, dif_pos ha₀]; exact (hlifts a₀ ha₀).choose_spec.2
    let Kps := FractionRing (PowerSeries ℂ)
    let j : PowerSeries ℂ →+* Kps := algebraMap (PowerSeries ℂ) Kps
    have hj_inj : Function.Injective j := IsFractionRing.injective (PowerSeries ℂ) Kps
    let : Algebra F Kps := (fracShift τ).toAlgebra
    have hPF_map : (PF n).map (algebraMap F Kps) = g.map j := by
      change (PF n).map (fracShift τ) = g.map j
      rw [PF, Polynomial.map_map, Polynomial.map_map]
      congr 1; apply RingHom.ext; intro p
      exact fracShift_algebraMap τ p
    let psRoots : Finset (PowerSeries ℂ) := (PComplex τ n).roots.toFinset.image liftMap
    have hpsRoots_card : psRoots.card = 2 ^ n := by
      rw [Finset.card_image_of_injOn]
      · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hg0_sep),
          ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), hg0_deg]
      · intro a₁ ha₁ a₂ ha₂ heq
        have := congrArg PowerSeries.constantCoeff heq
        rwa [hlift_const a₁ ha₁, hlift_const a₂ ha₂] at this
    have hgK_prod : g.map j = ∏ r ∈ psRoots, (X - C (j r)) := by
      have hdvd : (∏ r ∈ psRoots, (X - C (j r))) ∣ g.map j := by
        apply Finset.prod_dvd_of_coprime
        · intro r₁ _ r₂ _ hne
          have hsub : IsUnit (j r₁ - j r₂) :=
            isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hj_inj.ne hne))
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub hsub
        · intro r hr
          obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hr
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
          have hev := Polynomial.hom_eval₂ g (RingHom.id (PowerSeries ℂ)) j (liftMap a₀)
          simp only [RingHom.comp_id, Polynomial.eval₂_id] at hev
          rw [← hev, hlift_root a₀ ha₀, map_zero]
      rcases hdvd with ⟨q, hq⟩
      have hprod_monic : (∏ r ∈ psRoots, (X - C (j r))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (j r)
      have hprod_deg : (∏ r ∈ psRoots, (X - C (j r))).natDegree = 2 ^ n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (j r)]
        simp [hpsRoots_card]
      have hgK_monic : (g.map j).Monic := hg_monic.map j
      have hgK_deg : (g.map j).natDegree = 2 ^ n := by
        rw [hg_monic.natDegree_map j, (PInt_monic n).natDegree_map _, PInt_natDegree n]
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq; exact hgK_monic.ne_zero hq
      have hq_deg : q.natDegree = 0 := by
        have h1 := Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne
        rw [← hq, hgK_deg, hprod_deg] at h1
        omega
      have hq_lc : q.leadingCoeff = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hq
        rw [hgK_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at h1
        exact h1.symm
      have hq_one : q = 1 := by
        rw [eq_C_of_natDegree_eq_zero hq_deg]
        have hc0 : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
        rw [hc0, C_1]
      rw [hq, hq_one, mul_one]
    have hg_prod : g = ∏ r ∈ psRoots, (X - C r) := by
      apply Polynomial.map_injective j hj_inj
      rw [hgK_prod, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun r _ => by simp
    have hPF_splits_Kps : ((PF n).map (algebraMap F Kps)).Splits := by
      rw [hPF_map, hgK_prod]
      exact Polynomial.Splits.prod fun r _ => Polynomial.Splits.X_sub_C (j r)
    let ι : L n →ₐ[F] Kps := Polynomial.IsSplittingField.lift (L n) (PF n) hPF_splits_Kps
    have hι_root : ∀ α : L n, aeval (α : Ω) (PF n) = 0 → ∃ r ∈ psRoots, ι α = j r := by
      intro α hα
      have hα_L : aeval α (PF n) = 0 := (aeval_mem_eq_zero (L n) (PF n) α).mpr hα
      have heval : (g.map j).eval (ι α) = 0 := by
        rw [← hPF_map, Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
          hα_L, map_zero]
      rw [hgK_prod, Polynomial.eval_prod] at heval
      obtain ⟨r, hr, hr0⟩ := Finset.prod_eq_zero_iff.mp heval
      exact ⟨r, hr, sub_eq_zero.mp (by simpa using hr0)⟩
    set u : PowerSeries ℂ := PowerSeries.C τ + PowerSeries.X
    set cC : ℂ[X] := (cPoly (n + 1)).map (Int.castRingHom ℂ)
    have hg_eval_u : ∏ r ∈ psRoots, (r - u) = psShift τ cC := by
      have h1 : g.eval u = psShift τ cC := by
        have hev := Polynomial.hom_eval₂ (PInt n) (RingHom.id (Polynomial ℂ)) (psShift τ) (Polynomial.X : Polynomial ℂ)
        simp only [RingHom.comp_id, Polynomial.eval₂_id] at hev
        have hgu : g.eval u = eval₂ (psShift τ) (psShift τ Polynomial.X) (PInt n) := by
          simp only [g, u, ← psShift_X τ, Polynomial.eval_map]
        rw [hgu, ← hev, PInt_eval_X n]
      have h2 : g.eval u = ∏ r ∈ psRoots, (u - r) := by
        rw [hg_prod, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun r _ => by simp
      have h3 : ∏ r ∈ psRoots, (r - u) = (-1 : PowerSeries ℂ) ^ psRoots.card * ∏ r ∈ psRoots, (u - r) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => by ring
      have heven : Even psRoots.card := by
        rw [hpsRoots_card, show n = m + 1 from rfl, pow_succ']
        exact even_two_mul _
      rw [h3, heven.neg_one_pow, one_mul, ← h2, h1]
    have hcC_0 : PowerSeries.coeff 0 (psShift τ cC) = 0 := by
      rw [(psShift_coeff_zero_one τ cC).1]; exact hτ_root
    have hcC_1 : PowerSeries.coeff 1 (psShift τ cC) ≠ 0 := by
      rw [(psShift_coeff_zero_one τ cC).2]
      have hcop : IsCoprime cC (Polynomial.derivative cC) := cPoly_separable_C n
      rcases hcop with ⟨a, b, hab⟩
      intro h0
      have hev := congrArg (Polynomial.eval τ) hab
      simp only [eval_add, eval_mul, eval_one, show cC.eval τ = 0 from hτ_root, h0, mul_zero,
        add_zero] at hev
      exact zero_ne_one hev
    have hcoeff0_prod : ∀ (T : Finset (PowerSeries ℂ)) (F_fn : PowerSeries ℂ → PowerSeries ℂ),
        PowerSeries.coeff 0 (∏ r ∈ T, F_fn r) = ∏ r ∈ T, PowerSeries.coeff 0 (F_fn r) := by
      intro T F_fn
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
    let Z : Finset (PowerSeries ℂ) := psRoots.filter fun r => PowerSeries.coeff 0 (r - u) = 0
    have hZ_nonempty : Z.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hne : PowerSeries.coeff 0 (∏ r ∈ psRoots, (r - u)) ≠ 0 := by
        rw [hcoeff0_prod, Finset.prod_ne_zero_iff]
        intro r hr h0
        have : r ∈ Z := Finset.mem_filter.mpr ⟨hr, h0⟩
        rw [hE] at this; exact Finset.notMem_empty r this
      rw [hg_eval_u] at hne
      exact hne hcC_0
    obtain ⟨r₀, hr₀Z⟩ := hZ_nonempty
    have hr₀_mem : r₀ ∈ psRoots := (Finset.mem_filter.mp hr₀Z).1
    have hr₀_c0 : PowerSeries.coeff 0 (r₀ - u) = 0 := (Finset.mem_filter.mp hr₀Z).2
    have hsplit : ∏ r ∈ psRoots, (r - u) = (r₀ - u) * ∏ r ∈ psRoots.erase r₀, (r - u) :=
      (Finset.mul_prod_erase psRoots (fun r => r - u) hr₀_mem).symm
    have hc1_split : PowerSeries.coeff 1 (∏ r ∈ psRoots, (r - u)) =
        PowerSeries.coeff 1 (r₀ - u) * PowerSeries.coeff 0 (∏ r ∈ psRoots.erase r₀, (r - u)) := by
      rw [hsplit, PowerSeries.coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
      rw [Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), hr₀_c0, zero_mul, zero_add]
    rw [hg_eval_u] at hc1_split
    have hr₀_c1 : PowerSeries.coeff 1 (r₀ - u) ≠ 0 := fun h0 => hcC_1 (by rw [hc1_split, h0, zero_mul])
    have hrest_c0 : ∀ r ∈ psRoots, r ≠ r₀ → PowerSeries.coeff 0 (r - u) ≠ 0 := by
      intro r hr hne h0
      have hprod0 : PowerSeries.coeff 0 (∏ x ∈ psRoots.erase r₀, (x - u)) = 0 := by
        rw [hcoeff0_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hr⟩) h0
      exact hcC_1 (by rw [hc1_split, hprod0, mul_zero])
    have hexists_α₀ : ∃ α₀ : Ω, ∃ hα₀ : α₀ ∈ (PF n).rootSet Ω,
        ι ⟨α₀, IntermediateField.subset_adjoin F _ hα₀⟩ = j r₀ := by
      let Rfin : Finset Ω := ((PF n).map (algebraMap F Ω)).roots.toFinset
      have hRfin_mem : ∀ x, x ∈ Rfin ↔ x ∈ (PF n).rootSet Ω := by
        intro x
        rw [Multiset.mem_toFinset, Polynomial.mem_roots ((PF_monic n).map _).ne_zero,
          Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.mem_rootSet]
        exact ⟨fun h => ⟨(PF_monic n).ne_zero, h⟩, fun h => h.2⟩
      have hRfin_card : Rfin.card = 2 ^ n := by
        rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ((PF_separable n).map)),
          ← Polynomial.Splits.natDegree_eq_card_roots (PF_splits_Ω n),
          (PF_monic n).natDegree_map _, PF_natDegree n]
      let toPs : Ω → PowerSeries ℂ := fun x =>
        if h : x ∈ (PF n).rootSet Ω then
          (hι_root ⟨x, IntermediateField.subset_adjoin F _ h⟩ (Polynomial.mem_rootSet.mp h).2).choose
        else 0
      have htoPs_mem : ∀ x ∈ Rfin, toPs x ∈ psRoots := by
        intro x hx
        have h' : x ∈ (PF n).rootSet Ω := (hRfin_mem x).mp hx
        simp only [toPs, dif_pos h']
        exact (hι_root ⟨x, IntermediateField.subset_adjoin F _ h'⟩ (Polynomial.mem_rootSet.mp h').2).choose_spec.1
      have htoPs_eq : ∀ x (h' : x ∈ (PF n).rootSet Ω),
          ι ⟨x, IntermediateField.subset_adjoin F _ h'⟩ = j (toPs x) := by
        intro x h'
        simp only [toPs, dif_pos h']
        exact (hι_root ⟨x, IntermediateField.subset_adjoin F _ h'⟩ (Polynomial.mem_rootSet.mp h').2).choose_spec.2
      have htoPs_inj : Set.InjOn toPs (Rfin : Set Ω) := by
        intro x₁ hx₁ x₂ hx₂ heq
        have h₁ : x₁ ∈ (PF n).rootSet Ω := (hRfin_mem x₁).mp hx₁
        have h₂ : x₂ ∈ (PF n).rootSet Ω := (hRfin_mem x₂).mp hx₂
        have hιeq : ι ⟨x₁, IntermediateField.subset_adjoin F _ h₁⟩ =
            ι ⟨x₂, IntermediateField.subset_adjoin F _ h₂⟩ := by
          rw [htoPs_eq x₁ h₁, htoPs_eq x₂ h₂, heq]
        exact congrArg Subtype.val (ι.injective hιeq)
      have himg_eq : Rfin.image toPs = psRoots := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          exact htoPs_mem x hx
        · rw [Finset.card_image_of_injOn htoPs_inj, hRfin_card, hpsRoots_card]
      have hr₀_img : r₀ ∈ Rfin.image toPs := himg_eq.symm ▸ hr₀_mem
      obtain ⟨α₀, hα₀R, hα₀eq⟩ := Finset.mem_image.mp hr₀_img
      have hα₀ : α₀ ∈ (PF n).rootSet Ω := (hRfin_mem α₀).mp hα₀R
      exact ⟨α₀, hα₀, by rw [htoPs_eq α₀ hα₀, hα₀eq]⟩
    rintro ⟨y, hyL, hy2⟩
    obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := hexists_α₀
    obtain ⟨α₁, hα₁S⟩ := hS_ne
    have hα₁_mem : α₁ ∈ (PF n).rootSet Ω := hS_sub hα₁S
    let α₀L : L n := ⟨α₀, IntermediateField.subset_adjoin F _ hα₀_mem⟩
    let α₁L : L n := ⟨α₁, IntermediateField.subset_adjoin F _ hα₁_mem⟩
    obtain ⟨σ, hσ⟩ := exists_algEquiv_root_to_root n hn α₁L α₀L
      (Polynomial.mem_rootSet.mp hα₁_mem).2 (Polynomial.mem_rootSet.mp hα₀_mem).2
    let ψ : L n →ₐ[F] Kps := ι.comp σ.toAlgHom
    have hψ_root : ∀ (α : Ω) (hα : α ∈ S), ∃ r ∈ psRoots,
        ψ ⟨α, IntermediateField.subset_adjoin F _ (hS_sub hα)⟩ = j r := by
      intro α hα
      let αL : L n := ⟨α, IntermediateField.subset_adjoin F _ (hS_sub hα)⟩
      have hαL : aeval αL (PF n) = 0 :=
        (aeval_mem_eq_zero (L n) (PF n) αL).mpr (Polynomial.mem_rootSet.mp (hS_sub hα)).2
      have hσL : aeval (σ αL) (PF n) = 0 := aeval_algEquiv_eq_zero σ (PF n) hαL
      exact hι_root (σ αL) ((aeval_mem_eq_zero (L n) (PF n) (σ αL)).mp hσL)
    let rOf : Ω → PowerSeries ℂ := fun α =>
      if h : α ∈ S then (hψ_root α h).choose else 0
    have hrOf_mem : ∀ α ∈ S, rOf α ∈ psRoots := fun α hα => by
      simp only [rOf, dif_pos hα]; exact (hψ_root α hα).choose_spec.1
    have hrOf_eq : ∀ α (hα : α ∈ S),
        ψ ⟨α, IntermediateField.subset_adjoin F _ (hS_sub hα)⟩ = j (rOf α) := fun α hα => by
      simp only [rOf, dif_pos hα]; exact (hψ_root α hα).choose_spec.2
    have hrOf_α₁ : rOf α₁ = r₀ := by
      apply hj_inj
      rw [← hrOf_eq α₁ hα₁S]
      change ι (σ α₁L) = j r₀
      rw [hσ]; exact hα₀_eq
    have hrOf_ne : ∀ α ∈ S, α ≠ α₁ → rOf α ≠ r₀ := by
      intro α hα hne heq
      have hψeq : ψ ⟨α, IntermediateField.subset_adjoin F _ (hS_sub hα)⟩ =
          ψ ⟨α₁, IntermediateField.subset_adjoin F _ hα₁_mem⟩ := by
        rw [hrOf_eq α hα, hrOf_eq α₁ hα₁S, heq, hrOf_α₁]
      exact hne (congrArg Subtype.val (ψ.injective hψeq))
    set prodPS : PowerSeries ℂ := ∏ α ∈ S, (rOf α - u)
    have hψ_tF : ψ (algebraMap F (L n) tF) = j u := by
      rw [AlgHom.commutes]
      exact (fracShift_algebraMap τ Polynomial.X).trans (by rw [psShift_X, map_add])
    have hyL_eq : (⟨y, hyL⟩ : L n) ^ 2 =
        ∏ α ∈ S.attach, (⟨α.1, IntermediateField.subset_adjoin F _ (hS_sub α.2)⟩ - algebraMap F (L n) tF) := by
      apply Subtype.ext
      have hval_prod : ((∏ α ∈ S.attach,
          (⟨α.1, IntermediateField.subset_adjoin F _ (hS_sub α.2)⟩ - algebraMap F (L n) tF) : L n) : Ω) =
          ∏ α ∈ S, (α - algebraMap F Ω tF) := by
        rw [show ((∏ α ∈ S.attach,
            (⟨α.1, IntermediateField.subset_adjoin F _ (hS_sub α.2)⟩ - algebraMap F (L n) tF) : L n) : Ω) =
            (L n).val (∏ α ∈ S.attach,
              (⟨α.1, IntermediateField.subset_adjoin F _ (hS_sub α.2)⟩ - algebraMap F (L n) tF)) from rfl,
          map_prod]
        rw [← Finset.prod_attach S (fun α => α - algebraMap F Ω tF)]
        refine Finset.prod_congr rfl fun α _ => by rfl
      rw [hval_prod]
      exact hy2
    have hsq : IsSquare (j prodPS) := by
      refine ⟨ψ ⟨y, hyL⟩, ?_⟩
      have h1 := congrArg ψ hyL_eq
      rw [map_pow, sq, map_prod] at h1
      rw [h1]
      simp only [prodPS, map_prod, map_sub]
      rw [← Finset.prod_attach S (fun α => j (rOf α) - j u)]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [hrOf_eq α.1 α.2, hψ_tF]
    have hprod_split : prodPS = (r₀ - u) * ∏ α ∈ S.erase α₁, (rOf α - u) := by
      simp only [prodPS]
      rw [← Finset.mul_prod_erase S (fun α => rOf α - u) hα₁S, hrOf_α₁]
    have hprod_c0 : PowerSeries.coeff 0 prodPS = 0 := by
      rw [hprod_split, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hr₀_c0, zero_mul]
    have hprod_c1 : PowerSeries.coeff 1 prodPS ≠ 0 := by
      rw [hprod_split, PowerSeries.coeff_mul,
        show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), hr₀_c0, zero_mul, zero_add]
      refine mul_ne_zero hr₀_c1 ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod, Finset.prod_ne_zero_iff]
      intro α hα
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hαS : α ∈ S := Finset.mem_of_mem_erase hα
      have hαne : α ≠ α₁ := Finset.ne_of_mem_erase hα
      exact hrest_c0 (rOf α) (hrOf_mem α hαS) (hrOf_ne α hαS hαne)
    exact not_isSquare_of_coeff_zero_one prodPS hprod_c0 hprod_c1 hsq

/-- Degree jump at every level: `[L (n + 1) : F] = 2 ^ (2 ^ n) * [L n : F]`. -/
lemma finrank_L_succ (n : ℕ) :
    Module.finrank F (L (n + 1)) = 2 ^ (2 ^ n) * Module.finrank F (L n) := by
  classical
  have hcard : Nat.card ((PF n).rootSet Ω) = 2 ^ n := rootSet_PF_card n
  let e : Fin (2 ^ n) ≃ (PF n).rootSet Ω := (Finite.equivFinOfCardEq hcard).symm
  have hex_r : ∀ i : Fin (2 ^ n), ∃ w : Ω, w ^ 2 = (e i : Ω) - algebraMap F Ω tF := by
    intro i
    exact IsAlgClosed.exists_pow_nat_eq _ two_pos
  let r : Fin (2 ^ n) → Ω := fun i => (hex_r i).choose
  have hr2 : ∀ i, r i ^ 2 = (e i : Ω) - algebraMap F Ω tF := fun i => (hex_r i).choose_spec
  have hL_eq : L (n + 1) = IntermediateField.adjoin F ((L n : Set Ω) ∪ Set.range r) := by
    apply le_antisymm
    · unfold L; rw [IntermediateField.adjoin_le_iff]
      intro β hβ
      have hβ_root : aeval β (PF (n + 1)) = 0 := (Polynomial.mem_rootSet.mp hβ).2
      rw [PF_comp n, Polynomial.aeval_comp] at hβ_root
      have hα_mem : β ^ 2 + algebraMap F Ω tF ∈ (PF n).rootSet Ω := by
        rw [Polynomial.mem_rootSet]
        exact ⟨(PF_monic n).ne_zero, by simpa using hβ_root⟩
      let i := e.symm ⟨β ^ 2 + algebraMap F Ω tF, hα_mem⟩
      have hsq : β ^ 2 = r i ^ 2 := by
        rw [hr2 i]
        have hi : (e i : Ω) = β ^ 2 + algebraMap F Ω tF := by simp [i]
        rw [hi]; ring
      have hpm : β = r i ∨ β = -r i := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hri_mem : r i ∈ IntermediateField.adjoin F ((L n : Set Ω) ∪ Set.range r) :=
        IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)
      rcases hpm with hpos | hneg
      · rw [hpos]; exact hri_mem
      · rw [hneg]; exact neg_mem hri_mem
    · rw [IntermediateField.adjoin_le_iff]
      rintro y (hyL | ⟨i, rfl⟩)
      · exact L_mono_step n hyL
      · apply IntermediateField.subset_adjoin F _
        rw [Polynomial.mem_rootSet]
        refine ⟨(PF_monic (n + 1)).ne_zero, ?_⟩
        rw [PF_comp n, Polynomial.aeval_comp]
        have heq : r i ^ 2 + algebraMap F Ω tF = (e i : Ω) := by rw [hr2 i]; ring
        simpa [heq] using (Polynomial.mem_rootSet.mp (e i).2).2
  rw [hL_eq]
  apply kummer_finrank (L n) (fun i => (e i : Ω) - algebraMap F Ω tF) r
  · intro i
    exact sub_mem (IntermediateField.subset_adjoin F _ (e i).2) (IntermediateField.algebraMap_mem _ _)
  · exact hr2
  · intro S hS
    let SΩ : Finset Ω := S.image (fun i => (e i : Ω))
    have hSΩ_ne : SΩ.Nonempty := hS.image _
    have hSΩ_sub : (SΩ : Set Ω) ⊆ (PF n).rootSet Ω := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (e i).2
    have hprod_eq : ∏ i ∈ S, ((e i : Ω) - algebraMap F Ω tF) =
        ∏ α ∈ SΩ, (α - algebraMap F Ω tF) := by
      rw [Finset.prod_image]
      intro i _ j _ hij
      exact e.injective (Subtype.ext hij)
    rw [hprod_eq]
    exact prod_sub_tF_not_isSquare n SΩ hSΩ_ne hSΩ_sub

/-! ### Section 4: Restriction `res`, Section `sectionHom`, and Subgroup Tower `G` -/

noncomputable def resF {K₀ : Type*} [Field K₀] [Algebra F K₀] [Algebra K₀ Ω]
    [IsScalarTower F K₀ Ω] [Normal K₀ Ω] (B : IntermediateField K₀ Ω) (k : ℕ)
    (σ : B ≃ₐ[K₀] B) : L k ≃ₐ[F] L k :=
  ((σ.liftNormal Ω).restrictScalars F).restrictNormal (L k)

lemma resF_apply {K₀ : Type*} [Field K₀] [Algebra F K₀] [Algebra K₀ Ω]
    [IsScalarTower F K₀ Ω] [Normal K₀ Ω] {B : IntermediateField K₀ Ω} {k : ℕ}
    (hB : ∀ x ∈ L k, x ∈ B) (σ : B ≃ₐ[K₀] B) (x : L k) :
    (resF B k σ x : Ω) = σ ⟨x, hB _ x.2⟩ := by
  rw [resF, AlgEquiv.restrictNormal_apply]; exact σ.liftNormal_commutes Ω ⟨x, _⟩

noncomputable def resG {K₀ : Type*} [Field K₀] [Algebra F K₀] [Algebra K₀ Ω]
    [IsScalarTower F K₀ Ω] [Normal K₀ Ω] {B : IntermediateField K₀ Ω} {k : ℕ}
    (hB : ∀ x ∈ L k, x ∈ B) : (B ≃ₐ[K₀] B) →* (L k ≃ₐ[F] L k) :=
  MonoidHom.mk' (resF B k) fun σ τ => by
    ext x
    simp only [AlgEquiv.mul_apply, resF_apply hB]

/-- Restriction homomorphism `Gal(L (n + 1) / F) →* Gal(L n / F)`. -/
noncomputable def res (n : ℕ) : (L (n + 1) ≃ₐ[F] L (n + 1)) →* (L n ≃ₐ[F] L n) :=
  resG fun _ hx => L_mono_step n hx

lemma res_apply (n : ℕ) (σ : L (n + 1) ≃ₐ[F] L (n + 1)) (x : L n) :
    ((res n σ x : L n) : Ω) = (σ ⟨x.1, L_mono_step n x.2⟩ : Ω) :=
  resF_apply _ σ x

lemma res_surjective (n : ℕ) : Function.Surjective (res n) := fun σ =>
  ⟨(σ.liftNormal Ω).restrictNormal (L (n + 1)), by
    ext x
    rw [res_apply, AlgEquiv.restrictNormal_apply]
    exact σ.liftNormal_commutes Ω x⟩

lemma card_ker_res (n : ℕ) : Nat.card (res n).ker = 2 ^ (2 ^ n) := by
  have hq := QuotientGroup.quotientKerEquivOfSurjective (res n) (res_surjective n)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (res n).ker
  rw [Nat.card_congr hq.toEquiv] at hlag
  rw [IsGalois.card_aut_eq_finrank F (L (n + 1)), IsGalois.card_aut_eq_finrank F (L n),
    finrank_L_succ n] at hlag
  have hpos : 0 < Module.finrank F (L n) := Module.finrank_pos
  have hcomm : Module.finrank F (L n) * 2 ^ (2 ^ n) =
      Module.finrank F (L n) * Nat.card (res n).ker := by
    rw [mul_comm (Module.finrank F (L n)) (2 ^ (2 ^ n))]; exact hlag
  exact (Nat.eq_of_mul_eq_mul_left hpos hcomm).symm

/-- Splitting section `sectionHom n : Gal(L n / F) →* Gal(L (n + 1) / F)` of `res n`. -/
lemma exists_section (n : ℕ) :
    ∃ s : (L n ≃ₐ[F] L n) →* (L (n + 1) ≃ₐ[F] L (n + 1)), ∀ σ, res n (s σ) = σ := by
  classical
  have hcard : Nat.card ((PF n).rootSet Ω) = 2 ^ n := rootSet_PF_card n
  have hex_r : ∀ α : (PF n).rootSet Ω, ∃ β : L (n + 1), (β : Ω) ^ 2 + algebraMap F Ω tF = α.1 := by
    intro α
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (α.1 - algebraMap F Ω tF) two_pos
    have hw_eq : w ^ 2 + algebraMap F Ω tF = α.1 := by rw [hw]; ring
    have hw_mem : w ∈ L (n + 1) := by
      apply IntermediateField.subset_adjoin F _
      rw [Polynomial.mem_rootSet]
      refine ⟨(PF_monic (n + 1)).ne_zero, ?_⟩
      rw [PF_comp n, Polynomial.aeval_comp]
      simpa [hw_eq] using (Polynomial.mem_rootSet.mp α.2).2
    exact ⟨⟨w, hw_mem⟩, hw_eq⟩
  let pick : (PF n).rootSet Ω → L (n + 1) := fun α => (hex_r α).choose
  have hpick_sq : ∀ α : (PF n).rootSet Ω, (pick α : Ω) ^ 2 + algebraMap F Ω tF = α.1 :=
    fun α => (hex_r α).choose_spec
  have hpick_ne : ∀ α : (PF n).rootSet Ω, pick α ≠ 0 := by
    intro α h0
    have h1 : algebraMap F Ω tF = α.1 := by
      have := hpick_sq α
      rw [h0] at this; simpa using this
    have hroot : aeval (0 : Ω) (PF (n + 1)) = 0 := by
      rw [PF_comp n, Polynomial.aeval_comp]
      simpa [h1] using (Polynomial.mem_rootSet.mp α.2).2
    have hcoeff0 : (PF (n + 1)).coeff 0 = 0 := by
      apply (algebraMap F Ω).injective
      simpa [Polynomial.aeval_def, Polynomial.eval₂_zero] using hroot
    have hnz : (PF (n + 1)).coeff 0 ≠ 0 := by
      rw [PF, coeff_map, PInt_coeff_zero (n + 1)]
      intro h0'
      have h1' : (cPoly (n + 1)).map (Int.castRingHom ℂ) = 0 :=
        IsFractionRing.injective (Polynomial ℂ) F (by rw [h0', map_zero])
      exact ((cPoly_monic n).map (Int.castRingHom ℂ)).ne_zero h1'
    exact hnz hcoeff0
  let act : (L n ≃ₐ[F] L n) → (PF n).rootSet Ω → (PF n).rootSet Ω := fun σ α =>
    ⟨(σ ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : Ω), by
      rw [Polynomial.mem_rootSet]
      refine ⟨(PF_monic n).ne_zero, ?_⟩
      have h1 : aeval (⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : L n) (PF n) = 0 :=
        (aeval_mem_eq_zero (L n) (PF n) _).mpr (Polynomial.mem_rootSet.mp α.2).2
      have h2 := aeval_algEquiv_eq_zero σ (PF n) h1
      exact (aeval_mem_eq_zero (L n) (PF n) _).mp h2⟩
  have huniq : ∀ (τ₁ τ₂ : L (n + 1) ≃ₐ[F] L (n + 1)),
      (∀ α : (PF n).rootSet Ω, τ₁ (pick α) = τ₂ (pick α)) → τ₁ = τ₂ := by
    intro τ₁ τ₂ h
    refine AlgEquiv.coe_toAlgHom_injective (IntermediateField.adjoin_algHom_ext _ fun β hβ => ?_)
    have hβ_root : aeval β (PF (n + 1)) = 0 := (Polynomial.mem_rootSet.mp hβ).2
    rw [PF_comp n, Polynomial.aeval_comp] at hβ_root
    let α : (PF n).rootSet Ω := ⟨β ^ 2 + algebraMap F Ω tF, by
      rw [Polynomial.mem_rootSet]; exact ⟨(PF_monic n).ne_zero, by simpa using hβ_root⟩⟩
    have hsq : β ^ 2 = (pick α : Ω) ^ 2 := by
      have := hpick_sq α; linear_combination -this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have : (⟨β, IntermediateField.subset_adjoin F _ hβ⟩ : L (n + 1)) = pick α := Subtype.ext hpos
      exact this ▸ h α
    · have : (⟨β, IntermediateField.subset_adjoin F _ hβ⟩ : L (n + 1)) = -(pick α) :=
        Subtype.ext hneg
      exact this ▸ (by rw [map_neg, map_neg, h α] : τ₁ (-pick α) = τ₂ (-pick α))
  have hker_pm : ∀ (η : (res n).ker) (α : (PF n).rootSet Ω),
      η.1 (pick α) = pick α ∨ η.1 (pick α) = -(pick α) := by
    intro η α
    have h1 : ((η.1 (pick α) : L (n + 1)) : Ω) ^ 2 + algebraMap F Ω tF = α.1 := by
      have hsqL : (pick α) ^ 2 + algebraMap F (L (n + 1)) tF =
          ⟨α.1, L_mono_step n (IntermediateField.subset_adjoin F _ α.2)⟩ :=
        Subtype.ext (hpick_sq α)
      have happ := congrArg (fun z : L (n + 1) => (L (n + 1)).val (η.1 z)) hsqL
      simp only [map_add, map_pow, AlgEquiv.commutes, AlgHom.commutes] at happ
      change ((η.1 (pick α) : L (n + 1)) : Ω) ^ 2 + algebraMap F Ω tF =
        (η.1 ⟨α.1, L_mono_step n (IntermediateField.subset_adjoin F _ α.2)⟩ : Ω) at happ
      have hfix : (η.1 ⟨α.1, L_mono_step n (IntermediateField.subset_adjoin F _ α.2)⟩ : Ω) = α.1 := by
        have hres : res n η.1 = 1 := η.2
        have := congrArg (fun f : L n ≃ₐ[F] L n => (f ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : Ω)) hres
        simpa [res_apply] using this
      rw [hfix] at happ
      exact happ
    have hsq : ((η.1 (pick α) : L (n + 1)) : Ω) ^ 2 = (pick α : Ω) ^ 2 := by
      linear_combination h1 - hpick_sq α
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
    · exact Or.inl (Subtype.ext hp)
    · exact Or.inr (Subtype.ext hn)
  let signMap : (res n).ker → ((PF n).rootSet Ω → Bool) :=
    fun η α => decide (η.1 (pick α) = -(pick α))
  have hsign_inj : Function.Injective signMap := by
    intro η₁ η₂ heq
    apply Subtype.ext
    apply huniq η₁.1 η₂.1
    intro α
    have hα := congrFun heq α
    rcases hker_pm η₁ α with h1 | h1 <;> rcases hker_pm η₂ α with h2 | h2
    · rw [h1, h2]
    · exfalso
      have hne : pick α ≠ -(pick α) := fun hc => hpick_ne α (by
        have h2p : (2 : L (n + 1)) * pick α = 0 := by linear_combination hc
        exact (mul_eq_zero.mp h2p).resolve_left two_ne_zero)
      simp [signMap, h1, h2, hne] at hα
    · exfalso
      have hne : pick α ≠ -(pick α) := fun hc => hpick_ne α (by
        have h2p : (2 : L (n + 1)) * pick α = 0 := by linear_combination hc
        exact (mul_eq_zero.mp h2p).resolve_left two_ne_zero)
      simp [signMap, h1, h2, hne] at hα
    · rw [h1, h2]
  have hsign_surj : Function.Surjective signMap := by
    have : Finite (res n).ker := inferInstance
    have hcard_eq : Nat.card (res n).ker = Nat.card ((PF n).rootSet Ω → Bool) := by
      rw [card_ker_res n, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, hcard]
    exact ((Nat.bijective_iff_injective_and_card signMap).mpr ⟨hsign_inj, hcard_eq⟩).2
  have hex_lift : ∀ σ : L n ≃ₐ[F] L n,
      ∃ τ : L (n + 1) ≃ₐ[F] L (n + 1), ∀ α : (PF n).rootSet Ω, τ (pick α) = pick (act σ α) := by
    intro σ
    obtain ⟨τ₀, hτ₀⟩ := res_surjective n σ
    have hτ₀_pm : ∀ α : (PF n).rootSet Ω,
        τ₀ (pick α) = pick (act σ α) ∨ τ₀ (pick α) = -(pick (act σ α)) := by
      intro α
      have hsqL : (pick α) ^ 2 + algebraMap F (L (n + 1)) tF =
          ⟨α.1, L_mono_step n (IntermediateField.subset_adjoin F _ α.2)⟩ :=
        Subtype.ext (hpick_sq α)
      have happ := congrArg (fun z : L (n + 1) => (L (n + 1)).val (τ₀ z)) hsqL
      simp only [map_add, map_pow, AlgEquiv.commutes, AlgHom.commutes] at happ
      change ((τ₀ (pick α) : L (n + 1)) : Ω) ^ 2 + algebraMap F Ω tF =
        (τ₀ ⟨α.1, L_mono_step n (IntermediateField.subset_adjoin F _ α.2)⟩ : Ω) at happ
      have hα_img : (τ₀ ⟨α.1, L_mono_step n (IntermediateField.subset_adjoin F _ α.2)⟩ : Ω) = (act σ α).1 := by
        have := congrArg (fun f : L n ≃ₐ[F] L n => (f ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : Ω)) hτ₀
        simpa [res_apply, act] using this
      rw [hα_img] at happ
      have hsq : ((τ₀ (pick α) : L (n + 1)) : Ω) ^ 2 = (pick (act σ α) : Ω) ^ 2 := by
        linear_combination happ - hpick_sq (act σ α)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
      · exact Or.inl (Subtype.ext hp)
      · exact Or.inr (Subtype.ext hn)
    let target : (PF n).rootSet Ω → Bool := fun β =>
      decide (τ₀ (pick (act σ.symm β)) = -(pick β))
    obtain ⟨η, hη⟩ := hsign_surj target
    refine ⟨η.1 * τ₀, fun α => ?_⟩
    have hact_inv : act σ.symm (act σ α) = α := by
      apply Subtype.ext
      have h : (⟨(σ ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : Ω),
          IntermediateField.subset_adjoin F _ (act σ α).2⟩ : L n) =
          σ ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ := Subtype.ext rfl
      show (σ.symm ⟨(σ ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : Ω), _⟩ : Ω) = α.1
      rw [h, AlgEquiv.symm_apply_apply]
    have hsign_val : decide (η.1 (pick (act σ α)) = -(pick (act σ α))) =
        decide (τ₀ (pick α) = -(pick (act σ α))) := by
      have := congrFun hη (act σ α)
      simpa [signMap, target, hact_inv] using this
    change η.1 (τ₀ (pick α)) = pick (act σ α)
    rcases hτ₀_pm α with h1 | h1 <;> rcases hker_pm η (act σ α) with h2 | h2
    · rw [h1, h2]
    · exfalso
      have hne : pick (act σ α) ≠ -(pick (act σ α)) := fun hc => hpick_ne (act σ α) (by
        have h2p : (2 : L (n + 1)) * pick (act σ α) = 0 := by linear_combination hc
        exact (mul_eq_zero.mp h2p).resolve_left two_ne_zero)
      simp [h1, h2, hne] at hsign_val
    · exfalso
      have hne : pick (act σ α) ≠ -(pick (act σ α)) := fun hc => hpick_ne (act σ α) (by
        have h2p : (2 : L (n + 1)) * pick (act σ α) = 0 := by linear_combination hc
        exact (mul_eq_zero.mp h2p).resolve_left two_ne_zero)
      simp [h1, h2, hne] at hsign_val
    · rw [h1, map_neg, h2, neg_neg]
  let sFun : (L n ≃ₐ[F] L n) → (L (n + 1) ≃ₐ[F] L (n + 1)) := fun σ => (hex_lift σ).choose
  have hs_spec : ∀ σ α, sFun σ (pick α) = pick (act σ α) := fun σ => (hex_lift σ).choose_spec
  have hact_one : ∀ α, act 1 α = α := fun α => Subtype.ext (by
    show (((1 : L n ≃ₐ[F] L n) ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : L n) : Ω) = α.1
    simp only [AlgEquiv.one_apply])
  have hact_mul : ∀ σ₁ σ₂ α, act (σ₁ * σ₂) α = act σ₁ (act σ₂ α) := fun σ₁ σ₂ α => Subtype.ext (by
    have h : (⟨(σ₂ ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : Ω),
        IntermediateField.subset_adjoin F _ (act σ₂ α).2⟩ : L n) =
        σ₂ ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ := Subtype.ext rfl
    show (((σ₁ * σ₂) ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : L n) : Ω) =
      (σ₁ ⟨(σ₂ ⟨α.1, IntermediateField.subset_adjoin F _ α.2⟩ : Ω), _⟩ : Ω)
    rw [AlgEquiv.mul_apply, h])
  let s : (L n ≃ₐ[F] L n) →* (L (n + 1) ≃ₐ[F] L (n + 1)) :=
    { toFun := sFun
      map_one' := huniq (sFun 1) 1 fun α => by rw [hs_spec, hact_one]; simp only [AlgEquiv.one_apply]
      map_mul' := fun σ₁ σ₂ => huniq (sFun (σ₁ * σ₂)) (sFun σ₁ * sFun σ₂) fun α => by
        change sFun (σ₁ * σ₂) (pick α) = sFun σ₁ (sFun σ₂ (pick α))
        rw [hs_spec, hs_spec, hs_spec, hact_mul] }
  refine ⟨s, fun σ => AlgEquiv.coe_toAlgHom_injective
    (IntermediateField.adjoin_algHom_ext _ fun α hα => Subtype.ext ?_)⟩
  change (res n (s σ) ⟨α, _⟩ : Ω) = σ ⟨α, IntermediateField.subset_adjoin F _ hα⟩
  rw [res_apply]
  let α' : (PF n).rootSet Ω := ⟨α, hα⟩
  have hsqL : (pick α') ^ 2 + algebraMap F (L (n + 1)) tF =
      ⟨α, L_mono_step n (IntermediateField.subset_adjoin F _ hα)⟩ := Subtype.ext (hpick_sq α')
  rw [← hsqL, map_add, map_pow, AlgEquiv.commutes]
  change ((sFun σ (pick α') : L (n + 1)) : Ω) ^ 2 + algebraMap F Ω tF = _
  rw [hs_spec σ α', hpick_sq (act σ α')]

noncomputable def sectionHom (n : ℕ) : (L n ≃ₐ[F] L n) →* (L (n + 1) ≃ₐ[F] L (n + 1)) :=
  (exists_section n).choose

lemma res_comp_sectionHom (n : ℕ) (σ : L n ≃ₐ[F] L n) : res n (sectionHom n σ) = σ :=
  (exists_section n).choose_spec σ

lemma sectionHom_injective (n : ℕ) : Function.Injective (sectionHom n) :=
  Function.LeftInverse.injective (res_comp_sectionHom n)

/-- Alternating exponential-block bit sequence `cBit`. -/
def cBit (k : ℕ) : Bool :=
  if k = 0 then false else decide (Even (Nat.log 2 k))

noncomputable def G : ∀ n : ℕ, Subgroup (L n ≃ₐ[F] L n)
  | 0 => ⊤
  | n + 1 => if cBit n then (G n).comap (res n) else (G n).map (sectionHom n)

lemma G_map_res (n : ℕ) : (G (n + 1)).map (res n) = G n := by
  rw [G]
  by_cases hc : cBit n = true
  · rw [if_pos hc]
    exact Subgroup.map_comap_eq_self_of_surjective (res_surjective n) (G n)
  · rw [if_neg hc, Subgroup.map_map]
    ext σ
    simp only [Subgroup.mem_map, MonoidHom.comp_apply, res_comp_sectionHom, exists_eq_right]

lemma card_comap_of_surjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (H : Subgroup B) :
    Nat.card (H.comap f) = Nat.card H * Nat.card f.ker := by
  let φ : (H.comap f) →* H :=
    { toFun := fun g => ⟨f g.1, g.2⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f a.1 b.1) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ := hf g
    exact ⟨⟨x, by simpa [hx] using hg⟩, Subtype.ext hx⟩
  have hker_eq : Nat.card φ.ker = Nat.card f.ker := by
    apply Nat.card_congr
    exact
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, by simpa [φ, Subtype.ext_iff] using hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, by
          change f x ∈ H; rw [show f x = 1 from hx]; exact one_mem _⟩,
          by simpa [φ, Subtype.ext_iff] using hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hq := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr hq.toEquiv, hker_eq] at hlag
  exact hlag

lemma card_G (n : ℕ) :
    Nat.card (G n) = 2 ^ (∑ k ∈ Finset.range n, if cBit k then 2 ^ k else 0) := by
  induction n with
  | zero =>
    have hL0 : Module.finrank F (L 0) = 1 := by
      have h0 : L 0 = ⊥ := by
        apply le_antisymm
        · unfold L; rw [IntermediateField.adjoin_le_iff]
          intro x hx; rw [Polynomial.mem_rootSet, PF_zero] at hx
          have : x = 0 := by simpa using hx.2
          rw [this]; exact zero_mem _
        · exact bot_le
      rw [h0]; exact IntermediateField.finrank_bot
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    rw [G, Subgroup.card_top, IsGalois.card_aut_eq_finrank F (L 0), hL0]
  | succ n ih =>
    rw [Finset.sum_range_succ, G]
    by_cases hc : cBit n = true
    · rw [if_pos hc, if_pos hc, pow_add, ← ih,
        card_comap_of_surjective (res n) (res_surjective n) (G n), card_ker_res n]
    · rw [if_neg hc, if_neg hc, add_zero, ← ih,
        Subgroup.card_map_of_injective (sectionHom_injective n)]

/-! ### Section 5: Fixed Field Tower `Kn`, Union `K`, and Galois Group Cardinality -/

noncomputable def Kn (n : ℕ) : IntermediateField F Ω :=
  (IntermediateField.fixedField (G n)).map (L n).val

lemma mem_Kn_iff (n : ℕ) (x : Ω) :
    x ∈ Kn n ↔ ∃ hx : x ∈ L n, ∀ σ ∈ G n, σ ⟨x, hx⟩ = ⟨x, hx⟩ := by
  simp only [Kn, IntermediateField.mem_map, IntermediateField.mem_fixedField_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, hfix, rfl⟩
    exact ⟨hy, hfix⟩
  · rintro ⟨hx, hfix⟩
    exact ⟨⟨x, hx⟩, hfix, rfl⟩

lemma Kn_le_L (n : ℕ) : Kn n ≤ L n := by
  intro x hx
  exact ((mem_Kn_iff n x).mp hx).1

lemma Kn_inf_L_step (n : ℕ) : Kn (n + 1) ⊓ L n = Kn n := by
  ext x
  simp only [IntermediateField.mem_inf, mem_Kn_iff]
  constructor
  · rintro ⟨⟨hx1, hfix1⟩, hxn⟩
    refine ⟨hxn, fun σ hσ => ?_⟩
    have hσ' : σ ∈ (G (n + 1)).map (res n) := (G_map_res n).symm ▸ hσ
    rcases Subgroup.mem_map.mp hσ' with ⟨τ, hτ, rfl⟩
    apply Subtype.ext
    rw [res_apply]
    exact congrArg Subtype.val (hfix1 τ hτ)
  · rintro ⟨hxn, hfix⟩
    refine ⟨⟨L_mono_step n hxn, fun τ hτ => ?_⟩, hxn⟩
    have hres_mem : res n τ ∈ G n := by
      rw [← G_map_res n]; exact Subgroup.mem_map_of_mem _ hτ
    apply Subtype.ext
    have hval := congrArg (fun z : L n => (z : Ω)) (hfix (res n τ) hres_mem)
    rw [res_apply] at hval
    exact hval

lemma Kn_mono_step (n : ℕ) : Kn n ≤ Kn (n + 1) := by
  rw [← Kn_inf_L_step n]; exact inf_le_left

lemma Kn_mono : Monotone Kn := monotone_nat_of_le_succ Kn_mono_step

lemma Kn_inf_L (m n : ℕ) (hnm : n ≤ m) : Kn m ⊓ L n = Kn n := by
  induction hnm with
  | refl => exact inf_of_le_left (Kn_le_L n)
  | @step m hnm ih =>
    have h1 : Kn (m + 1) ⊓ L n = (Kn (m + 1) ⊓ L m) ⊓ L n := by
      rw [inf_assoc, inf_of_le_right (L_mono hnm)]
    rw [h1, Kn_inf_L_step m, ih]

noncomputable def K : IntermediateField F Ω := ⨆ n : ℕ, Kn n

lemma Kn_le_K (n : ℕ) : Kn n ≤ K := le_iSup Kn n

lemma mem_K_iff (x : Ω) : x ∈ K ↔ ∃ n : ℕ, x ∈ Kn n := by
  rw [K, ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed Kn_mono.directed_le,
    Set.mem_iUnion]; rfl

lemma K_inf_L (n : ℕ) : K ⊓ L n = Kn n := by
  ext x
  simp only [IntermediateField.mem_inf, mem_K_iff]
  constructor
  · rintro ⟨⟨m, hxm⟩, hxn⟩
    have hmax : x ∈ Kn (max m n) ⊓ L n :=
      ⟨Kn_mono (le_max_left m n) hxm, hxn⟩
    rwa [Kn_inf_L (max m n) n (le_max_right m n)] at hmax
  · intro hx
    exact ⟨⟨n, hx⟩, Kn_le_L n hx⟩

private noncomputable def pK (n : ℕ) : (↥K)[X] := (PF n).map (algebraMap F K)

private lemma pK_rootSet_eq (n : ℕ) : (pK n).rootSet Ω = (PF n).rootSet Ω := by
  ext x
  rw [Polynomial.mem_rootSet, Polynomial.mem_rootSet]
  exact ⟨fun ⟨_, h⟩ => ⟨(PF_monic n).ne_zero, by simpa [pK, Polynomial.aeval_map_algebraMap] using h⟩,
    fun ⟨_, h⟩ => ⟨((PF_monic n).map _).ne_zero, by simpa [pK, Polynomial.aeval_map_algebraMap] using h⟩⟩

private lemma pK_splits_Ω (n : ℕ) : ((pK n).map (algebraMap (↥K) Ω)).Splits := by
  have hmap : (pK n).map (algebraMap (↥K) Ω) = (PF n).map (algebraMap F Ω) := by
    simp only [pK, Polynomial.map_map]; rfl
  rw [hmap]; exact PF_splits_Ω n

private noncomputable def MK (n : ℕ) : IntermediateField (↥K) Ω :=
  IntermediateField.adjoin (↥K) ((pK n).rootSet Ω)

private instance MK_isSplittingField (n : ℕ) : (pK n).IsSplittingField (↥K) (MK n) :=
  IntermediateField.adjoin_rootSet_isSplittingField (pK_splits_Ω n)

private instance MK_finiteDimensional (n : ℕ) : FiniteDimensional (↥K) (MK n) :=
  Polynomial.IsSplittingField.finiteDimensional (MK n) (pK n)

private instance MK_isGalois (n : ℕ) : IsGalois (↥K) (MK n) := by
  have hsep : (pK n).Separable := (PF_separable n).map
  exact IsGalois.of_separable_splitting_field hsep

private lemma L_le_MK (n : ℕ) (x : Ω) (hx : x ∈ L n) : x ∈ MK n :=
  (IntermediateField.adjoin_le_iff (T := (MK n).restrictScalars F)).2 (fun _ hα =>
    IntermediateField.subset_adjoin (↥K) _ ((pK_rootSet_eq n).symm ▸ hα)) hx

private noncomputable def resMK (n : ℕ) : (MK n ≃ₐ[↥K] MK n) →* (L n ≃ₐ[F] L n) :=
  resG (L_le_MK n)

private lemma resMK_apply (n : ℕ) (σ : MK n ≃ₐ[↥K] MK n) (x : L n) :
    ((resMK n σ x : L n) : Ω) = (σ ⟨x.1, L_le_MK n x.1 x.2⟩ : Ω) :=
  resF_apply _ σ x

private lemma resMK_injective (n : ℕ) : Function.Injective (resMK n) := fun σ₁ σ₂ h =>
  AlgEquiv.coe_toAlgHom_injective (IntermediateField.adjoin_algHom_ext _ fun α hα => by
    have hαL : α ∈ L n := IntermediateField.subset_adjoin F _ ((pK_rootSet_eq n) ▸ hα)
    have h' := congrArg (fun f : L n ≃ₐ[F] L n => (f ⟨α, hαL⟩ : Ω)) h
    simp only [resMK_apply] at h'
    exact Subtype.ext h')

private lemma resMK_range (n : ℕ) : (resMK n).range = G n := by
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    rw [← IntermediateField.fixingSubgroup_fixedField (G n), IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxKn : (x : Ω) ∈ Kn n :=
      (mem_Kn_iff n x.1).mpr ⟨x.2, (IntermediateField.mem_fixedField_iff (G n) x).mp hx⟩
    have hxK : (x : Ω) ∈ K := Kn_le_K n hxKn
    apply Subtype.ext
    rw [resMK_apply]
    have hmem : (⟨(x : Ω), L_le_MK n x.1 x.2⟩ : MK n) = algebraMap (↥K) (MK n) ⟨(x : Ω), hxK⟩ :=
      Subtype.ext rfl
    rw [hmem, σ.commutes]; rfl
  · have hfix_le : IntermediateField.fixedField (resMK n).range ≤ IntermediateField.fixedField (G n) := by
      intro x hx
      have hfixM : ∀ σ : MK n ≃ₐ[↥K] MK n,
          σ ⟨(x : Ω), L_le_MK n x.1 x.2⟩ = ⟨(x : Ω), L_le_MK n x.1 x.2⟩ := by
        intro σ
        apply Subtype.ext
        have h1 := (IntermediateField.mem_fixedField_iff (resMK n).range x).mp hx (resMK n σ) ⟨σ, rfl⟩
        have h2 := congrArg (fun z : L n => (z : Ω)) h1
        simpa only [resMK_apply] using h2
      have hmem_bot : (⟨(x : Ω), L_le_MK n x.1 x.2⟩ : MK n) ∈
          IntermediateField.fixedField (⊤ : Subgroup (MK n ≃ₐ[↥K] MK n)) := by
        rw [IntermediateField.mem_fixedField_iff]
        intro σ _; exact hfixM σ
      have hbot : IntermediateField.fixedField (⊤ : Subgroup (MK n ≃ₐ[↥K] MK n)) = ⊥ := by
        rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup]
      rw [hbot, IntermediateField.mem_bot] at hmem_bot
      rcases hmem_bot with ⟨c, hc⟩
      have hxK : (x : Ω) ∈ K := by
        have : (c : Ω) = (x : Ω) := congrArg Subtype.val hc
        rw [← this]; exact c.2
      have hxKn : (x : Ω) ∈ Kn n := by
        rw [← K_inf_L n]; exact ⟨hxK, x.2⟩
      rcases (mem_Kn_iff n x.1).mp hxKn with ⟨_, hfixG⟩
      rw [IntermediateField.mem_fixedField_iff]
      exact hfixG
    have h1 := IntermediateField.fixingSubgroup_antitone hfix_le
    rwa [IntermediateField.fixingSubgroup_fixedField, IntermediateField.fixingSubgroup_fixedField] at h1

/-- For every `n`, `Nat.card ((PF n).map (algebraMap F K)).Gal = Nat.card (G n)`. -/
lemma card_gal_PF_K (n : ℕ) :
    Nat.card (((PF n).map (algebraMap F K)).Gal) = Nat.card (G n) := by
  let eSplit : (pK n).SplittingField ≃ₐ[↥K] MK n :=
    (Polynomial.IsSplittingField.algEquiv (MK n) (pK n)).symm
  have hcard1 : Nat.card (pK n).Gal = Nat.card (MK n ≃ₐ[↥K] MK n) := by
    apply Nat.card_congr
    exact
      { toFun := fun σ => (eSplit.symm.trans σ).trans eSplit
        invFun := fun τ => (eSplit.trans τ).trans eSplit.symm
        left_inv := fun σ => by
          apply Polynomial.Gal.ext; intro x _
          change eSplit.symm (eSplit (σ (eSplit.symm (eSplit x)))) = σ x
          simp
        right_inv := fun τ => by
          apply AlgEquiv.ext; intro x
          change eSplit (eSplit.symm (τ (eSplit (eSplit.symm x)))) = τ x
          simp }
  have hcard2 : Nat.card (MK n ≃ₐ[↥K] MK n) = Nat.card (G n) := by
    rw [← resMK_range n]
    exact Nat.card_congr (Equiv.ofBijective
      (fun σ => (⟨resMK n σ, ⟨σ, rfl⟩⟩ : (resMK n).range))
      ⟨fun a b h => resMK_injective n (congrArg Subtype.val h),
       fun ⟨_, σ, rfl⟩ => ⟨σ, rfl⟩⟩)
  exact hcard1.trans hcard2

/-! ### Section 6: Oscillation of `levelRatio` and final `OMA.disproof` -/

def expSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if cBit k then 2 ^ k else 0

lemma cBit_of_log_eq {k r : ℕ} (h1 : 2 ^ r ≤ k) (h2 : k < 2 ^ (r + 1)) :
    cBit k = decide (Even r) := by
  have hk0 : k ≠ 0 := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    omega
  have hlog : Nat.log 2 k = r := Nat.log_eq_iff (Or.inr ⟨by omega, hk0⟩) |>.mpr ⟨h1, h2⟩
  simp [cBit, hk0, hlog]

lemma sum_two_pow_Ico (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, 2 ^ k = 2 ^ b - 2 ^ a := by
  induction hab with
  | refl => simp
  | @step m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have hle : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    rw [← Nat.sub_add_comm hle, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring]

lemma expSum_high (m : ℕ) (hm : 1 ≤ m) :
    3 * 2 ^ (2 ^ (2 * m + 1)) ≤ 4 * expSum (2 ^ (2 * m + 1)) := by
  set a := 2 ^ (2 * m)
  set b := 2 ^ (2 * m + 1)
  have hab : a ≤ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : Finset.Ico a b ⊆ Finset.range b := fun k hk =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hle : ∑ k ∈ Finset.Ico a b, 2 ^ k ≤ expSum b := by
    calc ∑ k ∈ Finset.Ico a b, 2 ^ k
        = ∑ k ∈ Finset.Ico a b, (if cBit k then 2 ^ k else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          rw [cBit_of_log_eq hk1 hk2, decide_eq_true (even_two_mul m)]; rfl
      _ ≤ ∑ k ∈ Finset.range b, (if cBit k then 2 ^ k else 0) :=
          Finset.sum_le_sum_of_subset hsub
  rw [sum_two_pow_Ico a b hab] at hle
  have hba : a + 2 ≤ b := by
    have ha4 : 4 ≤ a := by
      have : 2 ^ 2 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hb2a : b = 2 * a := by simp only [a, b, pow_succ]; ring
    omega
  have hpow_le : 4 * 2 ^ a ≤ 2 ^ b := by
    calc 4 * 2 ^ a = 2 ^ (a + 2) := by ring
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hba
  have h2a_le : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  omega

lemma expSum_low (m : ℕ) (hm : 1 ≤ m) :
    4 * expSum (2 ^ (2 * m + 2)) ≤ 2 ^ (2 ^ (2 * m + 2)) := by
  set a := 2 ^ (2 * m + 1)
  set b := 2 ^ (2 * m + 2)
  have hab : a ≤ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : expSum b = expSum a + ∑ k ∈ Finset.Ico a b, (if cBit k then 2 ^ k else 0) := by
    unfold expSum
    rw [← Finset.sum_range_add_sum_Ico _ hab]
  have hzero : ∑ k ∈ Finset.Ico a b, (if cBit k then 2 ^ k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    rw [cBit_of_log_eq hk1 hk2, decide_eq_false hnot]; rfl
  have hle_a : expSum a ≤ 2 ^ a := by
    have h1 : expSum a ≤ ∑ k ∈ Finset.range a, 2 ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have h2 : ∑ k ∈ Finset.range a, 2 ^ k = 2 ^ a - 1 := by
      have := sum_two_pow_Ico 0 a (Nat.zero_le a)
      simpa [Nat.Ico_zero_eq_range] using this
    exact le_trans h1 (h2 ▸ Nat.sub_le _ _)
  have hba : a + 2 ≤ b := by
    have ha4 : 4 ≤ a := by
      have : 2 ^ 2 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hb2a : b = 2 * a := by simp only [a, b, pow_succ]; ring
    omega
  have hpow_le : 4 * 2 ^ a ≤ 2 ^ b := by
    calc 4 * 2 ^ a = 2 ^ (a + 2) := by ring
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hba
  rw [hsplit, hzero, add_zero]
  exact le_trans (Nat.mul_le_mul_left 4 hle_a) hpow_le

theorem disproof_main : ¬ (∀ (K : Type) [Field K] (p q : Polynomial K) (d : ℕ),
    2 ≤ d → (ringChar K = 0 ∨ d < ringChar K) →
    IsCoprime p q → q ≠ 0 → max p.natDegree q.natDegree = d →
    ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) →
      ∃ ℓ : ℝ, Tendsto (fun n : ℕ => OMA.S_arxiv_2512_18825.levelRatio d n
        (OMA.S_arxiv_2512_18825.fiber p q d a b n)) atTop (𝓝 ℓ)) := by
  intro hmain
  let p : (↥K)[X] := X ^ 2 + C (algebraMap F K tF)
  let q : (↥K)[X] := 1
  have hchar : ringChar (↥K) = 0 := ringChar.eq_zero
  have hcop : IsCoprime p q := isCoprime_one_right
  have hq0 : q ≠ 0 := one_ne_zero
  have hp_deg : p.natDegree = 2 := by
    have h1 : (X ^ 2 : (↥K)[X]).natDegree = 2 := natDegree_X_pow 2
    have h2 : (C (algebraMap F K tF) : (↥K)[X]).natDegree = 0 := natDegree_C _
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hmax : max p.natDegree q.natDegree = 2 := by simp [hp_deg, q]
  obtain ⟨ℓ, hℓ⟩ := hmain (↥K) p q 2 le_rfl (Or.inl hchar) hcop hq0 hmax 0 1 (Or.inr one_ne_zero)
  have hratio : ∀ n : ℕ, OMA.S_arxiv_2512_18825.levelRatio 2 n
      (OMA.S_arxiv_2512_18825.fiber p q 2 0 1 n) = (expSum n : ℝ) / (2 : ℝ) ^ n := by
    intro n
    rw [fiber_eq_PF (↥K) n, OMA.S_arxiv_2512_18825.levelRatio, card_gal_PF_K n, card_G n]
    change ((2 : ℝ) - 1) / Real.log ((2 : ℕ).factorial : ℝ) *
        (Real.log ((2 ^ expSum n : ℕ) : ℝ) / (2 : ℝ) ^ n) = (expSum n : ℝ) / (2 : ℝ) ^ n
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [hfac, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    field_simp [hlog2]
    ring
  have hℓ' : Tendsto (fun n : ℕ => (expSum n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 ℓ) := by
    simpa [hratio] using hℓ
  have h_ge : (3 / 4 : ℝ) ≤ ℓ := by
    have hsub : Tendsto (fun m : ℕ => 2 ^ (2 * m + 1)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => ?_⟩
      exact le_of_lt (calc N ≤ m := hm
        _ ≤ 2 * m + 1 := by omega
        _ < 2 ^ (2 * m + 1) := Nat.lt_two_pow_self)
    have hcomp := hℓ'.comp hsub
    refine ge_of_tendsto hcomp (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    simp only [Function.comp_apply]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * m + 1)) := by positivity
    rw [le_div_iff₀ hpos]
    have hnat : (3 : ℝ) * (2 : ℝ) ^ (2 ^ (2 * m + 1)) ≤ 4 * (expSum (2 ^ (2 * m + 1)) : ℝ) := by
      exact_mod_cast expSum_high m hm
    linarith
  have h_le : ℓ ≤ (1 / 4 : ℝ) := by
    have hsub : Tendsto (fun m : ℕ => 2 ^ (2 * m + 2)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => ?_⟩
      exact le_of_lt (calc N ≤ m := hm
        _ ≤ 2 * m + 2 := by omega
        _ < 2 ^ (2 * m + 2) := Nat.lt_two_pow_self)
    have hcomp := hℓ'.comp hsub
    refine le_of_tendsto hcomp (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    simp only [Function.comp_apply]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * m + 2)) := by positivity
    rw [div_le_iff₀ hpos]
    have hnat : (4 : ℝ) * (expSum (2 ^ (2 * m + 2)) : ℝ) ≤ (2 : ℝ) ^ (2 ^ (2 * m + 2)) := by
      exact_mod_cast expSum_low m hm
    linarith
  linarith

end Arxiv251218825Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_18825.main) :=
  Arxiv251218825Proof.disproof_main
