import OMAReductions.R_OeisA217785_conjecture_4_R2_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_OeisA217785_conjecture_4_R2_H2_R1.H3 states the same proposition as OMA.R_OeisA217785_conjecture_4_R1_H1_R1.H2,
-- solved in proofs/OeisA217785.conjecture_4.R1.H1.R1.H2.lean (LTS 0d75067). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/OeisA217785.conjecture_4.R1.H1.R1.H2.lean (via LTS Wiki)

/-! Irreducible reduction from a full cycle. For a cyclic extension, count the
prime ideals of each decomposition group by applying the Dedekind zeta residue
to all intermediate fields. The set where the decomposition group is the whole
group has positive density. At an unramified prime of absolute degree one in
this set, Frobenius generates the prescribed cyclic subgroup. -/
namespace SunPrimeIdeal
open IsDedekindDomain NumberField Filter
open scoped nonZeroDivisors Topology

variable (K : Type) [Field K] [NumberField K]

private abbrev Ideals := (Ideal (𝓞 K))⁰
private abbrev Places := HeightOneSpectrum (𝓞 K)

private lemma norm_pos (I : Ideals K) : 0 < I.val.absNorm :=
  Nat.pos_of_ne_zero (fun h => (nonZeroDivisors.ne_zero I.prop) (Ideal.absNorm_eq_zero_iff.mp h))

/-- A summable reciprocal norm would force the ideal counting function to be
sublinear, contradicting its known positive linear asymptotic. -/
theorem not_summable_ideals : ¬ Summable (fun I : Ideals K => (I.val.absNorm : ℝ)⁻¹) := by
  classical
  intro hs
  let f (n : ℕ) (I : Ideals K) : ℝ := if I.val.absNorm ≤ n then (n : ℝ)⁻¹ else 0
  have ht : Tendsto (fun n : ℕ => ∑' I, f n I) atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : Ideals K => (0 : ℝ))
      (f := f) hs (fun I => ?_) (Eventually.of_forall fun n I => ?_)
    · simpa using ht
    · apply Tendsto.congr' _ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop I.val.absNorm] with n hn
      simp [f, hn]
    · dsimp [f]
      split
      next h => simpa using inv_anti₀ (by exact_mod_cast norm_pos K I) (by exact_mod_cast h)
      next => simp
  have he (n : ℕ) :
      (∑' I, f n I) = (Nat.card {I : Ideals K // I.val.absNorm ≤ (n : ℝ)} : ℝ) / n := by
    let T := (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) n).toFinset
    rw [tsum_eq_sum (s := T) (fun I hI => ?_)]
    · have he : (∑ I ∈ T, f n I) = T.card * (n : ℝ)⁻¹ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun I hI => if_pos (by simpa [T] using hI)
      rw [he, div_eq_mul_inv]
      congr 2
      simp only [Nat.cast_le]
      exact (Set.ncard_eq_toFinset_card _ _).symm
    · exact if_neg (by simpa [T] using hI)
  have hlim := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have heq := tendsto_nhds_unique ht (hlim.congr fun n => (he n).symm)
  exact (dedekindZeta_residue_ne_zero K) heq.symm

lemma prime_norm_gt_one (P : Places K) : 1 < P.asIdeal.absNorm := by
  have h0 := (Ideal.absNorm_eq_zero_iff (I := P.asIdeal)).not.mpr P.ne_bot
  have h1 := (Ideal.absNorm_eq_one_iff (I := P.asIdeal)).not.mpr P.isPrime.ne_top
  omega

lemma encode (I : Ideals K) : ∃ S : Finset (Places K × ℕ),
    ∏ z ∈ S, z.1.asIdeal^(z.2+1) = I.val := by
  classical
  let m := UniqueFactorizationMonoid.normalizedFactors I.val
  let D := m.toFinset
  have hm (P : D) : Prime P.val :=
    UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp P.prop)
  let c (P : D) : Places K × ℕ :=
    (⟨P.val, Ideal.isPrime_of_prime (hm P), (hm P).ne_zero⟩, m.count P.val - 1)
  refine ⟨D.attach.image c, ?_⟩
  rw [Finset.prod_image (by intro P _ Q _ he; exact Subtype.ext (congrArg (fun z : Places K × ℕ => z.1.asIdeal) he))]
  have he (P : D) : (c P).1.asIdeal^((c P).2+1) = P.val^(m.count P.val) := by
    change P.val^(m.count P.val - 1 + 1) = _
    rw [Nat.sub_add_cancel (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp P.prop))]
  simp_rw [he, Finset.prod_attach D (fun P => P ^ m.count P)]
  rw [← Finset.prod_multiset_count]
  exact Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.ne_zero I.prop)

lemma power_summability {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hhalf : ∀ i, w i ≤ 1/2) (hs : Summable w) :
    Summable (fun z : ι × ℕ => w z.1 ^ (z.2+1)) := by
  have hgeo (i : ι) : HasSum (fun j : ℕ => w i ^ j) (1-w i)⁻¹ :=
    hasSum_geometric_of_lt_one (hw i) (lt_of_le_of_lt (hhalf i) (by norm_num))
  apply (summable_prod_of_nonneg (fun z => pow_nonneg (hw z.1) _)).mpr
  constructor
  · intro i
    simpa only [pow_succ] using (hgeo i).summable.mul_right (w i)
  · apply (hs.mul_left 2).of_nonneg_of_le (fun i => tsum_nonneg (fun j => pow_nonneg (hw i) _))
    intro i
    change (∑' j : ℕ, w i ^ (j+1)) ≤ 2 * w i
    simp only [pow_succ, ((hgeo i).mul_right (w i)).tsum_eq]
    have hh : (1-w i)⁻¹ ≤ 2 := by
      have h : (1/2 : ℝ) ≤ 1-w i := by linarith [hhalf i]
      simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/2) h
    exact mul_le_mul_of_nonneg_right hh (hw i)

/-- If the sum over prime ideals converged, geometric summation over their
positive powers would bound the sum over all nonzero ideals. -/
theorem not_summable_primes : ¬ Summable (fun P : Places K => (P.asIdeal.absNorm : ℝ)⁻¹) := by
  classical
  intro hs
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)⁻¹
  let v (z : Places K × ℕ) := w z.1 ^ (z.2+1)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have hhalf (P) : w P ≤ 1/2 := by
    have h : (2 : ℝ) ≤ P.asIdeal.absNorm := by exact_mod_cast (show 2 ≤ P.asIdeal.absNorm from prime_norm_gt_one K P)
    dsimp [w]; rw [one_div]; exact inv_anti₀ (by norm_num) h
  have hv : Summable v := power_summability w hw hhalf hs
  choose code hcode using encode K
  have hinj : Function.Injective code := fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S : Finset (Places K × ℕ) => ∏ z ∈ S, z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have hprod : Summable (fun S : Finset (Places K × ℕ) => ∏ z ∈ S, v z) :=
    summable_finsetProd_of_summable_nonneg (fun z => pow_nonneg (hw z.1) _) hv
  apply not_summable_ideals K
  apply (hprod.comp_injective hinj).congr
  intro I
  change (∏ z ∈ code I, w z.1 ^ (z.2+1)) = _
  rw [← hcode I, map_prod]
  simp [w, map_pow, Finset.prod_inv_distrib, inv_pow]

end SunPrimeIdeal

namespace SunDegreeOne
open NumberField
private noncomputable def rationalPrime {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K)) :=
  (P.under ℤ).absNorm

private theorem square_le_norm {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K))
    [P.IsMaximal] (hn : ¬ P.absNorm.Prime) :
    (rationalPrime P).Prime ∧ (rationalPrime P)^2 ≤ P.absNorm := by
  let q := rationalPrime P
  let : NeZero P := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hq : q.Prime := Nat.absNorm_under_prime P
  let : P.LiesOver (Ideal.span {(q : ℤ)}) := Int.liesOver_span_absNorm P
  have he : q^(P.inertiaDeg ℤ) = P.absNorm := Ideal.pow_inertiaDeg q P
  have hepos := Ideal.inertiaDeg_pos P ℤ
  have htwo : 2 ≤ P.inertiaDeg ℤ := by
    by_contra! h
    have h1 : P.inertiaDeg ℤ = 1 := by omega
    exact hn (by simpa [← he, h1] using hq)
  exact ⟨hq, he ▸ Nat.pow_le_pow_right hq.pos htwo⟩

private theorem fiber_bound {K : Type} [Field K] [NumberField K] (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsMaximal) (q : ℕ) (hq : q.Prime) :
    (T.filter (fun P => rationalPrime P = q)).card ≤ Module.finrank ℚ K := by
  classical
  let B : Ideal ℤ := Ideal.span {(q : ℤ)}
  let : Fact q.Prime := ⟨hq⟩
  have hB : B ≠ ⊥ := by simpa [B] using hq.ne_zero
  apply le_trans (Finset.card_le_card (t := IsDedekindDomain.primesOverFinset B (𝓞 K)) ?_)
  · rw [← NumberField.RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank B (𝓞 K)]
    have hc : (IsDedekindDomain.primesOverFinset B (𝓞 K)).card = Fintype.card (B.primesOver (𝓞 K)) := by
      rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hB, Set.fintypeCard_eq_ncard]
    rw [hc, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P _ => Nat.mul_pos (Ideal.ramificationIdx_pos P.val ℤ) (Ideal.inertiaDeg_pos P.val ℤ)
  · intro P hP
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hP
    let : P.IsMaximal := hT P ht
    apply (IsDedekindDomain.mem_primesOverFinset_iff hB _).mpr
    refine ⟨inferInstance, ?_⟩
    change P.LiesOver (Ideal.span {(q : ℤ)})
    rw [← he]
    exact Int.liesOver_span_absNorm P

/-- A summable majorant on rational primes bounds the corresponding
prime-ideal sum because each fiber has size at most the field degree. -/
private theorem summable_of_majorant (K : Type) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℝ) (v : ℕ → ℝ) (hw : ∀ P, 0 ≤ w P)
    (hv : ∀ q, 0 ≤ v q) (hs : Summable v)
    (major : ∀ (P : Ideal (𝓞 K)) [P.IsMaximal], w P ≤ v (rationalPrime P)) :
    Summable (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => w P.asIdeal) := by
  classical
  let D : ℝ := Module.finrank ℚ K
  apply summable_of_sum_le (c := D * ∑' q, v q) (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => hw P.asIdeal)
  intro U
  let T := U.image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hT (P) (hP : P ∈ T) : P.IsMaximal := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    infer_instance
  have him : ∑ P ∈ U, w P.asIdeal = ∑ P ∈ T, w P := by
    rw [Finset.sum_image IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn]
  change ∑ P ∈ U, w P.asIdeal ≤ _
  rw [him]
  let qs := T.image rationalPrime
  calc
    ∑ P ∈ T, w P = ∑ q ∈ qs, ∑ P ∈ T with rationalPrime P = q, w P :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem rationalPrime) w).symm
    _ ≤ ∑ q ∈ qs, D * v q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      let : P.IsMaximal := hT P hP
      let : NeZero P := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
      let q := rationalPrime P
      let F := T.filter (fun J => rationalPrime J = q)
      calc
        ∑ J ∈ F, w J ≤ ∑ _J ∈ F, v q := by
          apply Finset.sum_le_sum
          intro J hJ
          obtain ⟨hj, he⟩ := Finset.mem_filter.mp hJ
          let : J.IsMaximal := hT J hj
          exact he ▸ major J
        _ = (F.card : ℝ) * v q := by simp
        _ ≤ D * v q := by
          apply mul_le_mul_of_nonneg_right _ (hv q)
          dsimp only [D, F]
          exact_mod_cast fiber_bound T hT q (Nat.absNorm_under_prime P)
    _ = D * ∑ q ∈ qs, v q := (Finset.mul_sum ..).symm
    _ ≤ D * ∑' q, v q := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      exact hs.sum_le_tsum qs (fun q _ => hv q)

/-- Absolute convergence of the prime ideal series to the right of one. -/
theorem summable_norm_rpow (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (P.asIdeal.absNorm : ℝ)^(-s)) := by
  apply summable_of_majorant K (fun P => (P.absNorm : ℝ)^(-s)) (fun q => (q : ℝ)^(-s))
    (by intro P; positivity) (by intro q; positivity) (Real.summable_nat_rpow.mpr (by linarith))
  intro P hP
  let q := rationalPrime P
  let : NeZero P := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hq : q.Prime := Nat.absNorm_under_prime P
  let : P.LiesOver (Ideal.span {(q : ℤ)}) := Int.liesOver_span_absNorm P
  have he := Ideal.pow_inertiaDeg q P
  have hd : q ∣ P.absNorm := he ▸ dvd_pow_self q (Ideal.inertiaDeg_pos P ℤ).ne'
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq.pos) _ (by linarith)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne P))) hd

/-- Composite prime-ideal norms have a uniformly bounded reciprocal sum. -/
theorem composite_bound : ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ,
    ∀ T : Finset (Ideal (𝓞 K)), (∀ P ∈ T, P.IsMaximal ∧ ¬ P.absNorm.Prime) →
      ∑ P ∈ T, (P.absNorm : ℝ)⁻¹ ≤ C := by
  intro K _ _
  classical
  let D : ℝ := Module.finrank ℚ K
  let v (n : ℕ) := ((n : ℝ)^2)⁻¹
  have hs : Summable v := Real.summable_nat_pow_inv.mpr (by decide)
  refine ⟨D * ∑' n, v n, fun T hT => ?_⟩
  let w (P : Ideal (𝓞 K)) := (P.absNorm : ℝ)⁻¹
  let qs := T.image rationalPrime
  have hi (P) (hP : P ∈ T) : (rationalPrime P).Prime ∧ (rationalPrime P)^2 ≤ P.absNorm := by
    let : P.IsMaximal := (hT P hP).1
    exact square_le_norm P (hT P hP).2
  calc
    ∑ P ∈ T, w P = ∑ q ∈ qs, ∑ P ∈ T with rationalPrime P = q, w P :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem rationalPrime) w).symm
    _ ≤ ∑ q ∈ qs, D * v q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      let q := rationalPrime P
      have hqp : q.Prime := (hi P hP).1
      let F := T.filter (fun J => rationalPrime J = q)
      calc
        ∑ J ∈ F, w J ≤ ∑ _J ∈ F, v q := by
          apply Finset.sum_le_sum
          intro J hJ
          obtain ⟨hj, he⟩ := Finset.mem_filter.mp hJ
          have hle : q^2 ≤ J.absNorm := he ▸ (hi J hj).2
          apply inv_anti₀ (by exact_mod_cast pow_pos hqp.pos 2)
          exact_mod_cast hle
        _ = (F.card : ℝ) * v q := by simp
        _ ≤ D * v q := by
          apply mul_le_mul_of_nonneg_right _ (by dsimp [v]; positivity)
          dsimp only [D, F]
          exact_mod_cast fiber_bound T (fun J h => (hT J h).1) q hqp
    _ = D * ∑ q ∈ qs, v q := (Finset.mul_sum ..).symm
    _ ≤ D * ∑' n, v n := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      exact hs.sum_le_tsum qs (fun _ _ => by dsimp [v]; positivity)

end SunDegreeOne

/- Comparison of the prime ideal series with the logarithm of the
Dedekind zeta function, uniformly to the right of one. -/
namespace SunIdealZeta
open IsDedekindDomain NumberField Filter
open scoped nonZeroDivisors Topology
variable (K : Type) [Field K] [NumberField K]
private abbrev Ideals := (Ideal (𝓞 K))⁰
private abbrev Places := HeightOneSpectrum (𝓞 K)

noncomputable def idealSum (s : ℝ) := ∑' I : Ideals K, (I.val.absNorm : ℝ)^(-s)
noncomputable def primeSum (s : ℝ) := ∑' P : Places K, (P.asIdeal.absNorm : ℝ)^(-s)

open SunPrimeIdeal (prime_norm_gt_one encode power_summability)

private lemma half_bound {s : ℝ} (hs : 1 ≤ s) (P : Places K) : (P.asIdeal.absNorm : ℝ)^(-s) ≤ 1/2 := by
  have hn : (2 : ℝ) ≤ P.asIdeal.absNorm := by exact_mod_cast prime_norm_gt_one K P
  calc
    _ ≤ (P.asIdeal.absNorm : ℝ)^(-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    _ ≤ 1/2 := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hn

private lemma factor_weights (S : Finset (Places K × ℕ)) (s : ℝ) :
    (∏ z ∈ S, ((z.1.asIdeal.absNorm : ℝ)^(-s))^(z.2+1)) =
    (((∏ z ∈ S, z.1.asIdeal^(z.2+1)).absNorm : ℕ) : ℝ)^(-s) := by
  rw [map_prod, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (by intros; positivity)]
  apply Finset.prod_congr rfl
  intro z _
  rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  rw [mul_comm]

private lemma sum_finset_products_le {ι : Type} (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (h : Summable v) :
    (∑' S : Finset ι, ∏ z ∈ S, v z) ≤ Real.exp (∑' z, v z) := by
  classical
  apply Real.tsum_le_of_sum_le (fun S => Finset.prod_nonneg (fun i _ => hv i))
  intro T
  calc
    _ ≤ ∑ S ∈ (T.biUnion id).powerset, ∏ z ∈ S, v z :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => Finset.mem_powerset.mpr
        (Finset.subset_biUnion_of_mem id hS)) (fun S _ _ => Finset.prod_nonneg fun i _ => hv i)
    _ = ∏ i ∈ T.biUnion id, (1 + v i) := (Finset.prod_one_add _).symm
    _ ≤ _ := (Real.prod_one_add_le_exp_sum _ hv).trans
      (Real.exp_le_exp.mpr (h.sum_le_tsum _ (fun i _ => hv i)))

private lemma ideal_majorant {s : ℝ} (hs : 1 < s) :
    Summable (fun I : Ideals K => (I.val.absNorm : ℝ)^(-s)) ∧
    idealSum K s ≤ Real.exp (∑' z : Places K × ℕ, ((z.1.asIdeal.absNorm : ℝ)^(-s))^(z.2+1)) := by
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
  let v (z : Places K × ℕ) := w z.1 ^ (z.2+1)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have hv (z) : 0 ≤ v z := pow_nonneg (hw _) _
  have hs' := power_summability w hw (half_bound K hs.le) (SunDegreeOne.summable_norm_rpow K hs)
  have hf := summable_finsetProd_of_summable_nonneg hv hs'
  choose code hcode using encode K
  have hi : Function.Injective code := fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S : Finset (Places K × ℕ) => ∏ z ∈ S, z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have he (I) : (∏ z ∈ code I, v z) = (I.val.absNorm : ℝ)^(-s) := by
    rw [← hcode I]; exact factor_weights K _ s
  have ha := (hf.comp_injective hi).congr he
  refine ⟨ha, le_trans ?_ (sum_finset_products_le v hv hs')⟩
  exact Summable.tsum_le_tsum_of_inj (g := fun S : Finset (Places K × ℕ) => ∏ i ∈ S, v i) code hi
    (fun S _ => Finset.prod_nonneg fun i _ => hv i) (fun I => (he I).ge) ha hf

private noncomputable def squarefreeIdeal (S : Finset (Places K)) : Ideals K :=
  ⟨∏ P ∈ S, P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun P _ => P.ne_bot)⟩

private lemma squarefree_injective : Function.Injective (squarefreeIdeal K) := by
  have hd (S : Finset (Places K)) (P : Places K) : P.asIdeal ∣ (squarefreeIdeal K S).val ↔ P ∈ S := by
    constructor
    · intro h
      obtain ⟨Q, hQ, hd⟩ := (P.prime.dvd_finsetProd_iff _).mp h
      have he := P.prime.associated_of_dvd Q.prime hd
      rw [associated_eq_eq] at he
      exact (HeightOneSpectrum.asIdeal_injective he) ▸ hQ
    · exact Finset.dvd_prod_of_mem _
  intro S T he
  ext P
  rw [← hd, ← hd, he]

private lemma squarefree_bound {s : ℝ} (hs : 1 < s) (T : Finset (Places K)) :
    ∏ P ∈ T, (1 + (P.asIdeal.absNorm : ℝ)^(-s)) ≤ idealSum K s := by
  classical
  rw [Finset.prod_one_add]
  let w (I : Ideals K) := (I.val.absNorm : ℝ)^(-s)
  have hw (S : Finset (Places K)) :
      (∏ P ∈ S, (P.asIdeal.absNorm : ℝ)^(-s)) = w (squarefreeIdeal K S) := by
    dsimp [w, squarefreeIdeal]
    rw [map_prod, Nat.cast_prod]
    exact Real.finsetProd_rpow _ _ (by intros; positivity) _
  simp_rw [hw]
  rw [← Finset.sum_image (squarefree_injective K).injOn]
  exact (ideal_majorant K hs).1.sum_le_tsum _ (by intros; dsimp [w]; positivity)

private lemma square_bound {s : ℝ} (hs : 1 ≤ s) (P : Places K) :
    ((P.asIdeal.absNorm : ℝ)^(-s))^2 ≤ (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)) := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (prime_norm_gt_one K P).le
  · push_cast; linarith

private lemma ideal_pos {s : ℝ} (hs : 1 < s) : 0 < idealSum K s :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by simpa using squarefree_bound K hs ∅)

/-- The squarefree ideals supply the lower Euler-product estimate. -/
theorem primeSum_le_log_add {s : ℝ} (hs : 1 < s) :
    primeSum K s ≤ Real.log (idealSum K s) + primeSum K 2 := by
  apply (SunDegreeOne.summable_norm_rpow K hs).tsum_le_of_sum_le
  intro T
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have ht (P) : w P ≤ Real.log (1+w P) + (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)) := by
    have hl := Real.le_log_one_add_of_nonneg (hw P)
    have hq : w P - (w P)^2 ≤ 2*w P/(w P+2) := by
      apply (le_div_iff₀ (by linarith [hw P])).mpr
      nlinarith [sq_nonneg (w P), pow_nonneg (hw P) 3]
    linarith [square_bound K hs.le P]
  have hlog := Real.log_le_log (Finset.prod_pos (f := fun P => 1 + w P) (fun P _ => by linarith [hw P]))
    (squarefree_bound K hs T)
  rw [Real.log_prod (fun P _ => by linarith [hw P])] at hlog
  have hsum := Finset.sum_le_sum (s := T) (fun P _ => ht P)
  rw [Finset.sum_add_distrib] at hsum
  have hsq := (SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)).sum_le_tsum T (by intros; positivity)
  exact hsum.trans (add_le_add hlog hsq)

/-- Higher powers of prime ideals give a uniformly bounded contribution. -/
theorem log_le_primeSum_add {s : ℝ} (hs : 1 < s) :
    Real.log (idealSum K s) ≤ primeSum K s + 2 * primeSum K 2 := by
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have half := half_bound K hs.le
  have hpower := power_summability w hw half (SunDegreeOne.summable_norm_rpow K hs)
  have hh := Real.log_le_log (ideal_pos K hs) (ideal_majorant K hs).2
  rw [Real.log_exp, hpower.tsum_prod] at hh
  apply hh.trans
  have hsq := SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)
  have hmajor := (SunDegreeOne.summable_norm_rpow K hs).add (hsq.mul_left 2)
  change _ ≤ (∑' P, w P) + 2 * (∑' P : Places K, (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)))
  rw [← tsum_mul_left, ← Summable.tsum_add (SunDegreeOne.summable_norm_rpow K hs) (hsq.mul_left 2)]
  apply hpower.prod.tsum_le_tsum _ hmajor
  intro P
  have hp : w P ≤ 1/2 := half P
  have hgeo := (hasSum_geometric_of_lt_one (hw P) (lt_of_le_of_lt hp (by norm_num : (1:ℝ)/2 < 1))).mul_right (w P)
  change (∑' n : ℕ, w P ^ (n+1)) ≤ _
  simp only [pow_succ, hgeo.tsum_eq]
  have hadd : (1-w P)⁻¹*w P ≤ w P + 2*(w P)^2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (w P)) (show 0 ≤ 1-2*w P by linarith)]
  exact hadd.trans (by gcongr; exact square_bound K hs.le P)

/-- Evaluation of the real ideal-norm series agrees with mathlib's
Dedekind zeta function in the half-plane of absolute convergence. -/
theorem ofReal_idealSum {s : ℝ} (hs : 1 < s) :
    (idealSum K s : ℂ) = NumberField.dedekindZeta K s := by
  classical
  let ν (I : Ideals K) := I.val.absNorm
  let w (I : Ideals K) := (ν I : ℝ)^(-s)
  have hgroup := ((ideal_majorant K hs).1.hasSum.tsum_fiberwise ν).tsum_eq
  change (∑' n, ∑' I : ν ⁻¹' {n}, w I.val) = idealSum K s at hgroup
  rw [← hgroup, Complex.ofReal_tsum]
  unfold NumberField.dedekindZeta LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    have : IsEmpty (ν ⁻¹' {0}) := ⟨fun I =>
      (nonZeroDivisors.ne_zero I.val.prop) (Ideal.absNorm_eq_zero_iff.mp I.prop)⟩
    simp
  · let e : (ν ⁻¹' {n}) ≃ {P : Ideal (𝓞 K) // P.absNorm = n} :=
      { toFun := fun I => ⟨I.val.val, I.prop⟩
        invFun := fun P => ⟨⟨P.val, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
          hn (P.prop ▸ (by rw [h, map_zero] : P.val.absNorm = 0)))⟩, P.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he (I : ν ⁻¹' {n}) : w I.val = (n : ℝ)^(-s) := by
      change (ν I.val : ℝ)^(-s) = _
      rw [show ν I.val = n from I.prop]
    simp_rw [he]
    rw [tsum_const, nsmul_eq_mul, Nat.card_congr e, LSeries.term_of_ne_zero hn,
      Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _), div_eq_mul_inv]
    push_cast
    rfl

/-- The normalized logarithm of the ideal zeta series has a finite limit.
This is the logarithmic form of the class number formula. -/
theorem tendsto_log_idealSum_add_log :
    Tendsto (fun s : ℝ => Real.log (idealSum K s) + Real.log (s-1)) (𝓝[>] 1)
      (𝓝 (Real.log (NumberField.dedekindZeta_residue K))) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have ha : Tendsto (fun s : ℝ => (s-1)*idealSum K s) (𝓝[>] 1)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change ((s-1 : ℂ) * NumberField.dedekindZeta K s).re = _
    rw [← ofReal_idealSum K hs]
    simp
  apply (ha.log (NumberField.dedekindZeta_residue_ne_zero K)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.log_mul (sub_pos.mpr hs).ne' (ideal_pos K hs).ne', add_comm]

/-- For every number field, the prime ideal series differs from
log(1/(s-1)) by a bounded amount as s tends to one from the right. -/
theorem bounded_primeSum_add_log :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, |primeSum K s + Real.log (s-1)| ≤ C := by
  let r := Real.log (NumberField.dedekindZeta_residue K)
  have hl := tendsto_log_idealSum_add_log K
  have hu := hl.eventually_lt_const (show Real.log (NumberField.dedekindZeta_residue K) < r+1 by dsimp [r]; linarith)
  have hd := hl.eventually_const_lt (show r-1 < Real.log (NumberField.dedekindZeta_residue K) by dsimp [r]; linarith)
  refine ⟨|r|+1+2*primeSum K 2, ?_⟩
  filter_upwards [hu, hd, self_mem_nhdsWithin] with s hu hd hs
  apply abs_le.mpr
  have h₁ := primeSum_le_log_add K hs
  have h₂ := log_le_primeSum_add K hs
  have hp : 0 ≤ primeSum K 2 := tsum_nonneg (by intro P; positivity)
  exact ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩

end SunIdealZeta

/- The denominator used in mathlib's definition of number-field Dirichlet
density grows unboundedly at one. Positive density implies divergent
reciprocal norm sum. -/
namespace SunPrimeDensity
open NumberField IsDedekindDomain Filter Set
open scoped Topology
variable (K : Type) [Field K] [NumberField K]
private abbrev Places := HeightOneSpectrum (𝓞 K)
private theorem norm_pos (P : Places K) : 0 < (P.asIdeal.absNorm : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)

/-- The prime ideal zeta sum tends to infinity as its exponent approaches one
from above. -/
theorem tendsto_primeIdealZetaSum_atTop :
    Tendsto (fun s => (univ : Set (Places K)).primeIdealZetaSum s) (𝓝[>] 1) atTop := by
  classical
  apply tendsto_atTop.2
  intro C
  have hex : ∃ T : Finset (Places K), C < ∑ P ∈ T, (P.asIdeal.absNorm : ℝ)⁻¹ := by
    by_contra! h
    exact SunPrimeIdeal.not_summable_primes K (summable_of_sum_le (by intro P; positivity) h)
  obtain ⟨T, hT⟩ := hex
  have hlim : Tendsto (fun s : ℝ => ∑ P ∈ T, (P.asIdeal.absNorm : ℝ)^(-s))
      (𝓝[>] 1) (𝓝 (∑ P ∈ T, (P.asIdeal.absNorm : ℝ)⁻¹)) := by
    apply tendsto_finsetSum
    intro P _
    have h := ((Real.continuousAt_const_rpow (norm_pos K P).ne').comp (continuous_neg.continuousAt (x := (1 : ℝ)))).tendsto
    simpa only [Function.comp_def, Real.rpow_neg_one] using h.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (lt_mem_nhds hT), self_mem_nhdsWithin] with s h hs
  rw [Set.primeIdealZetaSum_def, tsum_univ (fun P : Places K => (P.asIdeal.absNorm : ℝ)^(-s))]
  exact h.le.trans ((SunDegreeOne.summable_norm_rpow K hs).sum_le_tsum T (by intros; positivity))

/-- Positive Dirichlet density forces divergence of the reciprocal norm sum. -/
theorem not_summable_of_pos_density (S : Set (Places K)) {δ : ℝ}
    (hδ : 0 < δ) (hS : S.HasDirichletDensity δ) :
    ¬ Summable (fun P : S => (P.val.asIdeal.absNorm : ℝ)⁻¹) := by
  intro h
  have hc : ∀ᶠ s in 𝓝[>] (1 : ℝ), S.primeIdealZetaSum s ≤ ∑' P : S, (P.val.asIdeal.absNorm : ℝ)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hle (P : S) : (P.val.asIdeal.absNorm : ℝ)^(-s) ≤ (P.val.asIdeal.absNorm : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.val.ne_bot))
      · exact neg_le_neg (le_of_lt hs)
    exact ((SunDegreeOne.summable_norm_rpow K hs).subtype S).tsum_le_tsum hle h
  have ht := (tendsto_primeIdealZetaSum_atTop K).atTop_mul_pos hδ hS
  have hden := (tendsto_primeIdealZetaSum_atTop K).eventually_gt_atTop 0
  have hc' : Tendsto S.primeIdealZetaSum (𝓝[>] 1) atTop := by
    apply ht.congr'
    filter_upwards [hden] with s hs
    exact mul_div_cancel₀ _ hs.ne'
  obtain ⟨_, hbig, hsmall⟩ := (hc'.eventually_gt_atTop (∑' P : S, (P.val.asIdeal.absNorm : ℝ)⁻¹) |>.and hc).exists
  exact hbig.not_ge hsmall

end SunPrimeDensity

/- The density of completely split primes in a relative Galois extension
of number fields, using the prime ideal density defined in mathlib. -/
namespace SunRelativeDensity
open NumberField IsDedekindDomain Filter Set
open scoped Topology
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private abbrev Places (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
private abbrev below (P : Places L) := P.under (𝓞 K)
def splitPrimes : Set (Places K) := {q | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧
    q.asIdeal.inertiaDegIn (𝓞 L) = 1}

omit [IsGalois K L] in
private lemma lies_of_below (P : Places L) (q : Places K) (h : below K L P = q) :
    P.asIdeal.LiesOver q.asIdeal := h ▸ (inferInstance : P.asIdeal.LiesOver (P.asIdeal.under (𝓞 K)))

private noncomputable def fibreEquiv (q : Places K) :
    ((below K L) ⁻¹' {q}) ≃ q.asIdeal.primesOver (𝓞 L) where
  toFun P := ⟨P.val.asIdeal, P.val.isPrime, lies_of_below K L P.val q P.prop⟩
  invFun Q := ⟨⟨Q.val, Q.prop.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q.prop⟩, by
    let : Q.val.LiesOver q.asIdeal := Q.prop.2
    exact HeightOneSpectrum.ext (Q.val.over_def q.asIdeal).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def fibreSum (q : Places K) (s : ℝ) : ℝ :=
  ∑' P : (below K L) ⁻¹' {q}, (P.val.asIdeal.absNorm : ℝ)^(-s)

private lemma fibre_eq (q : Places K) (s : ℝ) :
    fibreSum K L q s = (q.asIdeal.primesOver (𝓞 L)).ncard *
      (((q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)) : ℕ) : ℝ)^(-s)) := by
  have hnorm (P : (below K L) ⁻¹' {q}) :
      P.val.asIdeal.absNorm = q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)) := by
    let : P.val.asIdeal.LiesOver q.asIdeal := lies_of_below K L P.val q P.prop
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.val.asIdeal Gal(L/K),
      ← Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) P.val.asIdeal, Ideal.relNorm_eq_pow_of_isMaximal P.val.asIdeal q.asIdeal, map_pow]
  unfold fibreSum
  simp_rw [hnorm]
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (fibreEquiv K L q), Nat.card_coe_set_eq]

lemma fundamental (q : Places K) :
    (q.asIdeal.primesOver (𝓞 L)).ncard *
      (q.asIdeal.ramificationIdxIn (𝓞 L) * q.asIdeal.inertiaDegIn (𝓞 L)) = Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/K)

noncomputable def ramified : Set (Places K) := below K L ''
  {P : Places L | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)}

omit [IsGalois K L] in
lemma ramified_finite : (ramified K L).Finite :=
  (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L))).image _

lemma unramified (q : Places K) (h : q ∉ ramified K L) :
    q.asIdeal.ramificationIdxIn (𝓞 L) = 1 := by
  obtain ⟨P, hP, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal P Gal(L/K), Ideal.ramificationIdx_eq_one_iff]
  apply not_dvd_differentIdeal_iff.mp
  intro hd
  apply h
  let v : Places L := ⟨P, hP.isPrime, Ideal.ne_bot_of_mem_primesOver q.ne_bot ⟨hP.isPrime, hlo⟩⟩
  exact ⟨v, hd, HeightOneSpectrum.ext (P.over_def q.asIdeal).symm⟩

private noncomputable def term (s : ℝ) := (splitPrimes K L).indicator (fun q : Places K => (q.asIdeal.absNorm : ℝ)^(-s))
private noncomputable def error (q : Places K) : ℝ :=
  (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) +
    (ramified K L).indicator (fun _ => (1:ℝ)) q)

omit [IsGalois K L] in
private lemma error_nonneg (q : Places K) : 0 ≤ error K L q :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (Set.indicator_nonneg (by intros; norm_num) _))

omit [IsGalois K L] in
private lemma error_summable : Summable (error K L) := by
  have hfin : Summable ((ramified K L).indicator (fun _ => (1:ℝ))) := by
    apply summable_of_ne_finset_zero (s := (ramified_finite K L).toFinset)
    exact fun n hn => Set.indicator_of_notMem (by simpa using hn) _
  exact ((SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)).add hfin).mul_left _

private lemma local_bounds (q : Places K) {s : ℝ} (hs : 1 < s) :
    (Module.finrank K L : ℝ) * term K L s q ≤ fibreSum K L q s ∧
    fibreSum K L q s ≤ (Module.finrank K L : ℝ) * term K L s q + error K L q := by
  classical
  let D : ℝ := Module.finrank K L
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hq : 0 < q.asIdeal.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr q.ne_bot)
  let c := (q.asIdeal.primesOver (𝓞 L)).ncard
  let e := q.asIdeal.ramificationIdxIn (𝓞 L)
  let f := q.asIdeal.inertiaDegIn (𝓞 L)
  have he : c*(e*f) = Module.finrank K L := fundamental K L q
  have hpos : 0 < c*(e*f) := he ▸ Module.finrank_pos
  have hc : 0 < c := Nat.pos_of_mul_pos_right hpos
  have hef : 0 < e*f := Nat.pos_of_mul_pos_left hpos
  have hf : 0 < f := Nat.pos_of_mul_pos_left hef
  have hcd : (c : ℝ) ≤ D := by
    change (c : ℝ) ≤ (Module.finrank K L : ℝ)
    exact_mod_cast (he ▸ Nat.le_mul_of_pos_right c hef : c ≤ Module.finrank K L)
  rw [fibre_eq K L q]
  change D * term K L s q ≤ (c : ℝ) * ((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ∧ _
  by_cases hsplit : q ∈ splitPrimes K L
  · have he1 : e = 1 := hsplit.1
    have hf1 : f = 1 := hsplit.2
    have hce : (c : ℝ) = D := by
      dsimp only [D]
      exact_mod_cast (by simpa [he1, hf1] using he : c = Module.finrank K L)
    have ht : term K L s q = (q.asIdeal.absNorm : ℝ)^(-s) := Set.indicator_of_mem hsplit _
    change _ ∧ (c : ℝ)*((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ≤ D*term K L s q + error K L q
    rw [ht, hf1, pow_one, hce]
    exact ⟨le_rfl, le_add_of_nonneg_right (error_nonneg K L q)⟩
  · have ht : term K L s q = 0 := Set.indicator_of_notMem hsplit _
    change _ ∧ (c : ℝ)*((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ≤ D*term K L s q + error K L q
    rw [ht, mul_zero, zero_add]
    refine ⟨by positivity, ?_⟩
    apply (mul_le_mul_of_nonneg_right hcd (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ hD
    by_cases hb : q ∈ ramified K L
    · rw [Set.indicator_of_mem (show q ∈ (ramified K L) from hb)]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_pow _ _ hq
      · linarith
    · rw [Set.indicator_of_notMem (show q ∉ (ramified K L) from hb), add_zero]
      have h2 : 2 ≤ f := by
        by_contra! hn
        exact hsplit ⟨unramified K L q hb, (by omega : f = 1)⟩
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
      have hf2 : (2:ℝ) ≤ f := by exact_mod_cast h2
      nlinarith [mul_nonneg (show 0 ≤ (f:ℝ)-2 by linarith) (show 0 ≤ s-1 by linarith)]

/-- The zeta sum of the completely split prime ideals. -/
noncomputable def splitSum (s : ℝ) := ∑' q, term K L s q

private lemma compare {s : ℝ} (hs : 1 < s) :
    (Module.finrank K L : ℝ)*splitSum K L s ≤ SunIdealZeta.primeSum L s ∧
      SunIdealZeta.primeSum L s ≤ (Module.finrank K L : ℝ)*splitSum K L s + ∑' q, error K L q := by
  have hg := (SunDegreeOne.summable_norm_rpow L hs).hasSum.tsum_fiberwise (below K L)
  change HasSum (fun q => fibreSum K L q s) (SunIdealZeta.primeSum L s) at hg
  have ht : Summable (term K L s) := by
    apply (SunDegreeOne.summable_norm_rpow K hs).of_nonneg_of_le
    · exact Set.indicator_nonneg (by intros; positivity)
    · exact fun q => Set.indicator_le_self' (fun _ _ => by positivity) q
  have hd := ht.mul_left (Module.finrank K L : ℝ)
  rw [← hg.tsum_eq]
  unfold splitSum
  rw [← tsum_mul_left, ← hd.tsum_add (error_summable K L)]
  exact ⟨hd.tsum_le_tsum (fun q => (local_bounds K L q hs).1) hg.summable,
    hg.summable.tsum_le_tsum (fun q => (local_bounds K L q hs).2) (hd.add (error_summable K L))⟩

private lemma univ_sum (s : ℝ) :
    (univ : Set (Places K)).primeIdealZetaSum s = SunIdealZeta.primeSum K s := by
  exact tsum_univ (fun P : Places K => (P.asIdeal.absNorm : ℝ)^(-s))

/-- In a finite Galois extension of number fields, the primes of the base
field splitting completely have Dirichlet density 1/[L:K]. -/
theorem split_density : (splitPrimes K L).HasDirichletDensity (Module.finrank K L : ℝ)⁻¹ := by
  obtain ⟨A, hA⟩ := SunIdealZeta.bounded_primeSum_add_log K
  obtain ⟨B, hB⟩ := SunIdealZeta.bounded_primeSum_add_log L
  let D : ℝ := Module.finrank K L
  let E := ∑' q, error K L q
  let V (s : ℝ) := D*splitSum K L s - SunIdealZeta.primeSum K s
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 1, -A-B-E ≤ V s ∧ V s ≤ A+B := by
    filter_upwards [hA, hB, self_mem_nhdsWithin] with s ha hb hs
    obtain ⟨h₁,h₂⟩ := compare K L hs
    change D*splitSum K L s ≤ _ at h₁
    change _ ≤ D*splitSum K L s + E at h₂
    dsimp only [V]
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    constructor <;> linarith
  have hden : Tendsto (SunIdealZeta.primeSum K) (𝓝[>] 1) atTop := by
    exact (SunPrimeDensity.tendsto_primeIdealZetaSum_atTop K).congr (fun s => univ_sum K s)
  have ht := tendsto_bdd_div_atTop_nhds_zero (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hden
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have ht' := (ht.add_const 1).div_const D
  apply (show Tendsto _ _ (𝓝 D⁻¹) from by simpa using ht').congr'
  filter_upwards [hden.eventually_gt_atTop 0] with s hs
  rw [univ_sum, Set.primeIdealZetaSum_def, tsum_subtype (splitPrimes K L) (fun P : Places K => (P.asIdeal.absNorm : ℝ)^(-s))]
  change (V s / SunIdealZeta.primeSum K s + 1) / D = splitSum K L s / _
  dsimp [V]
  field_simp [hs.ne']
  ring

/-- Removing finitely many prime ideals preserves Dirichlet density. -/
theorem density_sdiff_finite (S F : Set (Places K)) {δ : ℝ} (hS : S.HasDirichletDensity δ)
    (hF : F.Finite) : (S \ F).HasDirichletDensity δ := by
  classical
  let A := S \ F
  let B := S ∩ F
  have hB : B.Finite := hF.subset (by exact Set.inter_subset_right)
  have hd : Disjoint A B := by dsimp [A, B]; exact Set.disjoint_left.mpr (by rintro p ⟨_,h⟩ ⟨_,hf⟩; exact h hf)
  have hu : A ∪ B = S := by dsimp [A, B]; ext p; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
  have he {s : ℝ} (hs : 1 < s) : A.primeIdealZetaSum s + B.primeIdealZetaSum s = S.primeIdealZetaSum s := by
    let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
    have ha (T : Set (Places K)) : Summable (T.indicator w) :=
      summable_subtype_iff_indicator.mp ((SunDegreeOne.summable_norm_rpow K hs).subtype T)
    have hsum (T : Set (Places K)) : T.primeIdealZetaSum s = ∑' P, T.indicator w P := tsum_subtype T w
    rw [hsum, hsum, hsum, ← (ha A).tsum_add (ha B), ← hu, Set.indicator_union_of_disjoint hd]
  have hden := SunPrimeDensity.tendsto_primeIdealZetaSum_atTop K
  have hb := tendsto_bdd_div_atTop_nhds_zero (b := (0:ℝ)) (B := (B.ncard : ℝ))
    (Eventually.of_forall (fun s => B.primeIdealZetaSum_nonneg s))
    (show ∀ᶠ s in 𝓝[>] (1:ℝ), B.primeIdealZetaSum s ≤ B.ncard from by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact B.primeIdealZetaSum_le_card_of_finite hB (by change 1 < s at hs; linarith)) hden
  apply (show Tendsto _ _ (𝓝 δ) from by simpa only [sub_zero] using hS.sub hb).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change S.primeIdealZetaSum s / _ - B.primeIdealZetaSum s / _ = A.primeIdealZetaSum s / _
  rw [← sub_div, ← he hs, add_sub_cancel_right]
/-- The order of a Frobenius lift is divisible by the residue degree. -/
theorem inertiaDeg_dvd_orderOf (p : Places K) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal]
    (σ : L ≃ₐ[K] L) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) ∣ orderOf σ := by
  classical
  let k := 𝓞 K ⧸ p.asIdeal
  let E := 𝓞 L ⧸ Q
  let : Field k := Ideal.Quotient.field p.asIdeal
  let : Field E := Ideal.Quotient.field Q
  let : Fintype k := Fintype.ofFinite _
  let F := FiniteField.frobeniusAlgHom k E
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Fintype.card k := by
    rw [← Q.over_def p.asIdeal]; exact Nat.card_eq_fintype_card
  have hstep (x : 𝓞 L) : Ideal.Quotient.mk Q (σ • x) = F (Ideal.Quotient.mk Q x) := by
    have h := hσ.mk_apply x
    rw [hcard] at h
    exact h
  have iter (n : ℕ) (x : 𝓞 L) :
      Ideal.Quotient.mk Q ((σ^n) • x) = (F^n) (Ideal.Quotient.mk Q x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hstep, ih, pow_succ']; rfl
  rw [Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal Q, ← FiniteField.orderOf_frobeniusAlgHom k E]
  apply orderOf_dvd_of_pow_eq_one
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa using (iter (orderOf σ) y).symm
end SunRelativeDensity

namespace SunCyclic
open NumberField IsDedekindDomain SunRelativeDensity
open scoped Pointwise

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

private abbrev Place (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)

private lemma stabilizer_le_iff_card {G : Type} [Group G] [Finite G] (D H : Subgroup G) :
    D ≤ H ↔ Nat.card D = Nat.card (D.subgroupOf H) := by
  constructor
  · exact fun h => (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv).symm
  · intro h
    have hle : D ⊓ H ≤ D := inf_le_left
    have hc : Nat.card (D.subgroupOf H) = Nat.card (D ⊓ H : Subgroup G) := by
      let e : D.subgroupOf H ≃ (D ⊓ H : Subgroup G) :=
        ⟨fun x => ⟨x.val.val, x.prop, x.val.prop⟩,
          fun x => ⟨⟨x.val, x.prop.2⟩, x.prop.1⟩, fun _ => rfl, fun _ => rfl⟩
      exact Nat.card_congr e
    exact inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge hle (h.trans hc).le)

private lemma stab_card (p : Place K) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
    Nat.card (MulAction.stabilizer Gal(L/K) Q) =
      Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) := by
  let : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field _
  rw [Ideal.card_stabilizer_eq p.asIdeal Q (G := Gal(L/K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(L/K)]

omit [IsAbelianGalois K L] in
private lemma card_restrict (H : Subgroup Gal(L/K)) (Q : Ideal (𝓞 L)) :
    Nat.card ((MulAction.stabilizer Gal(L/K) Q).subgroupOf H) =
      Nat.card (MulAction.stabilizer Gal(L/IntermediateField.fixedField H) Q) := by
  let e := IntermediateField.subgroupEquivAlgEquiv H
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.toEquiv
  intro g
  change g.val ∈ MulAction.stabilizer Gal(L/K) Q ↔ e g ∈ MulAction.stabilizer _ Q
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  rfl

/-- A prime splits in the fixed field exactly when its decomposition group
upstairs is contained in the fixing subgroup. -/
theorem split_iff (H : Subgroup Gal(L/K)) (p : Place K)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
    MulAction.stabilizer Gal(L/K) Q ≤ H ↔ p ∈ splitPrimes K (IntermediateField.fixedField H) := by
  let M := IntermediateField.fixedField H
  let q : Ideal (𝓞 M) := Q.under (𝓞 M)
  let : q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q q p.asIdeal
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let v : Place M := ⟨q, inferInstance,
    Ideal.ne_bot_of_mem_primesOver p.ne_bot ⟨inferInstanceAs q.IsPrime, inferInstanceAs (q.LiesOver p.asIdeal)⟩⟩
  rw [stabilizer_le_iff_card, card_restrict K L, stab_card K L p Q, stab_card M L v Q,
    Ideal.ramificationIdx_tower q Q, Ideal.inertiaDeg_tower q Q]
  change _ ↔ p.asIdeal.ramificationIdxIn (𝓞 M) = 1 ∧ p.asIdeal.inertiaDegIn (𝓞 M) = 1
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q Gal(M/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q Gal(M/K), mul_mul_mul_comm]
  have hpos := Nat.mul_pos (Q.ramificationIdx_pos (𝓞 M)) (Q.inertiaDeg_pos (𝓞 M))
  rw [mul_eq_right₀ hpos.ne']
  exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨h, h'⟩ => by rw [h,h',mul_one]⟩

end SunCyclic

namespace SunDistribution
open Filter NumberField IsDedekindDomain Set
open scoped Topology

/-- Invert the cumulative distribution on a finite partially ordered set.
Only finite sums of limits are needed. -/
private theorem invert {A : Type} [PartialOrder A] [Fintype A] [DecidableLE A]
    (f : A → ℝ → ℝ) (d : A → ℝ)
    (h : ∀ a : A, Tendsto (fun s => ∑ b with b ≤ a, f b s) (𝓝[>] 1)
      (𝓝 (∑ b with b ≤ a, d b))) :
    ∀ a, Tendsto (f a) (𝓝[>] 1) (𝓝 (d a)) := by
  classical
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let T := Finset.univ.filter (fun b => b ≤ a)
    have ha : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hs : Tendsto (fun s => ∑ b ∈ T.erase a, f b s) (𝓝[>] 1)
        (𝓝 (∑ b ∈ T.erase a, d b)) := by
      apply tendsto_finsetSum
      intro b hb
      obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hb
      exact ih b (lt_of_le_of_ne (Finset.mem_filter.mp hle).2 hne)
    have he (g : A → ℝ) : ∑ b ∈ T, g b - ∑ b ∈ T.erase a, g b = g a := by
      rw [← Finset.sum_erase_add _ g ha, add_sub_cancel_left]
    have ht := (h a).sub hs
    rw [he d] at ht
    exact ht.congr (fun s => he (fun b => f b s))

variable (K : Type) [Field K] [NumberField K]
private abbrev Place := HeightOneSpectrum (𝓞 K)

private theorem partition {A : Type} [Fintype A] [PartialOrder A] [DecidableLE A]
    (D : Place K → A) (a : A) {s : ℝ} (hs : 1 < s) :
    ∑ b with b ≤ a, primeIdealZetaSum {p : Place K | D p = b} s =
      primeIdealZetaSum {p : Place K | D p ≤ a} s := by
  classical
  let w (p : Place K) := (p.asIdeal.absNorm : ℝ)^(-s)
  have hid (S : Set (Place K)) : S.primeIdealZetaSum s = ∑' p, S.indicator w p :=
    tsum_subtype S w
  let F (b : A) := {p : Place K | D p = b}.indicator w
  have hsum (b : A) : Summable (F b) :=
    summable_subtype_iff_indicator.mp ((SunDegreeOne.summable_norm_rpow K hs).subtype _)
  simp_rw [hid]
  rw [← Summable.tsum_finsetSum (f := F) (fun b _ => hsum b)]
  apply tsum_congr
  intro p
  simp only [F, Set.indicator, Set.mem_ofPred_eq]
  rw [Finset.sum_ite_eq]
  simp

/-- If a random decomposition group has the same containment probabilities as
the group generated by a uniformly chosen element, then their point masses agree. -/
theorem exact_density {G : Type} [Group G] [Finite G]
    (D : Place K → Subgroup G)
    (h : ∀ H : Subgroup G, HasDirichletDensity {p : Place K | D p ≤ H}
      ((Nat.card H : ℝ) / Nat.card G)) (H : Subgroup G) :
    HasDirichletDensity {p : Place K | D p = H}
      ((Nat.card {g : G // Subgroup.zpowers g = H} : ℝ) / Nat.card G) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let d (J : Subgroup G) := (Nat.card {g : G // Subgroup.zpowers g = J} : ℝ) / Nat.card G
  let f (J : Subgroup G) (s : ℝ) := primeIdealZetaSum {p : Place K | D p = J} s /
    (Set.univ : Set (Place K)).primeIdealZetaSum s
  apply invert f d _ H
  intro J
  have hc : ∑ I with I ≤ J, d I = (Nat.card J : ℝ) / Nat.card G := by
    unfold d
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 2
    let S := Finset.univ.filter (fun g : G => g ∈ J)
    have he := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ.filter (· ≤ J))
      (g := Subgroup.zpowers) (fun g hg => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hg).2⟩) (fun _ => (1 : ℕ))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change _ = S.card
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hg => ⟨Subgroup.zpowers_le.mp (hg ▸ (Finset.mem_filter.mp hI).2), hg⟩, And.right⟩
  rw [hc]
  apply (h J).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [f]
  rw [← Finset.sum_div, partition K D J hs]
end SunDistribution

namespace SunCyclic
open NumberField IsDedekindDomain SunRelativeDensity

open scoped Pointwise

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

/-- There is a positive-density set of unramified primes where a Frobenius
element has order equal to the degree of the cyclic extension. -/
theorem full_order_density :
    ∃ (A : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ), 0 < δ ∧ A.HasDirichletDensity δ ∧
      ∀ p ∈ A, ∃ (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L), Q.IsMaximal ∧ Q.LiesOver p.asIdeal ∧
        IsArithFrobAt (𝓞 K) σ Q ∧ orderOf σ = Module.finrank K L := by
  classical
  let : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  let P := HeightOneSpectrum (𝓞 K)
  choose Q hQ hQP using fun p : P =>
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p.asIdeal
  let D (p : P) := MulAction.stabilizer Gal(L/K) (Q p)
  have cumulative (H : Subgroup Gal(L/K)) :
      Set.HasDirichletDensity {p : P | D p ≤ H} ((Nat.card H : ℝ) / Nat.card Gal(L/K)) := by
    let M := IntermediateField.fixedField H
    have hset : {p : P | D p ≤ H} = splitPrimes K M := by
      ext p
      let : (Q p).IsMaximal := hQ p
      let : (Q p).LiesOver p.asIdeal := hQP p
      exact split_iff K L H p (Q p)
    have hd : Nat.card Gal(L/K) = Module.finrank K M * Nat.card H := by
      rw [IsGalois.card_aut_eq_finrank, ← IntermediateField.finrank_fixedField_eq_card H]
      exact (Module.finrank_mul_finrank K M L).symm
    have hh : 0 < Nat.card H := Nat.card_pos
    have hr : (Nat.card H : ℝ) / Nat.card Gal(L/K) = (Module.finrank K M : ℝ)⁻¹ := by
      rw [hd, Nat.cast_mul]
      field_simp
    rw [hset, hr]
    exact split_density K M
  let G := {g : Gal(L/K) // Subgroup.zpowers g = ⊤}
  have gen : Nonempty G := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
    exact ⟨⟨g, top_unique fun x _ => hg x⟩⟩
  let δ := (Nat.card G : ℝ) / Nat.card Gal(L/K)
  have hδ : 0 < δ := by
    have hg : 0 < Nat.card G := Nat.card_pos
    dsimp only [δ]
    exact div_pos (by exact_mod_cast hg) (by exact_mod_cast (Nat.card_pos (α := Gal(L/K))))
  refine ⟨{p : P | D p = ⊤} \ ramified K L, δ, hδ, density_sdiff_finite K _ _
    (SunDistribution.exact_density K D cumulative ⊤) (ramified_finite K L), ?_⟩
  intro p hp
  let : (Q p).IsMaximal := hQ p
  let : (Q p).LiesOver p.asIdeal := hQP p
  let t := arithFrobAt (𝓞 K) Gal(L/K) (Q p)
  have ht : IsArithFrobAt (𝓞 K) t (Q p) := IsArithFrobAt.arithFrobAt _ _ _
  refine ⟨Q p, t, hQ p, hQP p, ht, Nat.dvd_antisymm ?_ ?_⟩
  · rw [← IsGalois.card_aut_eq_finrank K L]
    exact orderOf_dvd_natCard t
  have he := unramified K L p hp.2
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal (Q p) Gal(L/K)] at he
  have hcard := stab_card K L p (Q p)
  rw [show MulAction.stabilizer Gal(L/K) (Q p) = ⊤ from hp.1, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank K L, he, one_mul] at hcard
  rw [hcard]
  exact inertiaDeg_dvd_orderOf K L p (Q p) t ht

end SunCyclic

namespace SunGenerators
open NumberField
private lemma pick_prime {K : Type} [Field K] [NumberField K]
    (good : Ideal (𝓞 K) → Prop)
    (diverges : ∀ C : ℝ, ∃ S : Finset (Ideal (𝓞 K)), C < ∑ P ∈ S, (P.absNorm : ℝ)⁻¹ ∧
      ∀ P ∈ S, P.IsMaximal ∧ good P) (bad : Finset ℕ) :
    ∃ P : Ideal (𝓞 K), P.absNorm.Prime ∧ P.absNorm ∉ bad ∧ good P := by
  classical
  obtain ⟨C, hC⟩ := SunDegreeOne.composite_bound K
  let small := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) (bad.sup id)).toFinset
  let wt (P : Ideal (𝓞 K)) := (P.absNorm : ℝ)⁻¹
  obtain ⟨S, hlarge, hg⟩ := diverges (C + ∑ P ∈ small, wt P)
  by_contra! h
  have h₁ : ∑ P ∈ S \ small, wt P ≤ C := by
    apply hC
    intro P hP
    obtain ⟨hS, hs⟩ := Finset.mem_sdiff.mp hP
    refine ⟨(hg P hS).1, fun hp => ?_⟩
    apply hs
    change P ∈ (Ideal.finite_setOfPred_absNorm_le _).toFinset
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Finset.le_sup (f := id) (by
      by_contra hb
      exact h P hp hb (hg P hS).2)
  have h₂ : ∑ P ∈ S ∩ small, wt P ≤ ∑ P ∈ small, wt P :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; positivity)
  have he := Finset.sum_inter_add_sum_sdiff S small wt
  change C + ∑ P ∈ small, wt P < ∑ P ∈ S, wt P at hlarge
  linarith

/-- For any automorphism, a generator of the same cyclic subgroup
occurs as Frobenius outside every prescribed finite set of rational primes. -/
theorem generator_frobenius (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) (bad : Finset ℕ) :
    ∃ g : L ≃ₐ[ℚ] L, g ∈ Subgroup.zpowers σ ∧ orderOf g = orderOf σ ∧
      ∃ (p : ℕ) (hp : p.Prime), p ∉ bad ∧
        letI : Fact p.Prime := ⟨hp⟩
        ∃ r : 𝓞 L →+* AlgebraicClosure (ZMod p), ∀ a : 𝓞 L, r (g • a) = r a ^ p := by
  classical
  let H := Subgroup.zpowers σ
  let K := IntermediateField.fixedField H
  let e := IntermediateField.subgroupEquivAlgEquiv H
  have hd : Module.finrank K L = orderOf σ := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
  let : IsCyclic Gal(L/K) := isCyclic_of_surjective e e.surjective
  obtain ⟨A, δ, hδ, ha, hfull⟩ := SunCyclic.full_order_density K L
  have hn := SunPrimeDensity.not_summable_of_pos_density K A hδ ha
  let good (P : Ideal (𝓞 K)) := ∃ (Q : Ideal (𝓞 L)) (t : L ≃ₐ[K] L), Q.IsMaximal ∧
    Q.LiesOver P ∧ IsArithFrobAt (𝓞 K) t Q ∧ orderOf t = Module.finrank K L
  have big (C : ℝ) : ∃ S : Finset (Ideal (𝓞 K)), C < ∑ P ∈ S, (P.absNorm : ℝ)⁻¹ ∧
      ∀ P ∈ S, P.IsMaximal ∧ good P := by
    have hlarge : ∃ T : Finset A, C < ∑ P ∈ T, (P.val.asIdeal.absNorm : ℝ)⁻¹ := by
      by_contra! h
      exact hn (summable_of_sum_le (by intro P; positivity) h)
    obtain ⟨T, hT⟩ := hlarge
    let j (P : A) := P.val.asIdeal
    have hj : Function.Injective j := IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
    refine ⟨T.image j, ?_, ?_⟩
    · rwa [Finset.sum_image hj.injOn]
    · intro P hP
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
      exact ⟨inferInstanceAs x.val.asIdeal.IsMaximal, hfull x.val x.prop⟩
  obtain ⟨P, hp, hout, Q, t, hQ, hQP, ht, hord⟩ := pick_prime good big bad
  let g := e.symm t
  have heg : e g = t := e.apply_symm_apply t
  have hτ : IsArithFrobAt (𝓞 K) (e g) Q := heg ▸ ht
  have hgord : orderOf g.val = orderOf σ := by
    exact (orderOf_injective H.subtype Subtype.val_injective g).trans
      ((orderOf_injective e.toMonoidHom e.injective g).symm.trans ((congrArg orderOf heg).trans (hord.trans hd)))
  refine ⟨g.val, g.prop, hgord, P.absNorm, hp, hout, ?_⟩
  let : Fact P.absNorm.Prime := ⟨hp⟩
  have hnorm : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = P.absNorm := by
    rw [← Q.over_def P]; rfl
  have hmem : (P.absNorm : 𝓞 L) ∈ Q := by
    have hm : (P.absNorm : 𝓞 K) ∈ Q.under (𝓞 K) := (Q.over_def P) ▸ P.absNorm_mem
    change algebraMap (𝓞 K) (𝓞 L) _ ∈ Q at hm
    simpa using hm
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : CharP (𝓞 L ⧸ Q) P.absNorm := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  let : Algebra (ZMod P.absNorm) (𝓞 L ⧸ Q) := (ZMod.castHom (dvd_refl _) _).toAlgebra
  let j : (𝓞 L ⧸ Q) →ₐ[ZMod P.absNorm] AlgebraicClosure (ZMod P.absNorm) := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  have hx := hτ.mk_apply a
  rw [hnorm] at hx
  have hsame : e g • a = g.val • a := by
    apply Subtype.ext
    rfl
  change Ideal.Quotient.mk Q (e g • a) = _ at hx
  rw [hsame] at hx
  exact (congrArg j hx).trans (map_pow j _ _)

end SunGenerators

namespace SunPrimeSpecialization
open NumberField Polynomial
/-- A finite family of distinct algebraic numbers can be cleared of
denominators and stays distinct modulo every prime outside a finite set. -/
def GoodReduction : Prop := ∀ (L : Type) [Field L] [NumberField L] (A : Type) [Fintype A]
    (u : A ↪ L), ∃ (d : ℤ) (a : A → 𝓞 L) (bad : Finset ℕ),
    (∀ x, (a x : L) = d * u x) ∧ ∀ (p : ℕ) (hp : p.Prime), p ∉ bad →
    letI : Fact p.Prime := ⟨hp⟩
    ∀ r : 𝓞 L →+* AlgebraicClosure (ZMod p),
      (d : AlgebraicClosure (ZMod p)) ≠ 0 ∧ Function.Injective (r ∘ a)

/-- Evaluate the denominator-cleared equation in the integers before
sending it to a field where the denominator is invertible. -/
private lemma reduce_root {L E : Type} [Field L] [NumberField L] [Field E]
    (r : 𝓞 L →+* E) (P : ℤ[X]) (d : ℤ) (x : L) (a : 𝓞 L)
    (ha : (a : L) = d * x) (hx : P.eval₂ (Int.castRingHom L) x = 0)
    (hd : (d : E) ≠ 0) : P.eval₂ (Int.castRingHom E) (r a / d) = 0 := by
  let T := P.scaleRoots d
  have ht : T.eval₂ (Int.castRingHom (𝓞 L)) a = 0 := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [map_zero, hom_eval₂]
    rw [RingHom.ext_int ((algebraMap (𝓞 L) L).comp (Int.castRingHom (𝓞 L))) (Int.castRingHom L)]
    change (P.scaleRoots d).eval₂ (Int.castRingHom L) (a : L) = 0
    rw [ha]
    exact
      (scaleRoots_eval₂_eq_zero (s := d) (Int.castRingHom L) hx)
  have h := congrArg r ht
  rw [map_zero, hom_eval₂, RingHom.ext_int (r.comp _) (Int.castRingHom E)] at h
  have he := P.scaleRoots_eval₂_mul (Int.castRingHom E) (r a / d) d
  simp [hd, mul_div_cancel₀] at he
  exact (mul_eq_zero.mp (he.symm.trans h)).resolve_left (pow_ne_zero _ hd)

end SunPrimeSpecialization
open NumberField
open scoped nonZeroDivisors

namespace SunPrimeSpecialization.Tools

private lemma clearFamily {L A : Type} [Field L] [NumberField L] [Finite A] (u : A → L) :
    ∃ (d : ℤ), d ≠ 0 ∧ ∃ a : A → 𝓞 L, ∀ x, (a x : L) = d * u x := by
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 L) (nonZeroDivisors ℤ)) u
  choose a ha using h
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, a, fun x => ?_⟩
  simpa [Algebra.smul_def] using ha x

private lemma cast_ne_zero_above {p : ℕ} [Fact p.Prime] {d : ℤ} (hd : d ≠ 0)
    (hp : d.natAbs < p) : (d : AlgebraicClosure (ZMod p)) ≠ 0 := by
  have h : (d : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hnat : p ∣ d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat)
  simpa only [map_intCast, map_zero] using (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.ne h

end SunPrimeSpecialization.Tools

private theorem specialize : SunPrimeSpecialization.GoodReduction := by
  classical
  intro L _ _ A _ u
  obtain ⟨d, hd, a, ha⟩ := SunPrimeSpecialization.Tools.clearFamily u
  have ha_inj : Function.Injective a := by
    intro x y h
    have he := congrArg (fun z : 𝓞 L => (z : L)) h
    simp only [ha] at he
    exact u.injective (mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) he)
  -- Clearing all inverse differences gives a single integer that is nonzero
  -- in every residue field in which the elements must remain distinct.
  obtain ⟨c, hc, b, hb⟩ := SunPrimeSpecialization.Tools.clearFamily
    (fun t : A × A => ((a t.1 : L) - (a t.2 : L))⁻¹)
  refine ⟨d, a, Finset.Iic (max d.natAbs c.natAbs), ha, ?_⟩
  intro p hp hgood
  let : Fact p.Prime := ⟨hp⟩
  intro r
  have hbound : max d.natAbs c.natAbs < p := lt_of_not_ge (fun h => hgood (Finset.mem_Iic.mpr h))
  refine ⟨SunPrimeSpecialization.Tools.cast_ne_zero_above hd ((le_max_left _ _).trans_lt hbound), ?_⟩
  intro x y hxy
  by_contra hne
  have hdiff : (a x : L) - (a y : L) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (ha_inj (Subtype.ext he)))
  have heq : b (x,y) * (a x - a y) = (c : 𝓞 L) := by
    apply Subtype.ext
    change (b (x,y) : L) * ((a x : L) - (a y : L)) = c
    rw [hb]
    rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
  have he := congrArg r heq
  rw [map_mul, map_sub, show r (a x) = r (a y) from hxy, sub_self, mul_zero, map_intCast] at he
  exact SunPrimeSpecialization.Tools.cast_ne_zero_above hc ((le_max_right _ _).trans_lt hbound) he.symm

namespace SunPrimeSpecialization
open NumberField Polynomial
private lemma same_cyclic_group {G : Type} [Group G] [Finite G] {g t : G}
    (hg : g ∈ Subgroup.zpowers t) (ho : orderOf g = orderOf t) :
    Subgroup.zpowers g = Subgroup.zpowers t := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg)
  rw [Nat.card_zpowers, Nat.card_zpowers, ho]

/-- A transitive cyclic action on the roots gives irreducible reductions
of the same degree outside every prescribed finite set. -/
theorem cycle_irreducible_mod (P : ℤ[X]) (hpos : 0 < P.natDegree) (excluded : Finset ℕ) :
    let f := P.map (Int.castRingHom ℚ)
    f.Separable →
    (∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y) →
    ∃ p : ℕ, p.Prime ∧ p ∉ excluded ∧ ¬ (p : ℤ) ∣ P.leadingCoeff ∧
      Irreducible (P.map (Int.castRingHom (ZMod p))) := by
  classical
  intro f hsep hcycle
  obtain ⟨τ, hτ⟩ := hcycle
  let L := f.SplittingField
  let A := f.rootSet L
  have hgal : IsGalois ℚ f.SplittingField :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField)
      hsep
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := hgal
  obtain ⟨d, a, bad, ha, good⟩ := specialize L A ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨g, hg, ho, p, hp, hout, r, hr⟩ := SunGenerators.generator_frobenius L τ
    ((bad ∪ Finset.Iic P.leadingCoeff.natAbs) ∪ excluded)
  have havoid := (Finset.notMem_union.mp hout).2
  replace hout := (Finset.notMem_union.mp hout).1
  let σ : f.Gal := g
  have hsame : Subgroup.zpowers σ = Subgroup.zpowers τ := same_cyclic_group hg ho
  have hσ (x y : A) : ∃ j : ℕ, (σ ^ j) • x = y := by
    obtain ⟨j, hj⟩ := hτ x y
    have hj' : τ^j ∈ Subgroup.zpowers σ := hsame.symm ▸ (Subgroup.zpowers τ).pow_mem
      (Subgroup.mem_zpowers τ) j
    obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.mpr hj'
    exact ⟨k, (congrArg (fun t : f.Gal => t • x) hk).trans hj⟩
  let : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  let g := P.map (Int.castRingHom (ZMod p))
  obtain ⟨hd, hinj⟩ := good p hp (fun h => hout (Finset.mem_union_left _ h)) r
  let v (x : A) : E := r (a x) / d
  have hv : Function.Injective v := by
    intro x y h
    exact hinj ((div_left_inj' hd).mp h)
  have hroot (x : A) : aeval (v x) g = 0 := by
    have hx := (mem_rootSet.mp x.2).2
    change (aeval (x : L)) (P.map (Int.castRingHom ℚ)) = 0 at hx
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap ℚ L).comp _) (Int.castRingHom L)] at hx
    change aeval (v x) (P.map (Int.castRingHom (ZMod p))) = 0
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap (ZMod p) E).comp _) (Int.castRingHom E)]
    exact reduce_root r P d x (a x) (ha x) hx hd
  have step (x : A) : v (σ • x) = (v x)^p := by
    have hax : a (σ • x) = σ • a x := by
      apply Subtype.ext
      change (a (σ • x) : L) = σ (a x : L)
      rw [ha, ha, map_mul, map_intCast]
      rfl
    have hdp : (d : E)^p = d := by
      simpa only [map_pow, map_intCast] using congrArg (algebraMap (ZMod p) E) (ZMod.pow_card (d : ZMod p))
    simp only [v, hax, div_pow, hdp]
    exact congrArg (fun t : E => t / d) (hr (a x))
  have cardA : Fintype.card A = P.natDegree :=
    (card_rootSet_eq_natDegree hsep (SplittingField.splits f)).trans
      (natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ)
        from Int.cast_injective) P)
  obtain ⟨x⟩ : Nonempty A := Fintype.card_pos_iff.mp (cardA ▸ hpos)
  let m := minpoly (ZMod p) (v x)
  have hm : Irreducible m := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hz (y : A) : aeval (v y) m = 0 := by
    obtain ⟨i, rfl⟩ := hσ x y
    induction i with
    | zero => simpa only [pow_zero, one_smul] using minpoly.aeval (ZMod p) (v x)
    | succ i ih =>
      rw [pow_succ', mul_smul, step]
      let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E
      have he (t : E) : φ t = t^p := by
        simp [φ]
      rw [← he, aeval_algHom_apply φ, ih, map_zero]
  let w (y : A) : m.rootSet E := ⟨v y, mem_rootSet.mpr ⟨hm.ne_zero, hz y⟩⟩
  have hw : Function.Injective w := fun _ _ h => hv (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective w hw
  rw [cardA, Set.fintypeCard_eq_ncard] at hle
  have hmdeg := hle.trans (m.ncard_rootSet_le E)
  have hlc : ¬ (p : ℤ) ∣ P.leadingCoeff := by
    intro h
    have hP : P ≠ 0 := by rintro h; simp [h] at hpos
    have hn := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
    have hnat : p ∣ P.leadingCoeff.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact hout (Finset.mem_union_right _ (Finset.mem_Iic.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hnat)))
  have hlc' : (Int.castRingHom (ZMod p)) P.leadingCoeff ≠ 0 :=
    fun h => hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have heq : g.natDegree = P.natDegree := natDegree_map_eq_iff.mpr (Or.inl hlc')
  have hg : g ≠ 0 := by intro h; rw [h, natDegree_zero] at heq; omega
  have hdiv := minpoly.dvd (ZMod p) (v x) (hroot x)
  exact ⟨p, hp, havoid, hlc,
    (associated_of_dvd_of_natDegree_le hdiv hg (heq ▸ hmdeg)).irreducible hm⟩

end SunPrimeSpecialization

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2_H2_R1.H3 := by
  intro P hpos f hsep hcycle
  obtain ⟨p, hp, _, hlc, hi⟩ :=
    SunPrimeSpecialization.cycle_irreducible_mod P hpos ∅ hsep hcycle
  exact ⟨p, hp, hlc, hi⟩
