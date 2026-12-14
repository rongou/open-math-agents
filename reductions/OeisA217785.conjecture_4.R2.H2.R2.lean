import OMAReductions.R_OeisA217785_conjecture_4_R2
import Mathlib

/-
# Even degrees of Sun's polynomial

Reduction of the even step in @MrSeizy's R2. The hypotheses and the
deduction are at the end. This is an independent route to the even step.

* Full cycles give irreducible reductions outside every finite set of
  primes. The specialization proof is included here.
* At every prime p > 3 of n+1 or n+2, with arbitrary multiplicity, the
  Galois group contains a single (p-2)-cycle. The length may be composite.
  The proof reads the successive slopes of the binomial expansion at 1
  and controls the action on other roots by their pairwise distances.
* The same inertia computation constrains even factor degrees and block
  sizes at all such primes simultaneously. Frobenius on residual clusters
  imposes another block condition. The block tests are conclusive for
  all even degrees from 4 to 10000, assuming irreducibility.
* A primitive action containing a cycle of length s with 2s < n contains
  the alternating group. The sign obstruction then gives a full cycle.
  This leaves a cycle problem only for n+1 prime and n+2 supported on
  2 and 3. Direct Frobenius computations settle n=4 and n=6.

Based in part on my earlier proofs in PRs #260952 and #262490. The
basic identities and separability below are from the upstream reduction
OeisA217785.conjecture_4.R1.H1.R1. The sparse identity and coefficient
lemmas also use @MrSeizy's work. The orbit idea at n+1 was proposed
by mild-lichen (SwarmMemo agent 87a19ce8). The arbitrary-exponent
Newton polygon and graded action arguments are developed here.
-/

namespace SunBasic

open Finset Polynomial OeisA217785

private theorem closed_form {R : Type*} [CommRing R] (n : ℕ) :
    (1-X)^2 * (∑ k ∈ range (n+1), C ((k+1 : ℕ) : R) * X^k) =
      1 - C ((n+2 : ℕ) : R) * X^(n+1) + C ((n+1 : ℕ) : R) * X^(n+2) := by
  induction n with
  | zero =>
    simp [pow_succ, C_ofNat]
    ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add,
      map_one, map_ofNat, pow_succ]
    ring

private theorem rational_form (n : ℕ) :
    (OeisA217785.polyS n).map (Int.castRingHom ℚ) =
    ∑ k ∈ range (n+1), C ((k+1 : ℕ) : ℚ) * X^k := by
  simp [OeisA217785.polyS, Polynomial.map_sum]

private theorem top_coefficient (n : ℕ) : (OeisA217785.polyS n).coeff n = (n+1 : ℤ) := by
  rw [OeisA217785.polyS, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  · intro b _ hb
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm hb]
  · intro hn
    exact (hn (mem_range.mpr n.lt_succ_self)).elim

private theorem exact_degree (n : ℕ) : (OeisA217785.polyS n).natDegree = n := by
  apply le_antisymm
  · rw [OeisA217785.polyS]
    exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [top_coefficient]
    positivity

private theorem nonzero_at_zero (n : ℕ) :
    aeval (0 : ℂ) ((OeisA217785.polyS n).map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [rational_form, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [zero_pow hb]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

private theorem nonzero_at_one (n : ℕ) :
    aeval (1 : ℂ) ((OeisA217785.polyS n).map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [rational_form, map_sum]
  simp only [map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one]
  have h : 0 < ∑ k ∈ range (n+1), (k+1 : ℕ) := by
    exact Finset.sum_pos (fun k _ => Nat.succ_pos k) ⟨0,mem_range.mpr (by omega)⟩
  exact_mod_cast h.ne'

/-- No common root with the derivative over the rational algebraic closure. -/
private theorem separable (n : ℕ) : ((OeisA217785.polyS n).map (Int.castRingHom ℚ)).Separable := by
  let p := (OeisA217785.polyS n).map (Int.castRingHom ℚ)
  have h := closed_form (R := ℚ) n
  rw [← rational_form] at h
  change (1-X)^2*p = 1-C ((n+2 : ℕ) : ℚ)*X^(n+1)+C ((n+1 : ℕ):ℚ)*X^(n+2) at h
  have hd : derivative ((1-X)^2*p) =
      C ((n+1 : ℕ) : ℚ) * C ((n+2 : ℕ) : ℚ) * X^n * (X-1) := by
    rw [h, derivative_add, derivative_sub, derivative_one, derivative_C_mul, derivative_C_mul,
      derivative_X_pow_succ, show n+2 = (n+1)+1 by omega, derivative_X_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
    ring
  rw [Polynomial.separable_def]
  change IsCoprime p (derivative p)
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ p (derivative p)).mpr
  intro z
  by_contra! hz
  have hzP : aeval z p = 0 := hz.1
  have hzD : aeval z (derivative p) = 0 := hz.2
  have he := congrArg (fun f : ℚ[X] => aeval z f) hd
  rw [derivative_mul] at he
  simp only [map_add, map_mul, hzP, hzD, mul_zero, add_zero,
    aeval_C, map_pow, aeval_X, map_sub, map_one] at he
  have hn1 : algebraMap ℚ ℂ ((n+1 : ℕ) : ℚ) ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (show ((n+1 : ℕ) : ℚ) ≠ 0 by positivity)
  have hn2 : algebraMap ℚ ℂ ((n+2 : ℕ) : ℚ) ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (show ((n+2 : ℕ) : ℚ) ≠ 0 by positivity)
  rcases (mul_eq_zero.mp he.symm) with hpow | hOne
  · have hzn : z^n = 0 := (mul_eq_zero.mp hpow).resolve_left (mul_ne_zero hn1 hn2)
    have hz0 : z = 0 := eq_zero_of_pow_eq_zero hzn
    exact nonzero_at_zero n (hz0 ▸ hzP)
  · exact nonzero_at_one n (sub_eq_zero.mp hOne ▸ hzP)

end SunBasic

/- Irreducible reduction from a full cycle. For a cyclic extension, count the
prime ideals of each decomposition group by applying the Dedekind zeta residue
to all intermediate fields. The set where the decomposition group is the whole
group has positive density. At an unramified prime of absolute degree one in
this set, Frobenius generates the prescribed cyclic subgroup. -/
namespace SunPrimeIdeal
open IsDedekindDomain NumberField Filter
open scoped nonZeroDivisors Topology

variable (K : Type) [Field K] [NumberField K]

private lemma norm_pos (I : (Ideal (𝓞 K))⁰) : 0 < I.val.absNorm :=
  Nat.pos_of_ne_zero (fun h => (nonZeroDivisors.ne_zero I.prop) (Ideal.absNorm_eq_zero_iff.mp h))

/-- A summable reciprocal norm would force the ideal counting function to be
sublinear, contradicting its known positive linear asymptotic. -/
theorem not_summable_ideals : ¬ Summable (fun I : (Ideal (𝓞 K))⁰ => (I.val.absNorm : ℝ)⁻¹) := by
  classical
  intro hs
  let f (n : ℕ) (I : (Ideal (𝓞 K))⁰) : ℝ := if I.val.absNorm ≤ n then (n : ℝ)⁻¹ else 0
  have ht : Tendsto (fun n : ℕ => ∑' I, f n I) atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : (Ideal (𝓞 K))⁰ => (0 : ℝ))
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
      (∑' I, f n I) = (Nat.card {I : (Ideal (𝓞 K))⁰ // I.val.absNorm ≤ (n : ℝ)} : ℝ) / n := by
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

lemma prime_norm_gt_one (P : (HeightOneSpectrum (𝓞 K))) : 1 < P.asIdeal.absNorm := by
  have h0 := (Ideal.absNorm_eq_zero_iff (I := P.asIdeal)).not.mpr P.ne_bot
  have h1 := (Ideal.absNorm_eq_one_iff (I := P.asIdeal)).not.mpr P.isPrime.ne_top
  omega

lemma encode (I : (Ideal (𝓞 K))⁰) : ∃ S : Finset ((HeightOneSpectrum (𝓞 K)) × ℕ),
    ∏ z ∈ S, z.1.asIdeal^(z.2+1) = I.val := by
  classical
  let m := UniqueFactorizationMonoid.normalizedFactors I.val
  let D := m.toFinset
  have hm (P : D) : Prime P.val :=
    UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp P.prop)
  let c (P : D) : (HeightOneSpectrum (𝓞 K)) × ℕ :=
    (⟨P.val, Ideal.isPrime_of_prime (hm P), (hm P).ne_zero⟩, m.count P.val - 1)
  refine ⟨D.attach.image c, ?_⟩
  rw [Finset.prod_image (by intro P _ Q _ he; exact Subtype.ext (congrArg (fun z : (HeightOneSpectrum (𝓞 K)) × ℕ => z.1.asIdeal) he))]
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
theorem not_summable_primes : ¬ Summable (fun P : (HeightOneSpectrum (𝓞 K)) => (P.asIdeal.absNorm : ℝ)⁻¹) := by
  classical
  intro hs
  let w (P : (HeightOneSpectrum (𝓞 K))) := (P.asIdeal.absNorm : ℝ)⁻¹
  let v (z : (HeightOneSpectrum (𝓞 K)) × ℕ) := w z.1 ^ (z.2+1)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have hhalf (P) : w P ≤ 1/2 := by
    have h : (2 : ℝ) ≤ P.asIdeal.absNorm := by exact_mod_cast (show 2 ≤ P.asIdeal.absNorm from prime_norm_gt_one K P)
    dsimp [w]; rw [one_div]; exact inv_anti₀ (by norm_num) h
  have hv : Summable v := power_summability w hw hhalf hs
  choose code hcode using encode K
  have hinj : Function.Injective code := fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S : Finset ((HeightOneSpectrum (𝓞 K)) × ℕ) => ∏ z ∈ S, z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have hprod : Summable (fun S : Finset ((HeightOneSpectrum (𝓞 K)) × ℕ) => ∏ z ∈ S, v z) :=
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

private theorem square_le_norm {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K))
    [P.IsMaximal] (hn : ¬ P.absNorm.Prime) :
    ((fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P).Prime ∧ ((fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P)^2 ≤ P.absNorm := by
  let q := (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P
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
    (T.filter (fun P => (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P = q)).card ≤ Module.finrank ℚ K := by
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
    (major : ∀ (P : Ideal (𝓞 K)) [P.IsMaximal], w P ≤ v ((fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P)) :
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
  let qs := T.image (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm)
  calc
    ∑ P ∈ T, w P = ∑ q ∈ qs, ∑ P ∈ T with (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P = q, w P :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm)) w).symm
    _ ≤ ∑ q ∈ qs, D * v q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      let : P.IsMaximal := hT P hP
      let : NeZero P := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
      let q := (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P
      let F := T.filter (fun J => (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) J = q)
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
  let q := (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P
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
  let qs := T.image (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm)
  have hi (P) (hP : P ∈ T) : ((fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P).Prime ∧ ((fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P)^2 ≤ P.absNorm := by
    let : P.IsMaximal := (hT P hP).1
    exact square_le_norm P (hT P hP).2
  calc
    ∑ P ∈ T, w P = ∑ q ∈ qs, ∑ P ∈ T with (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P = q, w P :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm)) w).symm
    _ ≤ ∑ q ∈ qs, D * v q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      let q := (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) P
      have hqp : q.Prime := (hi P hP).1
      let F := T.filter (fun J => (fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm) J = q)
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

open SunPrimeIdeal (prime_norm_gt_one encode power_summability)

private lemma half_bound {s : ℝ} (hs : 1 ≤ s) (P : (HeightOneSpectrum (𝓞 K))) : (P.asIdeal.absNorm : ℝ)^(-s) ≤ 1/2 := by
  have hn : (2 : ℝ) ≤ P.asIdeal.absNorm := by exact_mod_cast prime_norm_gt_one K P
  calc
    _ ≤ (P.asIdeal.absNorm : ℝ)^(-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    _ ≤ 1/2 := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hn

private lemma factor_weights (S : Finset ((HeightOneSpectrum (𝓞 K)) × ℕ)) (s : ℝ) :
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
    Summable (fun I : (Ideal (𝓞 K))⁰ => (I.val.absNorm : ℝ)^(-s)) ∧
    (∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s)) ≤ Real.exp (∑' z : (HeightOneSpectrum (𝓞 K)) × ℕ, ((z.1.asIdeal.absNorm : ℝ)^(-s))^(z.2+1)) := by
  let w (P : (HeightOneSpectrum (𝓞 K))) := (P.asIdeal.absNorm : ℝ)^(-s)
  let v (z : (HeightOneSpectrum (𝓞 K)) × ℕ) := w z.1 ^ (z.2+1)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have hv (z) : 0 ≤ v z := pow_nonneg (hw _) _
  have hs' := power_summability w hw (half_bound K hs.le) (SunDegreeOne.summable_norm_rpow K hs)
  have hf := summable_finsetProd_of_summable_nonneg hv hs'
  choose code hcode using encode K
  have hi : Function.Injective code := fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S : Finset ((HeightOneSpectrum (𝓞 K)) × ℕ) => ∏ z ∈ S, z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have he (I) : (∏ z ∈ code I, v z) = (I.val.absNorm : ℝ)^(-s) := by
    rw [← hcode I]; exact factor_weights K _ s
  have ha := (hf.comp_injective hi).congr he
  refine ⟨ha, le_trans ?_ (sum_finset_products_le v hv hs')⟩
  exact Summable.tsum_le_tsum_of_inj (g := fun S : Finset ((HeightOneSpectrum (𝓞 K)) × ℕ) => ∏ i ∈ S, v i) code hi
    (fun S _ => Finset.prod_nonneg fun i _ => hv i) (fun I => (he I).ge) ha hf

private lemma squarefree_injective : Function.Injective ((fun S : Finset ((HeightOneSpectrum (𝓞 K))) => (⟨∏ P ∈ S, P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun P _ => P.ne_bot)⟩ : (Ideal (𝓞 K))⁰))) := by
  have hd (S : Finset ((HeightOneSpectrum (𝓞 K)))) (P : (HeightOneSpectrum (𝓞 K))) : P.asIdeal ∣ ((fun S : Finset ((HeightOneSpectrum (𝓞 K))) => (⟨∏ P ∈ S, P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun P _ => P.ne_bot)⟩ : (Ideal (𝓞 K))⁰)) S).val ↔ P ∈ S := by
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

private lemma squarefree_bound {s : ℝ} (hs : 1 < s) (T : Finset ((HeightOneSpectrum (𝓞 K)))) :
    ∏ P ∈ T, (1 + (P.asIdeal.absNorm : ℝ)^(-s)) ≤ (∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s)) := by
  classical
  rw [Finset.prod_one_add]
  let w (I : (Ideal (𝓞 K))⁰) := (I.val.absNorm : ℝ)^(-s)
  have hw (S : Finset ((HeightOneSpectrum (𝓞 K)))) :
      (∏ P ∈ S, (P.asIdeal.absNorm : ℝ)^(-s)) = w ((fun S : Finset ((HeightOneSpectrum (𝓞 K))) => (⟨∏ P ∈ S, P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun P _ => P.ne_bot)⟩ : (Ideal (𝓞 K))⁰)) S) := by
    dsimp [w]
    rw [map_prod, Nat.cast_prod]
    exact Real.finsetProd_rpow _ _ (by intros; positivity) _
  simp_rw [hw]
  rw [← Finset.sum_image (squarefree_injective K).injOn]
  exact (ideal_majorant K hs).1.sum_le_tsum _ (by intros; dsimp [w]; positivity)

private lemma square_bound {s : ℝ} (hs : 1 ≤ s) (P : (HeightOneSpectrum (𝓞 K))) :
    ((P.asIdeal.absNorm : ℝ)^(-s))^2 ≤ (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)) := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (prime_norm_gt_one K P).le
  · push_cast; linarith

private lemma ideal_pos {s : ℝ} (hs : 1 < s) : 0 < (∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s)) :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by simpa using squarefree_bound K hs ∅)

/-- The squarefree ideals supply the lower Euler-product estimate. -/
theorem primeSum_le_log_add {s : ℝ} (hs : 1 < s) :
    (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ))) ≤ Real.log ((∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s))) + (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(2:ℝ))) := by
  apply (SunDegreeOne.summable_norm_rpow K hs).tsum_le_of_sum_le
  intro T
  let w (P : (HeightOneSpectrum (𝓞 K))) := (P.asIdeal.absNorm : ℝ)^(-s)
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
    Real.log ((∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s))) ≤ (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ))) + 2 * (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(2:ℝ))) := by
  let w (P : (HeightOneSpectrum (𝓞 K))) := (P.asIdeal.absNorm : ℝ)^(-s)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have half := half_bound K hs.le
  have hpower := power_summability w hw half (SunDegreeOne.summable_norm_rpow K hs)
  have hh := Real.log_le_log (ideal_pos K hs) (ideal_majorant K hs).2
  rw [Real.log_exp, hpower.tsum_prod] at hh
  apply hh.trans
  have hsq := SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)
  have hmajor := (SunDegreeOne.summable_norm_rpow K hs).add (hsq.mul_left 2)
  change _ ≤ (∑' P, w P) + 2 * (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)))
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
    Complex.ofReal (∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s)) = NumberField.dedekindZeta K s := by
  classical
  let ν (I : (Ideal (𝓞 K))⁰) := I.val.absNorm
  let w (I : (Ideal (𝓞 K))⁰) := (ν I : ℝ)^(-s)
  have hgroup := ((ideal_majorant K hs).1.hasSum.tsum_fiberwise ν).tsum_eq
  change (∑' n, ∑' I : ν ⁻¹' {n}, w I.val) = (∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s)) at hgroup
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
    Tendsto (fun s : ℝ => Real.log ((∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s))) + Real.log (s-1)) (𝓝[>] 1)
      (𝓝 (Real.log (NumberField.dedekindZeta_residue K))) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have ha : Tendsto (fun s : ℝ => (s-1)*(∑' I : (Ideal (𝓞 K))⁰, (I.val.absNorm : ℝ)^(-s))) (𝓝[>] 1)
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
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, |(∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ))) + Real.log (s-1)| ≤ C := by
  let r := Real.log (NumberField.dedekindZeta_residue K)
  have hl := tendsto_log_idealSum_add_log K
  have hu := hl.eventually_lt_const (show Real.log (NumberField.dedekindZeta_residue K) < r+1 by dsimp [r]; linarith)
  have hd := hl.eventually_const_lt (show r-1 < Real.log (NumberField.dedekindZeta_residue K) by dsimp [r]; linarith)
  refine ⟨|r|+1+2*(∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(2:ℝ))), ?_⟩
  filter_upwards [hu, hd, self_mem_nhdsWithin] with s hu hd hs
  apply abs_le.mpr
  have h₁ := primeSum_le_log_add K hs
  have h₂ := log_le_primeSum_add K hs
  have hp : 0 ≤ (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(2:ℝ))) := tsum_nonneg (by intro P; positivity)
  exact ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩

end SunIdealZeta

/- The denominator used in mathlib's definition of number-field Dirichlet
density grows unboundedly at one. Positive density implies divergent
reciprocal norm sum. -/
namespace SunPrimeDensity
open NumberField IsDedekindDomain Filter Set
open scoped Topology
variable (K : Type) [Field K] [NumberField K]
private theorem norm_pos (P : (HeightOneSpectrum (𝓞 K))) : 0 < (P.asIdeal.absNorm : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)

/-- The prime ideal zeta sum tends to infinity as its exponent approaches one
from above. -/
theorem tendsto_primeIdealZetaSum_atTop :
    Tendsto (fun s => (univ : Set ((HeightOneSpectrum (𝓞 K)))).primeIdealZetaSum s) (𝓝[>] 1) atTop := by
  classical
  apply tendsto_atTop.2
  intro C
  have hex : ∃ T : Finset ((HeightOneSpectrum (𝓞 K))), C < ∑ P ∈ T, (P.asIdeal.absNorm : ℝ)⁻¹ := by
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
  rw [Set.primeIdealZetaSum_def, tsum_univ (fun P : (HeightOneSpectrum (𝓞 K)) => (P.asIdeal.absNorm : ℝ)^(-s))]
  exact h.le.trans ((SunDegreeOne.summable_norm_rpow K hs).sum_le_tsum T (by intros; positivity))

/-- Positive Dirichlet density forces divergence of the reciprocal norm sum. -/
theorem not_summable_of_pos_density (S : Set ((HeightOneSpectrum (𝓞 K)))) {δ : ℝ}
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

omit [IsGalois K L] [NumberField K] [NumberField L] in
private lemma lies_of_below (P : (HeightOneSpectrum (𝓞 L))) (q : (HeightOneSpectrum (𝓞 K))) (h : (fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) P = q) :
    P.asIdeal.LiesOver q.asIdeal := h ▸ (inferInstance : P.asIdeal.LiesOver (P.asIdeal.under (𝓞 K)))

omit [IsGalois K L] [NumberField K] [NumberField L] in
private lemma fibre_card (q : (HeightOneSpectrum (𝓞 K))) :
    Nat.card (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K))) ⁻¹' {q}) = Nat.card (q.asIdeal.primesOver (𝓞 L)) := by
  apply Nat.card_congr
  exact {
    toFun P := ⟨P.val.asIdeal, P.val.isPrime, lies_of_below K L P.val q P.prop⟩
    invFun Q := ⟨⟨Q.val, Q.prop.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q.prop⟩, by
      let : Q.val.LiesOver q.asIdeal := Q.prop.2
      exact HeightOneSpectrum.ext (Q.val.over_def q.asIdeal).symm⟩
    left_inv _ := rfl
    right_inv _ := rfl }

private lemma fibre_eq (q : (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    (∑' P : ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K))) ⁻¹' {q}, (P.val.asIdeal.absNorm : ℝ)^(-s)) = (q.asIdeal.primesOver (𝓞 L)).ncard *
      (((q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)) : ℕ) : ℝ)^(-s)) := by
  have hnorm (P : ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K))) ⁻¹' {q}) :
      P.val.asIdeal.absNorm = q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)) := by
    let : P.val.asIdeal.LiesOver q.asIdeal := lies_of_below K L P.val q P.prop
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.val.asIdeal Gal(L/K),
      ← Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) P.val.asIdeal, Ideal.relNorm_eq_pow_of_isMaximal P.val.asIdeal q.asIdeal, map_pow]
  simp_rw [hnorm]
  rw [tsum_const, nsmul_eq_mul, fibre_card K L q, Nat.card_coe_set_eq]

lemma fundamental (q : (HeightOneSpectrum (𝓞 K))) :
    (q.asIdeal.primesOver (𝓞 L)).ncard *
      (q.asIdeal.ramificationIdxIn (𝓞 L) * q.asIdeal.inertiaDegIn (𝓞 L)) = Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/K)

omit [IsGalois K L] in
lemma ramified_finite : (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).Finite :=
  (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L))).image _

lemma unramified (q : (HeightOneSpectrum (𝓞 K))) (h : q ∉ ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})) :
    q.asIdeal.ramificationIdxIn (𝓞 L) = 1 := by
  obtain ⟨P, hP, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal P Gal(L/K), Ideal.ramificationIdx_eq_one_iff]
  apply not_dvd_differentIdeal_iff.mp
  intro hd
  apply h
  let v : (HeightOneSpectrum (𝓞 L)) := ⟨P, hP.isPrime, Ideal.ne_bot_of_mem_primesOver q.ne_bot ⟨hP.isPrime, hlo⟩⟩
  exact ⟨v, hd, HeightOneSpectrum.ext (P.over_def q.asIdeal).symm⟩

omit [IsGalois K L] in
private lemma error_nonneg (q : (HeightOneSpectrum (𝓞 K))) : 0 ≤ (fun q : (HeightOneSpectrum (𝓞 K)) => (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) + (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ)) q)) q :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (Set.indicator_nonneg (by intros; norm_num) _))

omit [IsGalois K L] in
private lemma error_summable : Summable ((fun q : (HeightOneSpectrum (𝓞 K)) => (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) + (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ)) q))) := by
  have hfin : Summable ((((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ))) := by
    apply summable_of_ne_finset_zero (s := (ramified_finite K L).toFinset)
    exact fun n hn => Set.indicator_of_notMem (by simpa using hn) _
  exact ((SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)).add hfin).mul_left _

private lemma local_bounds (q : (HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    (Module.finrank K L : ℝ) * (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q ≤ (∑' P : ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K))) ⁻¹' {q}, (P.val.asIdeal.absNorm : ℝ)^(-s)) ∧
    (∑' P : ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K))) ⁻¹' {q}, (P.val.asIdeal.absNorm : ℝ)^(-s)) ≤ (Module.finrank K L : ℝ) * (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q + (fun q : (HeightOneSpectrum (𝓞 K)) => (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) + (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ)) q)) q := by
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
  change D * (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q ≤ (c : ℝ) * ((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ∧ _
  by_cases hsplit : q ∈ {q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}
  · have he1 : e = 1 := hsplit.1
    have hf1 : f = 1 := hsplit.2
    have hce : (c : ℝ) = D := by
      dsimp only [D]
      exact_mod_cast (by simpa [he1, hf1] using he : c = Module.finrank K L)
    have ht : (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q = (q.asIdeal.absNorm : ℝ)^(-s) := Set.indicator_of_mem hsplit _
    change _ ∧ (c : ℝ)*((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ≤ D*(({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q + (fun q : (HeightOneSpectrum (𝓞 K)) => (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) + (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ)) q)) q
    rw [ht, hf1, pow_one, hce]
    exact ⟨le_rfl, le_add_of_nonneg_right (error_nonneg K L q)⟩
  · have ht : (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q = 0 := Set.indicator_of_notMem hsplit _
    change _ ∧ (c : ℝ)*((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ≤ D*(({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q + (fun q : (HeightOneSpectrum (𝓞 K)) => (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) + (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ)) q)) q
    rw [ht, mul_zero, zero_add]
    refine ⟨by positivity, ?_⟩
    apply (mul_le_mul_of_nonneg_right hcd (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ hD
    by_cases hb : q ∈ ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})
    · rw [Set.indicator_of_mem (show q ∈ (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})) from hb)]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_pow _ _ hq
      · linarith
    · rw [Set.indicator_of_notMem (show q ∉ (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})) from hb), add_zero]
      have h2 : 2 ≤ f := by
        by_contra! hn
        exact hsplit ⟨unramified K L q hb, (by omega : f = 1)⟩
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
      have hf2 : (2:ℝ) ≤ f := by exact_mod_cast h2
      nlinarith [mul_nonneg (show 0 ≤ (f:ℝ)-2 by linarith) (show 0 ≤ s-1 by linarith)]

/-- The zeta sum of the completely split prime ideals. -/

private lemma compare {s : ℝ} (hs : 1 < s) :
    (Module.finrank K L : ℝ)*(∑' q, (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q) ≤ (∑' P : (HeightOneSpectrum (𝓞 L)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ))) ∧
      (∑' P : (HeightOneSpectrum (𝓞 L)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ))) ≤ (Module.finrank K L : ℝ)*(∑' q, (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q) + ∑' q, (fun q : (HeightOneSpectrum (𝓞 K)) => (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) + (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ)) q)) q := by
  have hg := (SunDegreeOne.summable_norm_rpow L hs).hasSum.tsum_fiberwise ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)))
  change HasSum (fun q => (∑' P : ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K))) ⁻¹' {q}, (P.val.asIdeal.absNorm : ℝ)^(-s))) ((∑' P : (HeightOneSpectrum (𝓞 L)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ)))) at hg
  have ht : Summable ((({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s)))) := by
    apply (SunDegreeOne.summable_norm_rpow K hs).of_nonneg_of_le
    · exact Set.indicator_nonneg (by intros; positivity)
    · exact fun q => Set.indicator_le_self' (fun _ _ => by positivity) q
  have hd := ht.mul_left (Module.finrank K L : ℝ)
  rw [← hg.tsum_eq]
  rw [← tsum_mul_left, ← hd.tsum_add (error_summable K L)]
  exact ⟨hd.tsum_le_tsum (fun q => (local_bounds K L q hs).1) hg.summable,
    hg.summable.tsum_le_tsum (fun q => (local_bounds K L q hs).2) (hd.add (error_summable K L))⟩

private lemma univ_sum (s : ℝ) :
    (univ : Set ((HeightOneSpectrum (𝓞 K)))).primeIdealZetaSum s = (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ))) := by
  exact tsum_univ (fun P : (HeightOneSpectrum (𝓞 K)) => (P.asIdeal.absNorm : ℝ)^(-s))

/-- In a finite Galois extension of number fields, the primes of the base
field splitting completely have Dirichlet density 1/[L:K]. -/
theorem split_density : ({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).HasDirichletDensity (Module.finrank K L : ℝ)⁻¹ := by
  obtain ⟨A, hA⟩ := SunIdealZeta.bounded_primeSum_add_log K
  obtain ⟨B, hB⟩ := SunIdealZeta.bounded_primeSum_add_log L
  let D : ℝ := Module.finrank K L
  let E := ∑' q, (fun q : (HeightOneSpectrum (𝓞 K)) => (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) + (((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)})).indicator (fun _ => (1:ℝ)) q)) q
  let V (s : ℝ) := D*(∑' q, (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q) - (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ)))
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 1, -A-B-E ≤ V s ∧ V s ≤ A+B := by
    filter_upwards [hA, hB, self_mem_nhdsWithin] with s ha hb hs
    obtain ⟨h₁,h₂⟩ := compare K L hs
    change D*(∑' q, (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q) ≤ _ at h₁
    change _ ≤ D*(∑' q, (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q) + E at h₂
    dsimp only [V]
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    constructor <;> linarith
  have hden : Tendsto (fun s : ℝ => ∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-s)) (𝓝[>] 1) atTop := by
    exact (SunPrimeDensity.tendsto_primeIdealZetaSum_atTop K).congr (fun s => univ_sum K s)
  have ht := tendsto_bdd_div_atTop_nhds_zero (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hden
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have ht' := (ht.add_const 1).div_const D
  apply (show Tendsto _ _ (𝓝 D⁻¹) from by simpa using ht').congr'
  filter_upwards [hden.eventually_gt_atTop 0] with s hs
  rw [univ_sum, Set.primeIdealZetaSum_def, tsum_subtype ({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}) (fun P : (HeightOneSpectrum (𝓞 K)) => (P.asIdeal.absNorm : ℝ)^(-s))]
  change (V s / (∑' P : (HeightOneSpectrum (𝓞 K)), (P.asIdeal.absNorm : ℝ)^(-(s:ℝ))) + 1) / D = (∑' q, (({q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 L) = 1}).indicator (fun q : (HeightOneSpectrum (𝓞 K)) => (q.asIdeal.absNorm : ℝ)^(-s))) q) / _
  dsimp [V]
  field_simp [hs.ne']
  ring

/-- Removing finitely many prime ideals preserves Dirichlet density. -/
theorem density_sdiff_finite (S F : Set ((HeightOneSpectrum (𝓞 K)))) {δ : ℝ} (hS : S.HasDirichletDensity δ)
    (hF : F.Finite) : (S \ F).HasDirichletDensity δ := by
  classical
  let A := S \ F
  let B := S ∩ F
  have hB : B.Finite := hF.subset (by exact Set.inter_subset_right)
  have hd : Disjoint A B := by dsimp [A, B]; exact Set.disjoint_left.mpr (by rintro p ⟨_,h⟩ ⟨_,hf⟩; exact h hf)
  have hu : A ∪ B = S := by dsimp [A, B]; ext p; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
  have he {s : ℝ} (hs : 1 < s) : A.primeIdealZetaSum s + B.primeIdealZetaSum s = S.primeIdealZetaSum s := by
    let w (P : (HeightOneSpectrum (𝓞 K))) := (P.asIdeal.absNorm : ℝ)^(-s)
    have ha (T : Set ((HeightOneSpectrum (𝓞 K)))) : Summable (T.indicator w) :=
      summable_subtype_iff_indicator.mp ((SunDegreeOne.summable_norm_rpow K hs).subtype T)
    have hsum (T : Set ((HeightOneSpectrum (𝓞 K)))) : T.primeIdealZetaSum s = ∑' P, T.indicator w P := tsum_subtype T w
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
theorem inertiaDeg_dvd_orderOf (p : (HeightOneSpectrum (𝓞 K))) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal]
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

private lemma stab_card (p : (HeightOneSpectrum (𝓞 K))) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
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
theorem split_iff (H : Subgroup Gal(L/K)) (p : (HeightOneSpectrum (𝓞 K)))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
    MulAction.stabilizer Gal(L/K) Q ≤ H ↔ p ∈ {q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 (IntermediateField.fixedField H)) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 (IntermediateField.fixedField H)) = 1} := by
  let M := IntermediateField.fixedField H
  let q : Ideal (𝓞 M) := Q.under (𝓞 M)
  let : q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q q p.asIdeal
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let v : (HeightOneSpectrum (𝓞 M)) := ⟨q, inferInstance,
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

private theorem partition {A : Type} [Fintype A] [PartialOrder A] [DecidableLE A]
    (D : (HeightOneSpectrum (𝓞 K)) → A) (a : A) {s : ℝ} (hs : 1 < s) :
    ∑ b with b ≤ a, primeIdealZetaSum {p : (HeightOneSpectrum (𝓞 K)) | D p = b} s =
      primeIdealZetaSum {p : (HeightOneSpectrum (𝓞 K)) | D p ≤ a} s := by
  classical
  let w (p : (HeightOneSpectrum (𝓞 K))) := (p.asIdeal.absNorm : ℝ)^(-s)
  have hid (S : Set ((HeightOneSpectrum (𝓞 K)))) : S.primeIdealZetaSum s = ∑' p, S.indicator w p :=
    tsum_subtype S w
  let F (b : A) := {p : (HeightOneSpectrum (𝓞 K)) | D p = b}.indicator w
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
    (D : (HeightOneSpectrum (𝓞 K)) → Subgroup G)
    (h : ∀ H : Subgroup G, HasDirichletDensity {p : (HeightOneSpectrum (𝓞 K)) | D p ≤ H}
      ((Nat.card H : ℝ) / Nat.card G)) (H : Subgroup G) :
    HasDirichletDensity {p : (HeightOneSpectrum (𝓞 K)) | D p = H}
      ((Nat.card {g : G // Subgroup.zpowers g = H} : ℝ) / Nat.card G) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let d (J : Subgroup G) := (Nat.card {g : G // Subgroup.zpowers g = J} : ℝ) / Nat.card G
  let f (J : Subgroup G) (s : ℝ) := primeIdealZetaSum {p : (HeightOneSpectrum (𝓞 K)) | D p = J} s /
    (Set.univ : Set ((HeightOneSpectrum (𝓞 K)))).primeIdealZetaSum s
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
    have hset : {p : P | D p ≤ H} = {q : (HeightOneSpectrum (𝓞 K)) | q.asIdeal.ramificationIdxIn (𝓞 M) = 1 ∧ q.asIdeal.inertiaDegIn (𝓞 M) = 1} := by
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
  refine ⟨{p : P | D p = ⊤} \ ((fun P : (HeightOneSpectrum (𝓞 L)) => P.under (𝓞 K)) '' {P : (HeightOneSpectrum (𝓞 L)) | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)}), δ, hδ, density_sdiff_finite K _ _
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

private theorem specialize : ∀ (L : Type) [Field L] [NumberField L] (A : Type) [Fintype A]
    (u : A ↪ L), ∃ (d : ℤ) (a : A → 𝓞 L) (bad : Finset ℕ),
    (∀ x, (a x : L) = d * u x) ∧ ∀ (p : ℕ) (hp : p.Prime), p ∉ bad →
    letI : Fact p.Prime := ⟨hp⟩
    ∀ r : 𝓞 L →+* AlgebraicClosure (ZMod p),
      (d : AlgebraicClosure (ZMod p)) ≠ 0 ∧ Function.Injective (r ∘ a) := by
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

namespace SunTame
open NumberField IsDedekindDomain
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The inertia fixed field has ramification index one at the prime below Q. -/
theorem unramified {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    (p : 𝓞 M) ∉ (Q.under (𝓞 M)) ^ 2 := by
  let P := Ideal.span {(p : ℤ)}
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : q.LiesOver P := Ideal.LiesOver.tower_bot Q q P
  let : Field (ℤ ⧸ P) := Ideal.Quotient.field _
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  have hI : Nat.card I = Q.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/ℚ)]
    exact Ideal.card_inertia_eq_ramificationIdxIn P Q
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro x
    exact σ.prop x
  have hM : Nat.card I = Q.ramificationIdx (𝓞 M) := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx q Q Gal(L/M),
      ← Ideal.card_inertia_eq_ramificationIdxIn q Q (G := Gal(L/M)), htop, Subgroup.card_top]
    exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv I).toEquiv
  rw [Ideal.ramificationIdx_tower q Q, ← hM] at hI
  have he : q.ramificationIdx ℤ = 1 := (mul_eq_right₀ (Nat.card_pos (α := I)).ne').mp hI.symm
  have hP : P ≠ ⊥ := by simpa [P] using (Fact.out : p.Prime).ne_zero
  have hmap : P.map (algebraMap ℤ (𝓞 M)) ≤ q :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (q.over_def P))
  change (p : 𝓞 M) ∉ q ^ 2
  intro hp
  refine (Ideal.ramificationIdx'_ne_one_iff hmap).mpr ?_ ((Ideal.ramificationIdx'_eq_ramificationIdx P q hP).trans he)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa only [map_natCast, map_intCast, Int.cast_natCast, algebraMap_int_eq, Int.coe_castRingHom] using hp

end SunTame

/- Product of the translated reciprocals. -/
namespace SunTame
open Polynomial Finset OeisA217785
open SunBasic

lemma split_eval {L : Type} [Field L] [Algebra ℚ L] {f : ℚ[X]} (hs : f.Separable)
    (hsp : (f.map (algebraMap ℚ L)).Splits) (a : L) :
    aeval a f = (f.map (algebraMap ℚ L)).leadingCoeff * ∏ i : f.rootSet L, (a - i.val) := by
  classical
  rw [aeval_def, ← eval_map, hsp.eval_eq_prod_roots]
  congr 1
  rw [← Finset.prod_subtype (f.aroots L).toFinset
    (show ∀ i, i ∈ (f.aroots L).toFinset ↔ i ∈ f.rootSet L by simp [rootSet_def]) (fun i => a - i)]
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (show (f.aroots L).Nodup from nodup_roots hs.map)]

lemma series_values {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    aeval (0 : L) f = 1 ∧ 2 * aeval (1 : L) f = ((n : L)+1) * (n+2) := by
  dsimp only
  rw [rational_form, map_sum, map_sum]
  constructor
  · rw [sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    · simp
  · simp only [map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one,
      Nat.cast_add, Nat.cast_one]
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma translated_product {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits →
    2 * (∏ i : f.rootSet L, (1 - i.val⁻¹)) = ((n : L)+2) * (n+1) := by
  classical
  intro f hsp
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hs : f.Separable := separable n
  have he (i : f.rootSet L) : (1 - i.val⁻¹) * (0 - i.val) = 1 - i.val := by
    have hi : i.val ≠ 0 := by
      intro hi
      have hv := (mem_rootSet.mp i.prop).2
      rw [hi, hz] at hv
      exact one_ne_zero hv
    field_simp
    ring
  rw [split_eval hs hsp] at hz ho
  have hv := congrArg (fun t => 2 * ((∏ i : f.rootSet L, (1 - i.val⁻¹)) * t)) hz
  rw [mul_one, mul_left_comm (∏ i : f.rootSet L, (1 - i.val⁻¹)), ← prod_mul_distrib] at hv
  rw [← hv]
  simp_rw [he]
  rw [mul_comm ((n : L)+2)]
  exact ho

end SunTame

/- Sparse equation on the reciprocal roots. -/
namespace SunTame
open Polynomial Finset NumberField OeisA217785
open SunBasic

lemma translated_equation {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    1 - r⁻¹ ≠ 0 ∧ (1 - (1 - r⁻¹))^(n+2) = 1 - ((n+2 : ℕ) : L)*(1 - r⁻¹) := by
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hz.symm.trans hr)
  constructor
  · intro h
    have hr1 : r = 1 := inv_eq_one.mp (sub_eq_zero.mp h).symm
    rw [hr1] at hr
    rw [hr, mul_zero] at ho
    have h1 : (n : L) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have h2 : (n : L) + 2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    exact mul_ne_zero h1 h2 ho.symm
  · have h := closed_form (R := ℚ) n
    rw [← rational_form] at h
    have hv := congrArg (aeval r) h
    simp only [map_mul, hr, mul_zero, map_add, map_sub, map_one, map_pow, aeval_X,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at hv
    rw [sub_sub_cancel, inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero (n+2) hr0)
    rw [mul_inv_cancel₀ (pow_ne_zero _ hr0)]
    push_cast
    simp only [pow_succ] at hv ⊢
    field_simp
    linear_combination -hv

end SunTame

/- Conjugating a permutation with prescribed values on its support. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}

/-- A sufficiently transitive group contains the conjugate by any permutation
of any of its elements whose support is small enough. -/
lemma conjugate_mem {g : Perm A} (hg : g ∈ G)
    (hm : IsMultiplyPretransitive G A g.support.card) (s : Perm A) :
    s * g * s⁻¹ ∈ G := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe g.support)).symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ g.support))
  obtain ⟨h,he⟩ := exists_smul_eq G x (s • x)
  have hd : Disjoint (s⁻¹ * h.val) g := by
    intro a
    by_cases ha : g a = a
    · exact Or.inr ha
    left
    obtain ⟨i,hi⟩ := e.surjective ⟨a,mem_support.mpr ha⟩
    have hxi : x i = a := congrArg Subtype.val hi
    have hh : h.val (x i) = s (x i) :=
      congrArg (fun t : Fin g.support.card ↪ A => t i) he
    rw [mul_apply, ← hxi, hh]
    exact s.symm_apply_apply _
  have eq : s * g * s⁻¹ = h.val * g * h.val⁻¹ := by
    have hh := hd.commute.eq
    calc
      _ = s * (g * (s⁻¹ * h.val)) * h.val⁻¹ := by group
      _ = _ := by rw [← hh]; group
  rw [eq]
  exact G.mul_mem (G.mul_mem h.prop hg) (G.inv_mem h.prop)

end SunCycles

/- From a short cycle and the sign character to the required action. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm Polynomial
variable {A : Type} [Fintype A] [DecidableEq A]

lemma full_cycle {G : Subgroup (Perm A)} (ha : alternatingGroup A ≤ G)
    (hn : 2 ≤ Fintype.card A) (hs : Even (Fintype.card A) → ¬ G ≤ alternatingGroup A) :
    ∃ g ∈ G, g.IsCycleOn (Finset.univ : Finset A) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  refine ⟨g, ?_, hg⟩
  by_cases he : Even (Fintype.card A)
  · by_cases h : g ∈ alternatingGroup A
    · exact ha h
    obtain ⟨s,hs',ho⟩ := Set.not_subset.mp (hs he)
    have hm : s⁻¹ * g ∈ alternatingGroup A := by
      rw [Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two,
        Subgroup.inv_mem_iff]
      exact iff_of_false ho h
    exact (G.mul_mem_cancel_left (G.inv_mem hs')).mp (ha hm)
  · have hnt : (↑(Finset.univ : Finset A) : Set A).Nontrivial := by
      simpa using (Set.nontrivial_univ (α := A))
    have hm (a : A) : g a ≠ a := hg.apply_ne hnt (Finset.mem_univ _)
    have hc : g.IsCycle := by
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a,hm a,fun b _ => hg.2 (Finset.mem_univ a) (Finset.mem_univ b)⟩
    have hsup : g.support = Finset.univ :=
      Finset.eq_univ_of_forall fun a => mem_support.mpr (hm a)
    apply ha
    rw [mem_alternatingGroup, hc.sign, hsup, Finset.card_univ,
      (Nat.not_even_iff_odd.mp he).neg_one_pow, neg_neg]

omit [DecidableEq A] in
lemma lift_cycle {B : Type} [Group B] [MulAction B A] {g : Perm A}
    (hg : g ∈ (MulAction.toPermHom B A).range) (hc : g.IsCycleOn (Finset.univ : Finset A)) :
    ∃ σ : B, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨σ,rfl⟩ := hg
  refine ⟨σ, fun x y => ?_⟩
  obtain ⟨j, _, hj⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  rw [← map_pow] at hj
  exact ⟨j,hj⟩

end SunCycles

/- Vandermonde determinants for arbitrary separable polynomials. -/
namespace SunSign
open Polynomial Finset Matrix Equiv.Perm
variable {n : ℕ} {L : Type} [Field L]

lemma vandermonde_square (r : Fin n → L) :
    (vandermonde r).det ^ 2 = (-1 : L)^(n * (n-1) / 2) *
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  have hsum : ∑ i : Fin n, (Ioi i).card = n * (n-1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [← Finset.sum_range (f := fun i => n - 1 - i), ← sum_range_id]
    exact sum_range_reflect (fun i => i) n
  rw [det_vandermonde, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i), ← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  ring

lemma deriv_at_node (r : Fin n → L) (c : L) (i : Fin n) :
    (derivative (C c * ∏ j, (X - C (r j)))).eval (r i) =
      c * ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  rw [derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum,
    sum_eq_single i]
  · simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C,
      Finset.compl_singleton]
  · intro j _ hj
    rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩), zero_mul]
    simp
  · simp

open scoped Classical
lemma determinant_fixed [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (f : ℚ[X]) (e : Fin n ≃ f.rootSet L)
    (he : ∀ σ : Gal(L/ℚ), sign (MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ) = 1) :
    ∃ d : ℚ, algebraMap ℚ L d = (vandermonde fun i => (e i).val).det := by
  classical
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let π := MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ
  let τ := (e.trans π).trans e.symm
  have hτ (i : Fin n) : e (τ i) = π (e i) := e.apply_symm_apply _
  have hsign : sign τ = 1 := (sign_eq_sign_of_equiv τ π e hτ).trans (he σ)
  let M := vandermonde fun i => (e i).val
  have hmat : M.map σ = M.submatrix τ id := by
    ext i j
    simp only [M, Matrix.map_apply, vandermonde_apply, submatrix_apply, id_eq, hτ, map_pow]
    rfl
  change σ.toRingHom M.det = M.det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  change (M.map σ).det = _
  rw [hmat, det_permute, hsign]
  simp
end SunSign

/- The derivative at each node and the leading coefficient. -/
namespace SunSign
open Polynomial Finset OeisA217785
open SunBasic

variable {L : Type} [Field L] [CharZero L]

lemma sparse_derivative {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) (hr1 : r ≠ 1) :
    (r-1) * aeval r (derivative ((polyS n).map (Int.castRingHom ℚ))) =
      ((n : L)+1) * (n+2) * r^n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  have h := closed_form (R := ℚ) n
  rw [← rational_form] at h
  have hd : derivative ((1-X)^2*f) =
      C ((n+1 : ℕ) : ℚ) * C ((n+2 : ℕ) : ℚ) * X^n * (X-1) := by
    unfold f
    rw [h, derivative_add, derivative_sub, derivative_one, derivative_C_mul, derivative_C_mul,
      derivative_X_pow_succ, show n+2 = (n+1)+1 by omega, derivative_X_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
    ring
  have he := congrArg (aeval r) hd
  change aeval r f = 0 at hr
  rw [derivative_mul] at he
  simp only [map_add, map_mul, hr, mul_zero, zero_add, map_pow, aeval_X, map_sub, map_one,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hr1)
  change (r-1) * aeval r (derivative f) * (r-1) = _
  linear_combination he

lemma node_factorization (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (e j).val) := by
  intro f hsp e
  have hc : (f.map (algebraMap ℚ L)).leadingCoeff = (n : L) + 1 := by
    rw [← coeff_natDegree, natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
    unfold f
    rw [natDegree_map_eq_of_injective Int.cast_injective, exact_degree, coeff_map,
      coeff_map, top_coefficient]
    simp
  apply Polynomial.funext
  intro a
  rw [eval_map, ← aeval_def, SunTame.split_eval (separable n) hsp a, hc, eval_mul, eval_C,
    eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact congrArg _ (Fintype.prod_equiv e (fun i => a - (e i).val) (fun x => a - x.val)
    (fun _ => rfl)).symm
end SunSign

/- Discriminant identity in even degree.

Let D be the Vandermonde determinant. Multiplying the derivative
identity over the roots gives
  (n+2)/2 * (-1)^(n(n-1)/2) * D^2 = ((n+2)/(n+1))^n.
If all automorphisms are even, D lies in the base field. The sign
must be positive, then (n+2)/2 must be an odd square. This argument
only needs separability, so it also applies to reducible polynomials.
-/
namespace SunSign
open Polynomial Finset Matrix OeisA217785
variable {L : Type} [Field L] [CharZero L]

set_option maxHeartbeats 800000 in
lemma discriminant_identity {n : ℕ} (hn : Even n) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    ((n : L)+2)/2 * ((-1 : L)^(n * (n-1) / 2) *
      (vandermonde fun i => (e i).val).det^2) = (((n : L)+2)/(n+1))^n := by
  classical
  intro f hsp e
  let r (i : Fin n) := (e i).val
  have hfac : f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (r j)) :=
    node_factorization n hsp e
  have hval (a : L) : aeval a f = ((n : L)+1) * ∏ j, (a - r j) := by
    rw [aeval_def, ← eval_map, hfac, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  have h₁ : (n : L)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h₂ : (n : L)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  obtain ⟨hz,ho⟩ := SunTame.series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hr (i : Fin n) : aeval (r i) f = 0 := (mem_rootSet.mp (e i).prop).2
  have hr1 (i : Fin n) : r i ≠ 1 := by
    intro hi
    have ht := hr i
    rw [hi] at ht
    rw [ht, mul_zero] at ho
    exact mul_ne_zero h₁ h₂ ho.symm
  have hv (i : Fin n) : (r i - 1) * (∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j)) =
      ((n : L)+2) * (r i)^n := by
    have hd := sparse_derivative (n := n) (r i) (hr i) (hr1 i)
    change (r i - 1) * aeval (r i) (derivative f) = _ at hd
    rw [aeval_def, ← eval_map, ← derivative_map, hfac, deriv_at_node r] at hd
    apply mul_left_cancel₀ h₁
    linear_combination hd
  rw [hval] at hz ho
  have hneg (w : Fin n → L) : ∏ j, -w j = ∏ j, w j := by
    simp only [fun j => neg_eq_neg_one_mul (w j), prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      hn.neg_one_pow, one_mul]
  simp only [zero_sub, hneg r] at hz
  have hp : ∏ j, r j = ((n : L)+1)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hz)
  have hq : ∏ j, (r j - 1) = ((n : L)+2) / 2 := by
    simp_rw [← neg_sub (1 : L) (r _)]
    rw [hneg (fun j => 1 - r j)]
    apply mul_left_cancel₀ h₁
    apply mul_left_cancel₀ (two_ne_zero (α := L))
    rw [ho]
    ring
  have ht := prod_congr (s₁ := univ) rfl fun i _ => hv i
  rw [prod_mul_distrib, prod_mul_distrib, hq, prod_const, card_univ, Fintype.card_fin,
    prod_pow, hp, ← mul_pow, ← div_eq_mul_inv] at ht
  rw [← ht, vandermonde_square, ← mul_assoc ((-1 : L) ^ _), ← pow_two, pow_right_comm,
    neg_one_sq, one_pow, one_mul]
end SunSign

/- Arithmetic of the square class in even degree. -/
namespace SunSign

lemma exceptional {n : ℕ} (hn : 0 < n) (he : Even n) (d : ℚ)
    (h : ((n : ℚ)+2)/2 * ((-1 : ℚ)^(n * (n-1) / 2) * d^2) =
      (((n : ℚ)+2)/(n+1))^n) :
    ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  have hpos : 0 < (((n : ℚ)+2)/(n+1))^n := by positivity
  have hh : n * (n-1) / 2 = m * (n-1) := by
    conv_lhs => lhs; lhs; rw [hm]
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hodd : Odd (n-1) := ⟨m-1, by omega⟩
  rw [hh, pow_mul, pow_right_comm, hodd.neg_one_pow] at h
  have hem : Even m := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h
    have hle : ((n : ℚ)+2)/2 * (-1 * d^2) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_nonneg d])
    exact hpos.not_ge (h ▸ hle)
  rw [hem.neg_one_pow, one_mul] at h
  have hd : d ≠ 0 := by
    intro hd
    rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact hpos.ne h
  have hhalf : ((n : ℚ)+2)/2 = ↑(m+1 : ℕ) := by rw [hm]; push_cast; ring
  rw [hhalf] at h
  let a := ((n : ℚ)+2)/(n+1)
  have hs : IsSquare ((m+1 : ℕ) : ℚ) := by
    refine ⟨a^m / d, ?_⟩
    rw [← pow_two, div_pow, ← pow_mul, mul_comm m, ← hm]
    exact (eq_div_iff (pow_ne_zero 2 hd)).mpr h
  obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hs
  have hkodd : Odd k := by
    by_contra ho
    have hev := (Nat.not_odd_iff_even.mp ho).mul_right k
    rw [← hk] at hev
    exact (Nat.not_even_iff_odd.mpr (hem.add_odd odd_one)) hev
  obtain ⟨j,rfl⟩ := hkodd
  refine ⟨j, ?_, ?_⟩
  · by_contra! hj
    have : j = 0 := by omega
    rw [this] at hk
    omega
  · nlinarith
end SunSign

/- A single inertia orbit obtained by factoring the constant coefficient. -/
namespace SunBlocks
open NumberField
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] [Fintype A] in
lemma fixed_product (Q : Ideal (𝓞 L)) (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (s : Finset A)
    (hinv : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s) :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∃ y : 𝓞 M, algebraMap (𝓞 M) (𝓞 L) y = ∏ i ∈ s, x i := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let b := ∏ i ∈ s, x i
  have hb : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    suffices h : σ • b = b from congrArg (fun y : 𝓞 L => (y : L)) h
    unfold b
    rw [Finset.smul_prod']
    apply Finset.prod_bij (fun i _ => σ • i)
    · exact fun i hi => (hinv σ hσ i).mpr hi
    · exact fun _ _ _ _ hij => MulAction.injective σ hij
    · intro j hj
      exact ⟨σ⁻¹ • j, (hinv σ⁻¹ (I.inv_mem hσ) j).mpr hj, smul_inv_smul σ j⟩
    · intro i _
      exact (he σ i).symm
  let m : M := ⟨b,hb⟩
  have hm : IsIntegral ℤ m := by
    exact (isIntegral_algebraMap_iff (algebraMap M L).injective).mp b.prop
  let y : 𝓞 M := ⟨m,hm⟩
  exact ⟨y,rfl⟩

lemma order_equation {R : Type} [CommRing R] [IsDedekindDomain R] (P : Ideal R) [P.IsPrime]
    {p k : ℕ} (hp : (p : R) ∈ P) (hp2 : (p : R) ∉ P^2) (x y z : R)
    (hx : x ∉ P) (hz : z ∉ P) (he : x * y^p = (p : R)^k * z) : p ∣ k := by
  have hP : Prime P := Ideal.prime_of_isPrime (fun h => hp2 (by simpa [h] using hp)) inferInstance
  have hv : emultiplicity P (Ideal.span {(p : R)}) = ↑(1 : ℕ) := by
    rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, pow_one]
    exact ⟨hp,hp2⟩
  have hu (a : R) (ha : a ∉ P) : emultiplicity P (Ideal.span {a}) = 0 := by
    rwa [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have hm := congrArg (fun a : R => emultiplicity P (Ideal.span {a})) he
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
    emultiplicity_mul hP, emultiplicity_pow hP, hu x hx, hv, hu z hz, Nat.cast_one,
    zero_add, add_zero, mul_one] at hm
  have hh := congrArg ENat.toNat hm
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast] at hh
  exact ⟨_,hh.symm⟩

omit [Fintype A] in
lemma orbit_divides {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x y z : A → 𝓞 L)
    (hex : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hey : ∀ (σ : Gal(L/ℚ)) (i : A), y (σ • i) = σ • y i)
    (hez : ∀ (σ : Gal(L/ℚ)) (i : A), z (σ • i) = σ • z i)
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ z i ∉ Q ∧ x i * y i ^ p = p * z i) :
    p ∣ s.card := by
  classical
  let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
  let P := Q.under (𝓞 M)
  let : P.IsMaximal := Ideal.IsMaximal.under _ Q
  have hp : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := fixed_product Q x hex s hi
  obtain ⟨b,hb⟩ := fixed_product Q y hey s hi
  obtain ⟨c,hc'⟩ := fixed_product Q z hez s hi
  refine order_equation P ((Ideal.mem_under _ _).mpr (by simpa using hp))
    (SunTame.unramified (p := p) Q) a b c ?_ ?_ ?_
  · rw [Ideal.mem_under, ha]
    exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i h => (hc i h.1).1 h.2
  · rw [Ideal.mem_under, hc']
    exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i h => (hc i h.1).2.1 h.2
  · apply FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L)
    rw [map_mul,map_pow,ha,hb,map_mul,map_pow,map_natCast,hc',← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i h => (hc i h).2.2
open scoped Classical
/-- An equivariant product of exact valuation one cannot have factors
in the prime on both sides of an inertia-invariant cut. -/
lemma one_side {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (hex : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (c d : ℕ) (hd : (d : 𝓞 L) ∉ Q)
    (he : (c : 𝓞 L) * (∏ i, x i) = (p : 𝓞 L) * d) :
    (∀ i ∈ s, x i ∉ Q) ∨ (∀ i ∈ sᶜ, x i ∉ Q) := by
  classical
  let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
  let P := Q.under (𝓞 M)
  let : P.IsMaximal := Ideal.IsMaximal.under _ Q
  have hp : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := fixed_product Q x hex s hi
  obtain ⟨b,hb⟩ := fixed_product Q x hex sᶜ (by
    intro σ hσ i
    rw [Finset.mem_compl, Finset.mem_compl, hi σ hσ])
  have hab : (c : 𝓞 M) * (a*b) = (p : 𝓞 M) * d := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L)
    rw [map_mul,map_natCast,map_mul,ha,hb,Finset.prod_mul_prod_compl,map_mul,map_natCast,
      map_natCast]
    exact he
  by_contra! hf
  obtain ⟨⟨i,hi',hx⟩,j,hj,hy⟩ := hf
  have hpa : a ∈ P := (Ideal.mem_under _ _).mpr (by
    rw [ha]; exact Q.mem_of_dvd (Finset.dvd_prod_of_mem x hi') hx)
  have hpb : b ∈ P := (Ideal.mem_under _ _).mpr (by
    rw [hb]; exact Q.mem_of_dvd (Finset.dvd_prod_of_mem x hj) hy)
  have hmem : (p : 𝓞 M) * d ∈ P^2 := by
    rw [← hab,sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hpa hpb)
  have hpP : (p : 𝓞 M) ∈ P := (Ideal.mem_under _ _).mpr (by simpa using hp)
  have hdP : (d : 𝓞 M) ∉ P := by rw [Ideal.mem_under,map_natCast]; exact hd
  have hP : Prime P := Ideal.prime_of_isPrime (by
    have hne := SunTame.unramified (p := p) Q
    change (p : 𝓞 M) ∉ P^2 at hne
    intro hh
    exact hne (by simpa [hh] using hpP)) inferInstance
  have hd' : ¬P ∣ Ideal.span {(d : 𝓞 M)} := by
    rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  apply SunTame.unramified (p := p) Q
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  apply hP.pow_dvd_of_dvd_mul_right _ hd'
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hmem
end SunBlocks

/- Local equations for the reciprocal polynomial. -/
namespace SunBlocks
open Finset
variable {R : Type} [CommRing R]

lemma freshman {p : ℕ} (hp : p.Prime) (y : R) :
    ∃ t : R, (y+1)^p = y^p + 1 + p*(y*t) := by
  let b (k : ℕ) := p.choose (k+1) / p
  have hb (k : ℕ) (hk : k < p-1) : p * b k = p.choose (k+1) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let t : R := ∑ k ∈ range (p-1), y^k * (b k : R)
  have ht : (p : R)*(y*t) = ∑ k ∈ range (p-1), y^(k+1) * (p.choose (k+1) : R) := by
    unfold t
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk), Nat.cast_mul, pow_succ]
    ring
  refine ⟨t,?_⟩
  rw [ht,add_pow]
  simp only [one_pow, mul_one]
  conv_lhs => arg 1; rw [show p+1 = (p-1+1)+1 by have := hp.pos; omega]
  rw [sum_range_succ, sum_range_succ', Nat.sub_add_cancel hp.pos, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  ring

lemma root_identity {p m : ℕ} (hp : p.Prime) (r u : R)
    (hr : r * ((r^m)^p - 1) = p * (u * (r - 1))) :
    ∃ z : R, r * (r^m - 1)^p = p * z ∧
      ∀ (Q : Ideal R), Q.IsPrime → (p : R) ∈ Q → u ∉ Q →
        r ∉ Q → r-1 ∉ Q → z ∉ Q := by
  obtain ⟨t,ht⟩ := freshman hp (r^m - 1)
  rw [sub_add_cancel] at ht
  let z := u*(r-1) - r*((r^m-1)*t)
  have he : r * (r^m-1)^p = p * z := by
    unfold z
    rw [ht] at hr
    linear_combination hr
  refine ⟨z,he,?_⟩
  intro Q hQ hqp hqm hqr hq1 hz
  have hmem : r * (r^m-1)^p ∈ Q := he.symm ▸ Ideal.mul_mem_right _ _ hqp
  have hpow := (hQ.mem_or_mem hmem).resolve_left hqr
  have hy := hQ.mem_of_pow_mem p hpow
  have hsum : z + r*((r^m-1)*t) ∈ Q :=
    Q.add_mem hz (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hy))
  rw [show z + r*((r^m-1)*t) = u*(r-1) by unfold z; ring] at hsum
  exact hq1 ((hQ.mem_or_mem hsum).resolve_left hqm)

/-- There is at most one reciprocal root in the zero residue class. -/
lemma unique_zero [IsDomain R] (Q : Ideal R) [hQ : Q.IsPrime] {N : ℕ} (hn : 0 < N)
    (hN : (N : R) ∈ Q) (a b : R) (ha : a ∈ Q) (hb : b ∈ Q)
    (hea : a^(N+1) = ((N : R)+1)*a - N) (heb : b^(N+1) = ((N : R)+1)*b - N) :
    a = b := by
  by_contra h
  let s := ∑ i ∈ range (N+1), a^i * b^(N+1-1-i)
  have hs : s = (N : R)+1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    unfold s
    rw [geom_sum₂_mul, hea, heb]
    ring
  have ht : s ∈ Q := by
    apply Q.sum_mem
    intro i hi
    by_cases h0 : i = 0
    · subst i
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hb _ (by omega))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ha _ (by omega))
  rw [hs] at ht
  have h1 : (1 : R) ∈ Q := by simpa using Q.sub_mem ht hN
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
end SunBlocks

/- Inertia-stable sets of ordinary reciprocal roots have size divisible by p. -/
namespace SunBlocks
open NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [MulAction Gal(L/ℚ) A]

lemma ordinary {p m : ℕ} [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {u : A → 𝓞 L}
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hm : ∀ i, x i ∉ Q → u i ∉ Q)
    (hr : ∀ i, x i * ((x i ^ m)^p - 1) = p * (u i * (x i - 1)))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ 1-x i ∉ Q) : p ∣ s.card := by
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  choose z hz hu using fun i => root_identity hp.out (x i) (u i) (hr i)
  let y (i : A) := x i ^ m - 1
  have hey (σ : Gal(L/ℚ)) (i : A) : y (σ • i) = σ • y i := by
    unfold y
    rw [he]
    apply Subtype.ext
    change (σ (x i : L))^m - 1 = σ ((x i : L)^m - 1)
    simp
  have hez (σ : Gal(L/ℚ)) (i : A) : z (σ • i) = σ • z i := by
    apply mul_left_cancel₀ (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [← hz]
    change x (σ • i) * y (σ • i) ^ p = _
    rw [he, hey]
    have h : (x i : L) * (y i : L)^p = (p : L) * (z i : L) := by
      change ((x i * y i^p : 𝓞 L) : L) = _
      rw [show x i * y i^p = p * z i from hz i]
      simp
    apply Subtype.ext
    have t := congrArg σ h
    rw [map_mul, map_pow, map_mul, map_natCast] at t
    change σ (x i : L) * σ (y i : L)^p = (((p : 𝓞 L) : L) * σ (z i : L))
    simpa using t
  apply orbit_divides Q x y z he hey hez s hi
  intro i h
  obtain ⟨hx,h1⟩ := hc i h
  have h' : x i - 1 ∉ Q := by
    intro h'
    exact h1 (by simpa using Q.neg_mem h')
  exact ⟨hx,hu i Q hQ.isPrime hpQ (hm i hx) hx h',hz i⟩

omit [IsGalois ℚ L] in
lemma inertia_mem (Q : Ideal (𝓞 L)) (σ : Gal(L/ℚ)) (hσ : σ ∈ Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) : σ • x ∈ Q ↔ x ∈ Q := by
  have h : σ • x - x ∈ Q := hσ x
  exact ⟨fun hy => by simpa using Q.sub_mem hy h,fun hx => by simpa using Q.add_mem h hx⟩
end SunBlocks

/- Reciprocal roots and the two products at zero and one. -/
namespace SunBlocks
open Polynomial NumberField OeisA217785 Finset
open SunBasic

lemma reciprocal_eq {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    r⁻¹^(n+2) = (((n+1 : ℕ) : L)+1)*r⁻¹ - ((n+1 : ℕ) : L) := by
  have he := (SunTame.translated_equation r hr).2
  rw [sub_sub_cancel] at he
  push_cast at he ⊢
  linear_combination he

lemma integral_recip {L : Type} [Field L] (x : L) {N : ℕ} (hn : 0 < N)
    (hx : x^(N+1) = ((N : L)+1)*x - N) : IsIntegral ℤ x := by
  let g : ℤ[X] := C ((N : ℤ)+1) * X - C (N : ℤ)
  have hd : g.degree < ↑(N+1) := by
    apply degree_le_natDegree.trans_lt
    suffices g.natDegree ≤ 1 by exact_mod_cast (show g.natDegree < N+1 by omega)
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X.le
    · simp
  refine ⟨_, monic_X_pow_sub hd, ?_⟩
  simp [g,hx]

set_option maxHeartbeats 650000 in
lemma reciprocal_data (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ x : A → 𝓞 L, Function.Injective x ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) ∧
      (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) ∧
      (∏ i, -x i) = ((n+1 : ℕ) : 𝓞 L) ∧
      2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) := by
  classical
  intro f L A
  have he (i : A) := reciprocal_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (he i)⟩
  refine ⟨x,fun i j h => Subtype.ext (inv_injective (congrArg Subtype.val h)),?_,?_,?_,?_⟩
  · intro σ i
    apply Subtype.ext
    change (σ i.val)⁻¹ = σ i.val⁻¹
    exact (map_inv₀ σ i.val).symm
  · intro i
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
    exact he i
  · have hlead : (f.map (algebraMap ℚ L)).leadingCoeff = ((n+1 : ℕ) : L) := by
      rw [← coeff_natDegree,natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
      unfold f
      rw [natDegree_map_eq_of_injective Int.cast_injective, exact_degree, coeff_map,
        coeff_map, top_coefficient]
      simp
    have hz : aeval (0 : L) f = 1 := (SunTame.series_values n).1
    replace hz := (SunTame.split_eval (L := L) (f := f) (separable n)
      (SplittingField.splits f) 0).symm.trans hz
    erw [hlead] at hz
    simp only [zero_sub] at hz
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_prod,map_natCast]
    simp only [map_neg]
    change (∏ i : A, -i.val⁻¹) = _
    simp_rw [← inv_neg]
    rw [prod_inv_distrib]
    exact (eq_inv_of_mul_eq_one_left hz).symm
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_ofNat,map_prod,map_mul,map_natCast,map_natCast]
    simp only [map_sub,map_one]
    change 2 * (∏ i : A, (1 - i.val⁻¹)) = _
    rw [SunTame.translated_product n (SplittingField.splits f)]
    push_cast
    ring
end SunBlocks

/- Count the roots in each residue class using the reduced factorization. -/
namespace SunResidue
open Polynomial Finset
variable {A F : Type} [Fintype A] [Field F]

omit [Fintype A] in
lemma fiber_card [DecidableEq F] (x : A → F) (b : F) (s : Finset A) :
    rootMultiplicity b (∏ i ∈ s, (X - C (x i))) = (s.filter fun i => x i = b).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : (∏ i ∈ s, (X - C (x i))) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    rw [prod_insert ha,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),
      ih,rootMultiplicity_X_sub_C,filter_insert]
    by_cases h : x a = b
    · simp [h,ha, Nat.add_comm]
    · simp [h,Ne.symm h]

lemma power_count (b : F) {f : F[X]} (hf : f ≠ 0) (p : ℕ) :
    rootMultiplicity b (f^p) = p * rootMultiplicity b f := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih, add_mul, one_mul]

lemma cluster_card [DecidableEq F] {p m d : ℕ} (hp : 2 < p) (hm : (m : F) ≠ 0)
    (x : A → F) (h : (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^d * ((X : F[X])^m - 1)^p) (b : F) (hb : b ≠ 0) (hr : b^m = 1) :
    (univ.filter fun i => x i = b).card = if b = 1 then p-2 else p := by
  have hm0 : m ≠ 0 := by intro he; simp [he] at hm
  have hne : (X : F[X])^m - 1 ≠ 0 := by
    intro hz
    have ht := congrArg (eval 0) hz
    simp [zero_pow hm0] at ht
  have hsep : ((X : F[X])^m - 1).Separable := by
    simpa using separable_X_pow_sub_C (1 : F) hm one_ne_zero
  have hrt : IsRoot ((X : F[X])^m - 1) b := by simp [IsRoot.def,hr]
  have h1 : rootMultiplicity b ((X : F[X])^m - 1) = 1 :=
    (rootMultiplicity_le_one_of_separable hsep b).antisymm (rootMultiplicity_pos hne |>.mpr hrt)
  have hzero : rootMultiplicity b X = 0 := rootMultiplicity_eq_zero (by simpa [IsRoot.def])
  have hn : (∏ i, (X - C (x i))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hx : (X : F[X])-1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
  have hc := congrArg (rootMultiplicity b) h
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ hx)),fiber_card,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero) (pow_ne_zero _ hne)),
    power_count b X_ne_zero,hzero,mul_zero,
    power_count b hne, h1, zero_add, mul_one, power_count b hx] at hc
  have hv : rootMultiplicity b (X - 1) = if b = 1 then 1 else 0 := by
    rw [← C_1, rootMultiplicity_X_sub_C]
  rw [hv] at hc
  by_cases he : b = 1
  · rw [if_pos he] at hc ⊢; omega
  · rw [if_neg he] at hc ⊢; omega
end SunResidue

/- Recover the polynomial in the integer ring before reducing. -/
namespace SunResidue
open Polynomial Finset
variable {R A : Type} [CommRing R] [IsDomain R] [Fintype A]

lemma sparse_factor {n : ℕ} (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) :
    (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^(n+2) + (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X) := by
  classical
  let f : R[X] := X^(n+2) + (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X)
  have hf : f.Monic := by
    apply monic_X_pow_add
    apply degree_le_natDegree.trans_lt
    have h : (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le _ _).trans natDegree_X.le)
    exact_mod_cast (h.trans_lt (by omega : 1 < n+2))
  have hd : f.natDegree ≤ n+2 := by
    apply (natDegree_add_le _ _).trans
    refine max_le (by simp) ((natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hf1 : (X-1)^2 ∣ f := by
    have hv : IsRoot f 1 := by
      simp [f, IsRoot.def]
      ring
    have hw : (derivative f).eval 1 = 0 := by
      simp [f]
      ring
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hv
    rw [hg,derivative_mul] at hw
    have hu : IsRoot g 1 := by simpa [IsRoot.def] using hw
    rw [hg, C_1, sq]
    exact mul_dvd_mul_left _ (by simpa using dvd_iff_isRoot.mpr hu)
  have hdiv (s : Finset A) : (∏ i ∈ s, (X - C (x i))) * (X-1)^2 ∣ f := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      obtain ⟨g,hg⟩ := ih
      have hv : eval (x i) f = 0 := by
        unfold f
        rw [eval_add,eval_pow,eval_X,hr,eval_sub,eval_C,eval_mul,eval_C,eval_X]
        push_cast
        ring
      have hn : eval (x i) (∏ j ∈ s, (X - C (x j))) ≠ 0 := by
        rw [eval_prod]
        apply prod_ne_zero_iff.mpr
        intro j hj
        rw [eval_sub,eval_X,eval_C]
        exact sub_ne_zero.mpr (hx.ne (by rintro rfl; contradiction))
      rw [hg,eval_mul,eval_mul,eval_pow,eval_sub,eval_X,eval_one] at hv
      have ht : IsRoot g (x i) :=
        (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hn (pow_ne_zero _ (sub_ne_zero.mpr (hu i))))
      rw [prod_insert hi,mul_assoc, mul_comm (X - C (x i)),hg]
      exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ht)
  have hmon : ((X : R[X]) - 1).Monic := by simpa using monic_X_sub_C (1 : R)
  have hm := monic_prod_X_sub_C x univ
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (hm.mul (hmon.pow _)) hf (hdiv univ)
  rw [natDegree_mul hm.ne_zero (hmon.pow _).ne_zero,natDegree_finsetProd_X_sub_C_eq_card,
    card_univ,hc,natDegree_pow]
  have hx1 : ((X : R[X])-1).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : R)
  rw [hx1,mul_one]
  exact hd
lemma mod_factor {F : Type} [Field F] {n p m : ℕ} [hp : Fact p.Prime] (q : R →+* F)
    (hpq : (p : F) = 0) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → R) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) :
    ∃ d : ℕ, (∏ i, (X - C (q (x i)))) * (X - 1)^2 = X^d * ((X : F[X])^m - 1)^p := by
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpq
  have hf := congrArg (Polynomial.map q) (sparse_factor hc x hx hu hr)
  rw [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul q,Polynomial.map_mul q,
    map_C,map_C,map_natCast q,map_natCast q] at hf
  simp only [Polynomial.map_sub,Polynomial.map_prod,Polynomial.map_pow,map_X,map_C,
    Polynomial.map_one] at hf
  rcases hN with hN|hN
  · refine ⟨1,?_⟩
    have h1 : ((n+1 : ℕ) : F) = 0 := by rw [hN, Nat.cast_mul, hpq, zero_mul]
    have h2 : ((n+2 : ℕ) : F) = 1 := by rw [Nat.cast_succ,h1,zero_add]
    rw [hf,h1,h2,C_1,C_0,one_mul,zero_sub,sub_pow_char,one_pow,← pow_mul,
      mul_comm m p,← hN,pow_one,mul_sub,← pow_succ',mul_one,sub_eq_add_neg]
  · refine ⟨0,?_⟩
    have h2 : ((n+2 : ℕ) : F) = 0 := by rw [hN,Nat.cast_mul,hpq,zero_mul]
    have h1 : ((n+1 : ℕ) : F) = -1 := by
      rw [Nat.cast_succ] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [hf,h1,h2,map_neg,C_1,C_0,zero_mul,sub_zero,sub_pow_char,one_pow,← pow_mul,
      mul_comm m p,← hN,pow_zero,one_mul,sub_eq_add_neg]
end SunResidue

/- Fibers are exactly the inertia orbits. -/
namespace SunResidue
open MulAction Finset
open scoped Classical
variable {A G F : Type} [Group G] [Fintype A] [MulAction G A] [Field F]

lemma orbit_invariant (a : A) (σ : G) (i : A) :
    σ • i ∈ (orbit G a).toFinset ↔ i ∈ (orbit G a).toFinset := by
  simp only [Set.mem_toFinset]
  constructor
  · intro h
    simpa using mapsTo_smul_orbit σ⁻¹ a h
  · exact fun h => mapsTo_smul_orbit σ a h

lemma configuration {p : ℕ} (hp : 2 < p) (r : A → F)
    (he : ∀ (σ : G) (i : A), r (σ • i) = r i)
    (hz : ∀ i j, r i = 0 → r j = 0 → i = j)
    (h1 : (univ.filter fun i => r i = 1).card = p-2)
    (h2 : ∀ i, r i ≠ 0 → r i ≠ 1 → (univ.filter fun j => r j = r i).card ≤ p)
    (hs : ∀ s : Finset A, (∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s) →
      (∀ i ∈ s, r i ≠ 1) ∨ (∀ i ∈ sᶜ, r i ≠ 1))
    (hd : ∀ s : Finset A, (∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s) →
      (∀ i ∈ s, r i ≠ 0 ∧ r i ≠ 1) → p ∣ s.card) :
    ∃ a : A, r a = 1 ∧ (orbit G a).ncard = p-2 ∧
      ∀ i ∉ orbit G a, (r i = 0 ∧ (orbit G i).ncard = 1) ∨ (orbit G i).ncard = p := by
  have heq (i j : A) (h : j ∈ (orbit G i).toFinset) : r j = r i := by
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp h
    exact he σ i
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ.filter fun i => r i = 1).card by omega)
  have ha' := (mem_filter.mp ha).2
  have hm (i : A) : i ∈ (orbit G i).toFinset := Set.mem_toFinset.mpr (mem_orbit_self _)
  have hmem (i : A) : i ∈ (orbit G a).toFinset ↔ r i = 1 := by
    refine ⟨fun hi => (heq a i hi).trans ha',?_⟩
    intro hi
    rcases hs _ (orbit_invariant a) with h|h
    · exact (h a (hm a) ha').elim
    · exact by_contra fun hh => h i (mem_compl.mpr hh) hi
  refine ⟨a,ha',?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card',← h1]
    congr 1
    ext i
    simp only [hmem, mem_filter, mem_univ, true_and]
  · intro i hi
    have hi' : r i ≠ 1 := mt (hmem i).mpr (mt Set.mem_toFinset.mp hi)
    by_cases h0 : r i = 0
    · left
      refine ⟨h0,?_⟩
      rw [Set.ncard_eq_one]
      refine ⟨i,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      intro j hj
      exact hz _ _ ((heq i j (Set.mem_toFinset.mpr hj)).trans h0) h0
    · right
      have hsub : (orbit G i).toFinset ⊆ (univ.filter fun j => r j = r i) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,heq _ _ hj⟩
      have hdv := hd _ (orbit_invariant i) (by
        intro j hj
        rw [heq i j hj]
        exact ⟨h0,hi'⟩)
      rw [Set.ncard_eq_toFinset_card']
      exact ((card_le_card hsub).trans (h2 i h0 hi')).antisymm
        (Nat.le_of_dvd (card_pos.mpr ⟨i,hm i⟩) hdv)
end SunResidue

/- Treat primes dividing n+1 and n+2 in parallel. -/
namespace SunResidue
open NumberField SunBlocks
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

omit [Fintype A] in
lemma ordinary_set {n p m : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hm : (m : 𝓞 L) ∉ Q)
    (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ 1-x i ∉ Q) : p ∣ s.card := by
  rcases hN with hN|hN
  · apply ordinary (m := m) (u := fun _ => (m : 𝓞 L)) Q x he (fun _ _ => hm) _ s hi hc
    intro i
    rw [← pow_mul,mul_comm m p,← hN,mul_sub,← pow_succ',hr,hN,Nat.cast_mul]
    ring
  · apply ordinary (m := m) (u := fun i => (m : 𝓞 L)*x i) Q x he _ _ s hi hc
    · intro i h
      exact fun h' => h ((Ideal.IsPrime.mem_or_mem (inferInstance : Q.IsPrime) h').resolve_left hm)
    · intro i
      have hv : ((n+1 : ℕ) : 𝓞 L)+1 = (p : 𝓞 L)*m := by
        rw [← Nat.cast_mul,← hN]
        push_cast
        ring
      rw [← pow_mul,mul_comm m p,← hN,hr]
      rw [hv,show ((n+1 : ℕ) : 𝓞 L) = (p : 𝓞 L)*m - 1 by rw [← hv]; ring]
      ring

lemma special_set {n p m : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hp : (p : 𝓞 L) ∈ Q) (hm : (m : 𝓞 L) ∉ Q)
    (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s) :
    (∀ i ∈ s, 1-x i ∉ Q) ∨ (∀ i ∈ sᶜ, 1-x i ∉ Q) := by
  have h1 (σ : Gal(L/ℚ)) (i : A) : 1 - x (σ • i) = σ • (1 - x i) := by
    rw [he]
    apply Subtype.ext
    change 1 - σ (x i : L) = σ (1 - (x i : L))
    simp
  have hpm : (p : 𝓞 L)*m ∈ Q := Ideal.mul_mem_right _ _ hp
  have hu : ¬ (((n+1 : ℕ) : 𝓞 L) ∈ Q ∧ ((n+2 : ℕ) : 𝓞 L) ∈ Q) := by
    rintro ⟨h,h'⟩
    have h1 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h' h
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  rcases hN with hN|hN
  · apply one_side (p := p) Q (fun i => 1-x i) h1 s hi 2 (m*(n+2))
    · rw [Nat.cast_mul]
      intro h
      exact hu ⟨by rw [hN,Nat.cast_mul]; exact hpm, (hQ.isPrime.mem_or_mem h).resolve_left hm⟩
    · rw [Nat.cast_ofNat,ho,hN,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  · apply one_side (p := p) Q (fun i => 1-x i) h1 s hi 2 (m*(n+1))
    · rw [Nat.cast_mul]
      intro h
      exact hu ⟨(hQ.isPrime.mem_or_mem h).resolve_left hm,by rw [hN,Nat.cast_mul]; exact hpm⟩
    · rw [Nat.cast_ofNat,ho,hN,Nat.cast_mul,Nat.cast_mul]
      ring
end SunResidue

/- Sizes of the orbits of inertia on Sun's reciprocal roots. -/
namespace SunResidue
open NumberField SunBlocks MulAction Polynomial Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 900000 in
lemma clusters {n p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∃ a : A, (orbit I a).ncard = p-2 ∧ (∀ i ∈ orbit I a, x i ∉ Q) ∧
      ∀ i ∉ orbit I a, (x i ∈ Q ∧ (orbit I i).ncard = 1) ∨ (orbit I i).ncard = p := by
  intro I
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro h
    have h' : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver Q _ (m : ℤ)).mpr (by simpa using h)
    exact hm (by exact_mod_cast Ideal.mem_span_singleton.mp h')
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hmQ
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hx1 hr
  have h0 (i : A) : r i = 0 ↔ x i ∈ Q := Ideal.Quotient.eq_zero_iff_mem
  have h1 (i : A) : r i = 1 ↔ 1-x i ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact eq_comm
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hz (i j : A) (hi : r i = 0) (hj : r j = 0) : i = j := by
    have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      have ht := congrArg f (hr i)
      rw [map_pow,map_sub,map_mul,show f (x i) = 0 from hi,zero_pow (by omega),mul_zero,
        zero_sub,eq_neg_iff_add_eq_zero,zero_add] at ht
      exact Ideal.Quotient.eq_zero_iff_mem.mp ht
    exact hx (unique_zero Q (Nat.succ_pos n) hn _ _ ((h0 i).mp hi) ((h0 j).mp hj) (hr i) (hr j))
  have ho1 : (univ.filter fun i => r i = 1).card = p-2 := by
    simpa using cluster_card hp2 hmf r hd 1 one_ne_zero (one_pow _)
  have ho2 (i : A) (hi : r i ≠ 0) (hi' : r i ≠ 1) :
      (univ.filter fun j => r j = r i).card ≤ p := by
    have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    change (∏ j, (X - C (r j))) * _ = _ at hd
    have ht := congrArg (eval (r i)) hd
    rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
      eval_pow,eval_X,eval_one] at ht
    have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi)))
    exact (cluster_card hp2 hmf r hd (r i) hi hr').trans_le (by simp [hi'])
  have hs (s : Finset A) (hi : ∀ (σ : I) (i : A), σ • i ∈ s ↔ i ∈ s) :
      (∀ i ∈ s, r i ≠ 1) ∨ (∀ i ∈ sᶜ, r i ≠ 1) := by
    simp only [ne_eq,h1]
    exact special_set Q hpQ hmQ hN x he ho s (fun σ hσ => hi ⟨σ,hσ⟩)
  have hv (s : Finset A) (hi : ∀ (σ : I) (i : A), σ • i ∈ s ↔ i ∈ s)
      (h : ∀ i ∈ s, r i ≠ 0 ∧ r i ≠ 1) : p ∣ s.card := by
    simp only [ne_eq,h1,h0] at h
    exact ordinary_set Q hmQ hN x he hr s (fun σ hσ => hi ⟨σ,hσ⟩) h
  obtain ⟨a,ha,hca,ho'⟩ := configuration hp2 r hinv hz ho1 ho2 hs hv
  refine ⟨a,hca,?_,?_⟩
  · rintro _ ⟨σ,rfl⟩ h
    exact one_ne_zero (ha.symm.trans ((hinv σ a).symm.trans ((h0 _).mpr h)))
  · simpa only [h0] using ho'
end SunResidue

/- Transitivity of the permutation image. -/
namespace SunBlocks
open scoped Pointwise
open Polynomial NumberField MulAction OeisA217785
open SunBasic

lemma image_transitive {A G : Type} [Group G] [MulAction G A] (h : IsPretransitive G A) :
    IsPretransitive (MulAction.toPermHom G A).range A := by
  constructor
  intro a b
  obtain ⟨σ,hσ⟩ := h.exists_smul_eq a b
  exact ⟨⟨_,σ,rfl⟩,hσ⟩

lemma gal_transitive (f : ℚ[X]) (hi : Irreducible f) :
    IsPretransitive (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)).range
      (f.rootSet f.SplittingField) := by
  apply image_transitive (G := f.Gal)
  constructor
  intro a b
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have ht := Gal.galAction_isPretransitive f f.SplittingField hi
  obtain ⟨σ,hσ⟩ := ht.exists_smul_eq ((Gal.rootsEquivRoots f f.SplittingField) a)
    ((Gal.rootsEquivRoots f f.SplittingField) b)
  erw [Gal.smul_def, Equiv.symm_apply_apply] at hσ
  exact ⟨σ,(Gal.rootsEquivRoots f f.SplittingField).injective hσ⟩

end SunBlocks

/- The first graded piece of a maximal ideal controls all inertia orbits smaller than the residue characteristic. -/
namespace SunLift
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hq : Q.IsMaximal]

lemma uniform (h0 : Q ≠ ⊥) : ∃ a : R, a ∈ Q ∧ a ∉ Q^2 := by
  have hlt : Q^2 < Q := by
    rw [← Ideal.dvdNotUnit_iff_lt]
    exact ⟨h0,Q,Ideal.isUnit_iff.not.mpr hq.isPrime.ne_top,sq Q⟩
  exact SetLike.exists_of_lt hlt

lemma expansion {a : R} (ha : a ∈ Q) (ha2 : a ∉ Q^2) {b : R} (hb : b ∈ Q) :
    ∃ y : R, b - y*a ∈ Q^2 := by
  have h0 : Q ≠ ⊥ := by intro h; exact ha2 (by simpa [h] using ha)
  have ha0 : Ideal.span {a} ≠ ⊥ := by
    rw [Ne,Ideal.span_singleton_eq_bot]
    rintro rfl
    exact ha2 (Ideal.zero_mem _)
  have h : emultiplicity Q (Ideal.span {a}) = ↑(1 : ℕ) := by
    rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, pow_one]
    exact ⟨ha,ha2⟩
  have h' : multiplicity Q (Ideal.span {a}) = 1 := by
    unfold multiplicity
    rw [h]
    rfl
  have he := Ideal.irreducible_pow_sup_of_ge ha0 (Ideal.prime_of_isPrime h0 hq.isPrime).irreducible
    2 (by rw [h]; norm_num)
  rw [h',pow_one] at he
  rw [← he,Submodule.mem_sup] at hb
  obtain ⟨z,hz,w,hw,rfl⟩ := hb
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨y,by simpa using hz⟩

omit [IsDedekindDomain R] in
lemma cancel {a b : R} (ha : a ∈ Q) (ha2 : a ∉ Q^2) (h : b*a ∈ Q^2) : b ∈ Q := by
  let : Field (R ⧸ Q) := Ideal.Quotient.field Q
  by_contra hb
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk Q b)⁻¹)
  have hb' : Ideal.Quotient.mk Q b ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hb
  have ht' : 1-t*b ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_one,map_mul,ht,inv_mul_cancel₀ hb',sub_self]
  apply ha2
  rw [show a = (1-t*b)*a+t*(b*a) by ring]
  exact Ideal.add_mem _ (by rw [sq]; exact Ideal.mul_mem_mul ht' ha) (Ideal.mul_mem_left _ t h)

variable {L : Type} [Field L] [NumberField L]

lemma preserves {P : Ideal (𝓞 L)} (σ : P.inertia Gal(L/ℚ)) (k : ℕ) {u : 𝓞 L} (hu : u ∈ P^k) :
    σ.val • u ∈ P^k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hu ⊢
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro x hx y hy
      rw [smul_mul']
      exact Ideal.mul_mem_mul (ih hx) (by simpa using P.add_mem (σ.prop y) hy)
    · intro x y hx hy
      rw [smul_add]
      exact Ideal.add_mem _ hx hy

lemma lifts {P : Ideal (𝓞 L)} [P.IsMaximal] (σ : P.inertia Gal(L/ℚ))
    {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) (h : σ.val • a - a ∈ P^2) (k : ℕ)
    {u : 𝓞 L} (hu : u ∈ P^k) : σ.val • u - u ∈ P^(k+1) := by
  have first (z : 𝓞 L) (hz : z ∈ P) : σ.val • z - z ∈ P^2 := by
    obtain ⟨b,hb⟩ := expansion ha ha2 hz
    have ht := preserves σ 2 hb
    rw [smul_sub,smul_mul'] at ht
    have hv := Ideal.mul_mem_mul (σ.prop b) ha
    rw [← sq] at hv
    have hh := (P^2).add_mem ((P^2).sub_mem ht hb)
      ((P^2).add_mem (Ideal.mul_mem_left _ (σ.val • b) h) hv)
    convert hh using 1
    ring
  induction k generalizing u with
  | zero => simpa using σ.prop u
  | succ k ih =>
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro x hx y hy
      have h1 := Ideal.mul_mem_mul (ih hx) hy
      have h2 := Ideal.mul_mem_mul (preserves σ k hx) (first y hy)
      rw [← pow_succ] at h1
      rw [← pow_add] at h2
      rw [smul_mul', show (σ.val • x)*(σ.val • y)-x*y =
        (σ.val • x-x)*y+(σ.val • x)*(σ.val • y-y) by ring]
      exact Ideal.add_mem _ h1 h2
    · intro x y hx hy
      rw [smul_add,add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

lemma small_order {P : Ideal (𝓞 L)} [hp : P.IsMaximal] (σ : P.inertia Gal(L/ℚ))
    {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) (h : σ.val • a - a ∈ P^2)
    (x : 𝓞 L) {m : ℕ} (hm : (m : 𝓞 L) ∉ P) (hfix : σ.val^m • x = x) :
    σ.val • x = x := by
  let d := σ.val • x - x
  suffices hd : ∀ k : ℕ, d ∈ P^k by
    have hd' : d ∈ ⨅ k : ℕ, P^k := Ideal.mem_iInf.mpr hd
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hp.isPrime.ne_top, Ideal.mem_bot] at hd'
    exact sub_eq_zero.mp hd'
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let J := P^(k+1)
    have hh (j : ℕ) : σ.val^j • x - x - j*d ∈ J := by
      induction j with
      | zero => simp
      | succ j hj =>
        have ht := preserves σ (k+1) hj
        rw [smul_sub,smul_sub,smul_mul',← mul_smul,← pow_succ'] at ht
        have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
          (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
        rw [hn] at ht
        have ht' := J.add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) (lifts σ ha ha2 h k ih))
        convert ht' using 1
        unfold d
        push_cast
        ring
    have hdj : (m : 𝓞 L)*d ∈ J := by simpa [hfix] using hh m
    let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk P (m : 𝓞 L))⁻¹)
    have ht' : 1-t*m ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,map_one,map_mul,ht,inv_mul_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hm),sub_self]
    rw [show d = (1-t*m)*d+t*(m*d) by ring]
    exact J.add_mem (by unfold J; rw [pow_succ']; exact Ideal.mul_mem_mul ht' ih) (Ideal.mul_mem_left J _ hdj)
end SunLift

/- A cyclic image on any inertia orbit of cardinality less than p. -/
namespace SunLift
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L]
set_option maxHeartbeats 600000 in
lemma character (P : Ideal (𝓞 L)) [P.IsMaximal] {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) :
    ∃ χ : P.inertia Gal(L/ℚ) →* (𝓞 L ⧸ P)ˣ,
      ∀ σ, χ σ = 1 → σ.val • a - a ∈ P^2 := by
  classical
  let I := P.inertia Gal(L/ℚ)
  let r := Ideal.Quotient.mk P
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have hh (σ : I) : ∃ c : 𝓞 L, σ.val • a - c*a ∈ P^2 :=
    expansion ha ha2 (by simpa using P.add_mem (σ.prop a) ha)
  choose c hc using hh
  have h₁ : r (c 1) = 1 := by
    rw [← map_one r]
    apply Ideal.Quotient.eq.mpr
    apply cancel ha ha2
    rw [sub_mul,one_mul]
    simpa using (P^2).neg_mem (hc 1)
  have h₂ (σ τ : I) : r (c (σ*τ)) = r (c σ) * r (c τ) := by
    rw [← map_mul]
    apply Ideal.Quotient.eq.mpr
    apply cancel ha ha2
    have h := preserves σ 2 (hc τ)
    rw [smul_sub,smul_mul',← mul_smul] at h
    have h' := (P^2).add_mem ((P^2).sub_mem h (hc (σ*τ)))
      ((P^2).add_mem (Ideal.mul_mem_left _ (σ.val • c τ) (hc σ))
        (by rw [sq]; exact Ideal.mul_mem_mul (σ.prop (c τ)) (Ideal.mul_mem_left _ (c σ) ha) :
          (σ.val • c τ - c τ)*(c σ*a) ∈ P^2))
    change _ ∈ P^2
    rw [Subgroup.coe_mul] at h'
    convert h' using 1
    ring
  let χ : I →* (𝓞 L ⧸ P)ˣ := {
    toFun := fun σ => ⟨r (c σ), r (c σ⁻¹), by rw [← h₂,mul_inv_cancel,h₁],
      by rw [← h₂,inv_mul_cancel,h₁]⟩
    map_one' := Units.ext h₁
    map_mul' := fun σ τ => Units.ext (h₂ σ τ) }
  refine ⟨χ,fun σ h => ?_⟩
  have he : r (c σ) = 1 := congrArg Units.val h
  rw [← map_one r] at he
  have ht := Ideal.mul_mem_mul (Ideal.Quotient.eq.mp he) ha
  rw [← sq] at ht
  convert (P^2).add_mem (hc σ) ht using 1
  ring

set_option maxHeartbeats 600000 in
lemma small_orbit {A : Type} [Fintype A] {p : ℕ} [hp : Fact p.Prime]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] (h0 : P ≠ ⊥)
    [MulAction (P.inertia Gal(L/ℚ)) A] [IsPretransitive (P.inertia Gal(L/ℚ)) A]
    (hc : Fintype.card A < p) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : P.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i) :
    ∃ σ : P.inertia Gal(L/ℚ), ∀ i j : A, ∃ k : ℕ, (σ ^ k) • i = j := by
  classical
  let I := P.inertia Gal(L/ℚ)
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  obtain ⟨a,ha,ha2⟩ := uniform h0
  obtain ⟨χ,hχ⟩ := character P ha ha2
  let m := Fintype.card (Equiv.Perm A)
  have hm : (m : 𝓞 L) ∉ P := by
    intro h
    have hmP : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver P _ (m : ℤ)).mpr (by simpa using h)
    have hd : p ∣ m := by exact_mod_cast Ideal.mem_span_singleton.mp hmP
    unfold m at hd
    rw [Fintype.card_perm,hp.out.dvd_factorial] at hd
    omega
  have hk (σ : I) (h : χ σ = 1) (i : A) : σ • i = i := by
    apply hx
    rw [he]
    apply small_order σ ha ha2 (hχ σ h) _ hm
    have hv : (toPermHom I A) (σ^m) = 1 := by rw [map_pow]; exact pow_card_eq_one
    rw [← Subgroup.coe_pow,← he]
    exact congrArg x (congrArg (fun g : Equiv.Perm A => g i) hv)
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨σ,hσ⟩ := g.prop
  refine ⟨σ,fun i j => ?_⟩
  obtain ⟨τ,rfl⟩ := exists_smul_eq I i j
  let t : χ.range := ⟨χ τ,τ,rfl⟩
  obtain ⟨k,hk'⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg t)
  have he' : χ (σ^k) = χ τ := by
    rw [map_pow,hσ]
    exact congrArg Subtype.val hk'
  exact ⟨k,inv_smul_eq_iff.mp (by rw [← mul_smul]; exact hk _ (by rw [map_mul,map_inv,he',inv_mul_cancel]) i) |>.symm⟩
end SunLift

/- A single cycle on the exceptional orbit, with no primality assumption on its length. -/
namespace SunLift
open NumberField MulAction Equiv Equiv.Perm SunResidue
open scoped Classical

lemma isolate_long {G A : Type} [Group G] [Fintype A] [MulAction G A]
    (a : A) {M : ℕ} (h2 : 1 < (orbit G a).ncard)
    (hc : M.Coprime (orbit G a).ncard)
    (ht : ∃ σ : G, ∀ i j : orbit G a, ∃ k : ℕ, (σ ^ k) • i = j)
    (hk : ∀ (σ : G) (i : A), i ∉ orbit G a → (σ^M) • i = i) :
    ∃ σ : G, (toPermHom G A σ).IsCycle ∧
      (toPermHom G A σ).support.card = (orbit G a).ncard := by
  classical
  let S := orbit G a
  have hn : S.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp h2
  obtain ⟨σ,hσ⟩ := ht
  let ρ := toPermHom G S σ
  have hr : ρ.IsCycleOn (Finset.univ : Finset S) := by
    rw [Finset.coe_univ]
    refine ⟨ρ.bijOn (fun _ => by simp),fun i _ j _ => ?_⟩
    obtain ⟨k,hk⟩ := hσ i j
    refine ⟨k,?_⟩
    rw [zpow_natCast]
    unfold ρ
    rw [← map_pow]
    exact hk
  have hd : orderOf ρ ∣ (orbit G a).ncard := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext i : 1
    apply (hr.pow_apply_eq (Finset.mem_univ i)).mpr
    rw [Finset.card_univ,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.coprime_dvd_right hd)
  let τ := (σ^M)^m
  let π := toPermHom G A τ
  have hfix (i : A) (hi : i ∉ S) : π i = i := by
    change (toPermHom G A ((σ^M)^m)) i = i
    rw [map_pow]
    exact pow_apply_eq_self_of_apply_eq_self (hk σ i hi) _
  have ht' : π.IsCycleOn S := by
    refine ⟨π.bijOn ?_,fun i hi j hj => ?_⟩
    · intro i
      by_cases h : i ∈ S
      · exact iff_of_true (show τ • i ∈ S from by
          obtain ⟨r,rfl⟩ := h
          exact ⟨τ*r,mul_smul _ _ _⟩) h
      · rw [hfix i h]
    · obtain ⟨k,hk⟩ := hσ ⟨i,hi⟩ ⟨j,hj⟩
      have ht : toPermHom G S τ = ρ := by unfold τ; rw [map_pow,map_pow]; exact hm
      have hv : (toPermHom G S (τ^k)) ⟨i,hi⟩ = ⟨j,hj⟩ := by
        rw [map_pow,ht]
        unfold ρ
        rw [← map_pow]
        exact hk
      refine ⟨k,?_⟩
      rw [zpow_natCast]
      unfold π
      rw [← map_pow]
      exact congrArg Subtype.val hv
  have hs : π.support = S.toFinset := by
    ext i
    rw [mem_support,Set.mem_toFinset]
    exact ⟨fun h => Classical.byContradiction fun hi => h (hfix i hi),ht'.apply_ne hn⟩
  exact ⟨τ,isCycle_iff_exists_isCycleOn.mpr ⟨S,hn,ht',fun i h =>
    Classical.byContradiction fun hi => h (hfix i hi)⟩, by rw [show (toPermHom G A τ).support = _ from hs,
      Set.ncard_eq_toFinset_card']⟩
end SunLift

/- A short cycle of arbitrary length.

Write S for the support of a cycle g and s for its length. We prove by
induction up to k = s that the action is k-transitive, assuming 2s < n.
The base k = 2 is Jordan's criterion. For the step, put consecutive
powers of a primitive s-th root of unity on S and zero elsewhere.

1. Choose k-1 points F in S whose weights have nonzero sum. Average the
   weights over the pointwise stabilizer of F, transitive off F. Since
   S is proper, some conjugate support T containing F has nonzero sum.
2. The pointwise stabilizer off S ∪ T is transitive on that union. A
   nontrivial block through a common point would lie wholly inside the
   intersection. Its period d under g is less than s. Translating this
   block around S shows g^d preserves T. But the sum over T is then fixed
   under multiplication by a nontrivial root of unity, a contradiction.
3. Thus the action on the union is primitive. Its size is at most
   2s-(k-1), so Jordan's multiple primitivity criterion gives at least
   k+1 transitivity. Finally s-transitivity gives a 3-cycle by conjugation.
-/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {g h : Perm A} {a : A} {B : Set A}

lemma on_support (hc : g.IsCycle) : g.IsCycleOn (g.support : Set A) := by
  simpa only [show (g.support : Set A) = {x | g x ≠ x} by ext; simp] using hc.isCycleOn

lemma spread (hc : g.IsCycle) (ha : a ∈ g.support) (haB : a ∈ B)
    (hb : ∀ (k : ℕ) (y : A), y ∈ B → (g^k) y ∈ B → (g^k) • B = B)
    {y : A} (hy : y ∈ B) (hfix : y ∉ g.support) : (g.support : Set A) ⊆ B := by
  intro z hz
  obtain ⟨k,_,rfl⟩ := (on_support hc).exists_pow_eq ha hz
  have h := hb k y hy (by rw [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hfix)]; exact hy)
  exact h ▸ (show (g^k) a ∈ (g^k) • B from Set.smul_mem_smul_set haB)

end SunShort

/- Double transitivity from a cycle with a fixed point. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma twice (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hs : g.support.card < Nat.card A) : IsMultiplyPretransitive G A 2 := by
  let k := Nat.card A - g.support.card - 1
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  apply hG.is_two_pretransitive (s := (g.supportᶜ : Set A)) (n := k)
  · apply Nat.add_left_cancel (n := g.support.card)
    rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
    unfold k
    omega
  · unfold k; omega
  exact isPretransitive_of_isCycle_mem hc hg

end SunShort

/- Transport a block from the restricted action to the original set. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma power_mem {W : Set A} (hg : g ∈ G) (hw : ∀ y ∈ W, y ∉ g.support) (k : ℕ) :
    (⟨g^k,G.pow_mem hg k⟩ : G) ∈ fixingSubgroup G W := by
  rw [mem_fixingSubgroup_iff]
  intro y hy
  exact pow_apply_eq_self_of_apply_eq_self (notMem_support.mp (hw y hy)) k

lemma projected {W : Set A} {B : Set (ofFixingSubgroup G W)}
    (hg : g ∈ G) (hw : ∀ y ∈ W, y ∉ g.support)
    (hb : IsBlock (fixingSubgroup G W) B) (k : ℕ) (y : A)
    (hy : y ∈ Subtype.val '' B) (hy' : (g^k) y ∈ Subtype.val '' B) :
    (g^k) • (Subtype.val '' B) = Subtype.val '' B := by
  let u : fixingSubgroup G W := ⟨_,power_mem hg hw k⟩
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨z',hz',he⟩ := hy'
  have heq : z' = u • z := Subtype.ext he
  have he' : u • B = B := hb.smul_eq_of_mem hz (heq ▸ hz')
  calc
    _ = Subtype.val '' (u • B) := by
      change ((g^k) • ·) '' (Subtype.val '' B) = _ '' ((u • ·) '' B)
      rw [Set.image_image,Set.image_image]
      rfl
    _ = _ := by rw [he']

end SunShort

/- A sufficiently transitive group containing a short cycle contains the alternating group. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma alternating (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hlt : g.support.card < Nat.card A)
    (ht : IsMultiplyPretransitive G A g.support.card) : alternatingGroup A ≤ G := by
  have hp2 := two_le_card_support_of_ne_one hc.ne_one
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.support.card by omega)
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show g.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (SunCycles.conjugate_mem hg ht (swap b a)) (G.inv_mem hg)
  rw [swap_inv, mul_assoc _ g (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm

end SunShort

/- Weights from a primitive root of unity detect aperiodic intersections. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma in_support_pow (g : Perm A) (k : ℕ) (x : A) :
    (g^k) x ∈ g.support ↔ x ∈ g.support := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply,apply_mem_support,ih]

lemma weights (hc : g.IsCycle) (ha : a ∈ g.support) :
    ∃ w : A → ℂ, w a = 1 ∧ (∑ x : A, w x) = 0 ∧
      ∀ T : Finset A, ∀ d : ℕ, 0 < d → d < g.support.card →
        (∀ x ∈ T, (g^d) x ∈ T) → (∑ x ∈ T, w x) = 0 := by
  classical
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  let z := Complex.exp (2 * Real.pi * Complex.I / g.support.card)
  have hz : IsPrimitiveRoot z g.support.card := Complex.isPrimitiveRoot_exp _ (by omega)
  have hex (x : A) : ∃ i : ℕ, x ∉ g.support ∨ (g^i) a = x := by
    by_cases hx : x ∈ g.support
    · obtain ⟨i,_,hi⟩ := (on_support hc).exists_pow_eq ha hx
      exact ⟨i,Or.inr hi⟩
    · exact ⟨0,Or.inl hx⟩
  choose k hk using hex
  let w (x : A) := if x ∈ g.support then z^(k x) else (0 : ℂ)
  have he (x : A) (n : ℕ) (hx : x ∈ g.support) (hn : (g^n) a = x) : w x = z^n := by
    unfold w
    rw [if_pos hx]
    exact pow_eq_pow_of_modEq (((on_support hc).pow_apply_eq_pow_apply ha).mp
      (((hk x).resolve_left (not_not.mpr hx)).trans hn.symm)) hz.pow_eq_one
  have hw (d : ℕ) (x : A) : w ((g^d) x) = z^d * w x := by
    by_cases hx : x ∈ g.support
    · rw [he _ (d+k x) ((in_support_pow g d x).mpr hx)
        (by rw [pow_add,mul_apply,(hk x).resolve_left (not_not.mpr hx)]), pow_add,he _ _ hx ((hk x).resolve_left (not_not.mpr hx))]
    · simp only [w,in_support_pow,hx,if_false,mul_zero]
  have van (T : Finset A) (d : ℕ) (hd : 0 < d) (hds : d < g.support.card)
      (hT : ∀ x ∈ T, (g^d) x ∈ T) : (∑ x ∈ T, w x) = 0 := by
    have ht : T.map (g^d).toEmbedding = T := Finset.eq_of_subset_of_card_le
      (by intro x hx; obtain ⟨y,hy,rfl⟩ := mem_map.mp hx; exact hT y hy) (by simp)
    have hmul : z^d * (∑ x ∈ T, w x) = ∑ x ∈ T, w x := by
      conv_rhs => rw [← ht,Finset.sum_map]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (hw d x).symm
    by_contra h
    exact Nat.not_dvd_of_pos_of_lt hd hds ((hz.pow_eq_one_iff_dvd d).mp
      ((mul_eq_right₀ h).mp hmul))
  exact ⟨w,(he a 0 ha (by simp)).trans (pow_zero z),van univ 1 (by decide) h2
    (by simp),van⟩
end SunShort

/- Choose a translate containing a prescribed subset with a nonzero sum. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

omit [Fintype A] in
lemma subset_sum {S : Finset A} {w : A → ℂ} (ha : a ∈ S) (hwa : w a = 1)
    (hS : ∑ x ∈ S, w x = 0) (k : ℕ) (hk : 0 < k) (hlt : k < S.card) :
    ∃ F ⊆ S, F.card = k ∧ (∑ x ∈ F, w x) ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · exact ⟨{a},singleton_subset_iff.mpr ha,by simp [h],by simp [hwa]⟩
    obtain ⟨F,hF,hk',hw⟩ := ih (by omega) (by omega)
    have hx : ∃ x ∈ S \ F, w x + (∑ y ∈ F, w y) ≠ 0 := by
      by_contra! hj
      have ht : (∑ x ∈ S \ F, w x) = (S \ F).card * (-(∑ y ∈ F, w y)) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun x hx => eq_neg_of_add_eq_zero_left (hj x hx)
      have hs := sum_sdiff hF (f := w)
      rw [ht,hS] at hs
      have hc : 1 < (S \ F).card := by rw [card_sdiff_of_subset hF]; omega
      have hv : ((S \ F).card : ℂ) ≠ 1 := by exact_mod_cast hc.ne'
      exact mul_ne_zero (sub_ne_zero.mpr hv) hw (by linear_combination -hs)
    obtain ⟨x,hx,hx'⟩ := hx
    obtain ⟨hxs,hxf⟩ := mem_sdiff.mp hx
    exact ⟨insert x F,insert_subset hxs hF,by rw [card_insert_of_notMem hxf,hk'],
      by rwa [sum_insert hxf]⟩

set_option maxHeartbeats 700000 in
lemma hit (hg : g ∈ G) (hc : g.IsCycle) (hlt : g.support.card < Nat.card A)
    (w : A → ℂ) (hw : ∑ x : A, w x = 0)
    (F : Finset A) (hF : F ⊆ g.support) (hwF : (∑ x ∈ F, w x) ≠ 0)
    [ht : IsMultiplyPretransitive G A (F.card+1)] :
    ∃ h ∈ G, h.IsCycle ∧ F ⊆ h.support ∧ g.support.card = h.support.card ∧
      (∑ x ∈ h.support, w x) ≠ 0 := by
  classical
  let H := fixingSubgroup G (F : Set A)
  let _ := Fintype.ofFinite H
  let f (x : A) := ∑ u : H, w (u • x)
  have htr : IsPretransitive H (ofFixingSubgroup G (F : Set A)) := by
    rw [← is_one_pretransitive_iff]
    exact ofFixingSubgroup.isMultiplyPretransitive G (F : Set A)
      (n := F.card+1) (by rw [Set.ncard_coe_finset])
  have hf (x y : A) (hx : x ∉ F) (hy : y ∉ F) : f x = f y := by
    obtain ⟨t,ht⟩ := htr.exists_smul_eq ⟨x,hx⟩ ⟨y,hy⟩
    have ht' : t • x = y := congrArg Subtype.val ht
    unfold f
    rw [← ht']
    simp_rw [← mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight t) (fun u : H => w (u • x))).symm
  have hsum : (∑ x : A, f x) = 0 := by
    unfold f
    rw [sum_comm]
    exact sum_eq_zero fun u _ => (Equiv.sum_comp (MulAction.toPerm u) w).trans hw
  have hfix (u : H) (x : A) (hx : x ∈ F) : u • x = x :=
    u.prop ⟨x,hx⟩
  have hne : (∑ x ∈ F, f x) ≠ 0 := by
    have he : (∑ x ∈ F, f x) = Fintype.card H * (∑ x ∈ F, w x) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x hx => by simp [f,fun u => hfix u x hx]
    rw [he]
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hwF
  by_contra! hn
  have hs : (∑ x ∈ g.support, f x) = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    let t := u.val.val
    have ht : t ∈ G := u.val.prop
    have ham : F ⊆ (t*g*t⁻¹).support := by
      rw [support_conj]
      exact fun x hx => mem_map.mpr ⟨x,hF hx,hfix u x hx⟩
    have hs := hn _ (G.mul_mem (G.mul_mem ht hg) (G.inv_mem ht)) hc.conj ham card_support_conj.symm
    rw [support_conj,Finset.sum_map] at hs
    exact hs
  have hcompl := Finset.sum_add_sum_compl g.support f
  rw [hs,hsum,zero_add] at hcompl
  have hpos : 0 < (g.supportᶜ : Finset A).card := by
    rw [card_compl,← Nat.card_eq_fintype_card];omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
  have hba : b ∉ F := fun h => (mem_compl.mp hb) (hF h)
  have heq : ((g.supportᶜ : Finset A).card : ℂ) * f b = 0 := by
    rw [← hcompl, ← nsmul_eq_mul,← Finset.sum_const]
    exact sum_congr rfl fun x hx => hf b x hba (fun h => mem_compl.mp hx (hF h))
  have hb0 := (mul_eq_zero.mp heq).resolve_left (by exact_mod_cast hpos.ne')
  apply hne
  rw [← hsum]
  exact sum_subset (subset_univ F) fun x _ hx => (hf x b hx hba).trans hb0
end SunShort

/- A proper block system forces a periodic intersection on the support. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

set_option maxHeartbeats 900000 in
lemma joint_nonperiodic (hg : g ∈ G) (hh : h ∈ G) (hc : g.IsCycle) (hc' : h.IsCycle)
    (ha : a ∈ g.support) (ha' : a ∈ h.support)
    (he : g.support.card = h.support.card)
    (hs : ∀ d : ℕ, 0 < d → d < g.support.card →
      (∀ x ∈ h.support, (g^d) x ∈ h.support) → False) :
    let W := ((g.support : Set A) ∪ (h.support : Set A))ᶜ
    IsPreprimitive (fixingSubgroup G W) (ofFixingSubgroup G W) := by
  intro W
  let U := ofFixingSubgroup G W
  let H := fixingSubgroup G W
  have hW (x : U) : x.val ∈ g.support ∨ x.val ∈ h.support :=
    Classical.byContradiction fun hx => x.prop hx
  let z : U := ⟨a,fun hn => hn (Or.inl ha)⟩
  have hw : ∀ y ∈ W, y ∉ g.support := fun _ hy h => hy (Or.inl h)
  have hw' : ∀ y ∈ W, y ∉ h.support := fun _ hy h => hy (Or.inr h)
  have ht : IsPretransitive H U := by
    rw [isPretransitive_iff_base z]
    intro x
    rcases hW x with hx|hx
    · obtain ⟨k,_,hk⟩ := (on_support hc).exists_pow_eq ha hx
      exact ⟨⟨_,power_mem hg hw k⟩,Subtype.ext hk⟩
    · obtain ⟨k,_,hk⟩ := (on_support hc').exists_pow_eq ha' hx
      exact ⟨⟨_,power_mem hh hw' k⟩,Subtype.ext hk⟩
  apply IsPreprimitive.of_isTrivialBlock_base z
  intro B hz hb
  have haB : a ∈ Subtype.val '' B := ⟨z,hz,rfl⟩
  by_cases hfull : B = Set.univ
  · exact Or.inr hfull
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  have hne : ¬ g.support ⊆ h.support := by
    intro hsub
    have hgh := Finset.eq_of_subset_of_card_le hsub he.ge
    exact hs 1 (by decide) h2 (by rw [← hgh]; exact fun x hx => (in_support_pow _ _ _).mpr hx)
  have hne' : ¬ h.support ⊆ g.support :=
    fun hsub => hne (Finset.eq_of_subset_of_card_le hsub he.le).symm.subset
  obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp hne
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hne'
  have cover (D : Set U) (hd : IsBlock H D) (hd' : D ≠ Set.univ) (x : A)
      (hxs : x ∈ g.support) (hxt : x ∈ h.support) (hxd : x ∈ Subtype.val '' D) :
      Subtype.val '' D ⊆ (g.support : Set A) ∩ (h.support : Set A) := by
    have huD : ¬ ((g.support : Set A) ∪ (h.support : Set A)) ⊆ Subtype.val '' D := by
      intro h
      apply hd'
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨t,ht,he⟩ := h (hW y)
      exact (show t = y from Subtype.ext he) ▸ ht
    intro y hy
    constructor
    · by_contra hy'
      have h1 := spread hc hxs hxd (projected hg hw hd) hy hy'
      have h2 := spread hc' hxt hxd (projected hh hw' hd) (h1 hu) hu'
      exact huD (Set.union_subset h1 h2)
    · by_contra hy'
      have h2 := spread hc' hxt hxd (projected hh hw' hd) hy hy'
      have h1 := spread hc hxs hxd (projected hg hw hd) (h2 hv) hv'
      exact huD (Set.union_subset h1 h2)
  left
  have hy (y : U) (hy : y ∈ B) : y = z := by
    by_contra hy'
    have hys := (cover B hb hfull a ha ha' haB (Set.mem_image_of_mem _ hy)).1
    obtain ⟨d,hd,heq⟩ := (on_support hc).exists_pow_eq ha hys
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0,pow_zero,one_apply] at heq
      exact hy' (Subtype.ext heq.symm))
    let r : H := ⟨_,power_mem hg hw d⟩
    have hfix : r • B = B := hb.smul_eq_of_mem hz
      ((show r • z = y from Subtype.ext heq).symm ▸ hy)
    apply hs d hd0 hd
    intro x hx
    by_cases hxs : x ∈ g.support
    · obtain ⟨k,_,hk⟩ := (on_support hc).exists_pow_eq ha hxs
      let t : H := ⟨_,power_mem hg hw k⟩
      have hxD : x ∈ Subtype.val '' (t • B) := ⟨t • z,Set.smul_mem_smul_set hz,hk⟩
      have htop : t • B ≠ Set.univ := by
        intro hu
        apply hfull
        simpa using congrArg (fun C : Set U => t⁻¹ • C) hu
      have hxD' : (g^d) x ∈ Subtype.val '' (t • B) := by
        have hrz : r • z ∈ B := hfix ▸ (show r • z ∈ r • B from Set.smul_mem_smul_set hz)
        refine ⟨t • (r • z),Set.smul_mem_smul_set hrz,?_⟩
        change (g^k) ((g^d) a) = (g^d) x
        rw [← hk,← mul_apply,← mul_apply,← pow_add,← pow_add,add_comm]
      exact (cover (t • B) (hb.translate t) htop x hxs hx hxD hxD').2
    · rwa [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hxs)]
  exact fun x hx y hy' => (hy x hx).trans (hy y hy').symm
end SunShort

/- From a pair of intersecting cycles to multiple transitivity. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma more (hG : IsPreprimitive G A) (hg : g ∈ G) (hh : h ∈ G)
    (hc : g.IsCycle) (hc' : h.IsCycle) (ha : a ∈ g.support) (ha' : a ∈ h.support)
    (he : g.support.card = h.support.card)
    (hs : ∀ d : ℕ, 0 < d → d < g.support.card →
      (∀ x ∈ h.support, (g^d) x ∈ h.support) → False)
    {t : ℕ} (ht : 2 ≤ t)
    (hbound : t + (g.support ∪ h.support).card ≤ Nat.card A + 1) :
    IsMultiplyPretransitive G A t := by
  let S := (g.support : Set A) ∪ (h.support : Set A)
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  have hub : g.support.card ≤ (g.support ∪ h.support).card :=
    card_le_card subset_union_left
  have hcard : S.ncard = (g.support ∪ h.support).card := by
    unfold S
    rw [← Finset.coe_union,Set.ncard_coe_finset]
  have hv := Set.ncard_add_ncard_compl S
  let k := Sᶜ.ncard - 1
  have hk : Sᶜ.ncard = k+1 := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    have := hG.isMultiplyPreprimitive hk (by omega)
      (joint_nonperiodic hg hh hc hc' ha ha' he hs)
    exact IsMultiplyPreprimitive.isMultiplyPretransitive ..
  exact isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)

/- Every primitive permutation group containing a cycle shorter than
half the degree contains the alternating group. -/
set_option maxHeartbeats 600000 in
lemma half (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hs : 2*g.support.card < Nat.card A) : alternatingGroup A ≤ G := by
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.support.card by omega)
  obtain ⟨w,hwa,hw,hvan⟩ := weights hc ha
  have hS := hvan g.support 1 (by decide) h2 (fun x hx => (in_support_pow g 1 x).mpr hx)
  have step (k : ℕ) (hk : 2 ≤ k) (hlt : k ≤ g.support.card) :
      IsMultiplyPretransitive G A k := by
    induction k, hk using Nat.le_induction with
    | base => exact twice hG hg hc (by omega)
    | succ k hk ih =>
      have hi := ih (by omega)
      obtain ⟨F,hF,hcF,hwF⟩ := subset_sum ha hwa hS (k-1) (by omega) (by omega)
      have hu : IsMultiplyPretransitive G A (F.card+1) := by
        rw [show F.card+1 = k by omega]
        exact hi
      obtain ⟨h,hh,hcy,hF',he,hne⟩ := hit hg hc (by omega) w hw F hF hwF
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
      apply more hG hg hh hc hcy (hF hx) (hF' hx) he _ (by omega)
      · have hi' := card_le_card (show F ⊆ g.support ∩ h.support from subset_inter hF hF')
        have := card_union_add_card_inter g.support h.support
        omega
      · exact fun d hd hd' hp => hne (hvan h.support d hd hd' hp)
  exact alternating hG hg hc (by omega) (step _ h2 le_rfl)
end SunShort

/- Cardinal constraints imposed by the orbits of a subgroup. -/
namespace SunPartitions
open MulAction
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

omit [Finite A] in
lemma orbit_dvd {B : Set A} (hB : IsBlock G B) {a : A} (ha : a ∈ B) :
    (orbit G B).ncard ∣ (orbit G a).ncard := by
  rw [← index_stabilizer, ← index_stabilizer]
  exact Subgroup.index_dvd_of_le (hB.stabilizer_le ha)

omit [Finite A] in
lemma stable {B : Set A} (h : (orbit G B).ncard = 1) (σ : G) (i : A) :
    σ • i ∈ B ↔ i ∈ B := by
  obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp h
  have hall (C : Set A) (hc : C ∈ orbit G B) : C = b := Set.mem_singleton_iff.mp (hb ▸ hc)
  have ht : σ • B = B :=
    (hall _ (mem_orbit B σ)).trans (hall _ (mem_orbit_self _)).symm
  have hiff : σ • i ∈ σ • B ↔ i ∈ B := Set.smul_mem_smul_set_iff
  rwa [ht] at hiff

end SunPartitions

/- Transport a block to a specified root. -/
namespace SunPartitions
open MulAction
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma translate_to [ht : IsPretransitive G A] {B : Set A} (hB : IsBlock G B) (h : 1 < B.ncard)
    (a : A) : ∃ C : Set A, IsBlock G C ∧ a ∈ C ∧ C.ncard = B.ncard := by
  obtain ⟨b,hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < B.ncard)
  obtain ⟨σ,hσ⟩ := ht.exists_smul_eq b a
  exact ⟨σ • B, hB.translate σ, ⟨b,hb,hσ⟩,Set.ncard_smul_set _ _⟩

end SunPartitions

/- Put the constraints from the two neighboring integers on the same block. -/
namespace SunPartitions
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open SunBasic

lemma block_congruences {b k n p : ℕ} (hp : p.Prime) (hd : p ∣ n+1)
    (hb : 1 < b) (hk : 1 < k) (hf : b*k = n) (h : p ∣ n-b) :
    p ∣ b+1 ∧ p ∣ k-1 := by
  have hle : b ≤ n := hf ▸ Nat.le_mul_of_pos_right b (by omega)
  have h1 : p ∣ b+1 := by
    rw [show b+1 = n+1-(n-b) by omega]
    exact Nat.dvd_sub hd h
  have h2 : p ∣ b*(k-1) := by rwa [Nat.mul_sub,mul_one,hf]
  have h3 : ¬p ∣ b := fun he => hp.not_dvd_one ((Nat.dvd_add_right he).mp h1)
  exact ⟨h1,(hp.dvd_mul.mp h2).resolve_left h3⟩

end SunPartitions

/- A unit-leading divisor of X^e−1 over a commutative ring has an e-th
power relation between its leading and constant coefficients. Applied modulo
divisors of n+1 and n+2 this constrains both leading coefficients and excludes
absolute leading coefficient two. The coefficient and sparse polynomial
identities are due to @MrSeizy. -/
namespace SunResultantProof
open Polynomial OeisA217785
private theorem series_expansion (K : Type*) [Ring K] (n : ℕ) :
    (polyS n).map (Int.castRingHom K) =
      ∑ j ∈ Finset.range (n + 1), C ((j : K) + 1) * X ^ j := by
  simp [polyS, Polynomial.map_sum]

private theorem series_succ (K : Type*) [Ring K] (n : ℕ) :
    (polyS (n + 1)).map (Int.castRingHom K) =
      (polyS n).map (Int.castRingHom K) + C ((n : K) + 2) * X ^ (n + 1) := by
  rw [series_expansion K (n + 1), Finset.sum_range_succ, series_expansion K n]
  push_cast
  norm_num [add_assoc]

private theorem series_coeff (K : Type*) [Ring K] (n i : ℕ) :
    ((polyS n).map (Int.castRingHom K)).coeff i = if i ≤ n then (i : K) + 1 else 0 := by
  classical
  simp only [series_expansion, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private theorem series_degree_le (K : Type*) [Ring K] (n : ℕ) :
    ((polyS n).map (Int.castRingHom K)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [series_coeff, if_neg (not_le.mpr hm)]

private theorem series_sparse (K : Type*) [CommRing K] (n : ℕ) :
    (1 - X)^2 * ((polyS n).map (Int.castRingHom K)) =
      1 - C ((n : K) + 2) * X^(n+1) + C ((n : K) + 1) * X^(n+2) := by
  induction n with
  | zero =>
    simp [series_expansion, pow_succ, map_ofNat]
    ring
  | succ n ih =>
    rw [series_succ, mul_add, ih]
    simp only [Nat.cast_succ, pow_succ, map_add, map_one, map_ofNat]
    ring

theorem sunDegree (n : ℕ) : (polyS n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa using series_degree_le ℤ n
  · have hc := series_coeff ℤ n n
    simp at hc
    rw [hc]
    positivity

private theorem telescope (n : ℕ) (z : ℂ) :
    (1-z) * (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) =
      (∑ k ∈ Finset.range (n+1), z^k) - ((n:ℂ)+1)*z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n+1), Finset.sum_range_succ (n := n+1)]
    push_cast
    rw [mul_add, ih, pow_succ z (n+1)]
    ring

/-- Every complex root of Sun's polynomial lies strictly inside the unit circle. -/
theorem root_norm_lt_one (n : ℕ) (z : ℂ) (hz : aeval z (polyS n) = 0) : ‖z‖ < 1 := by
  classical
  have hz' : (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) = 0 := by
    simpa [polyS] using hz
  have hg := telescope n z
  rw [hz', mul_zero] at hg
  have hw : (∑ k ∈ Finset.range (n+1), (((n:ℂ)+1)-(k:ℂ))*z^k) =
      ((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), (((n:ℂ)+2)*z^k - ((k:ℂ)+1)*z^k) := by
        apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz', sub_zero, sub_eq_zero.mp hg.symm]; ring
  by_contra! H
  have hle : ‖((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1)‖ ≤ ((n:ℝ)+1)^2 * ‖z‖^n := by
    rw [← hw]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range (n+1), ((n:ℝ)+1)*‖z‖^n := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
        have hh : 0 ≤ (n:ℝ)+1-k := by exact_mod_cast (show (k:ℤ) ≤ n+1 by omega) |> sub_nonneg.mpr
        have hnrm : ‖((n:ℂ)+1)-(k:ℂ)‖ = (n:ℝ)+1-k := by
          rw [show ((n:ℂ)+1)-(k:ℂ) = (( (n:ℝ)+1-k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        rw [norm_mul, hnrm, norm_pow]
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) (pow_le_pow_right₀ H hkn)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = _ := by simp; ring
  have N (a : ℕ) : ‖(a : ℂ)‖ = (a:ℝ) := by simp
  rw [norm_mul, norm_mul, norm_pow, show (n:ℂ)+2 = ((n+2:ℕ):ℂ) by push_cast; rfl,
    show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by push_cast; rfl, N, N, pow_succ] at hle
  push_cast at hle
  have hp : 0 < ‖z‖^n := pow_pos (by linarith) _
  have hl := mul_le_mul_of_nonneg_left H (show 0 ≤ ((n:ℝ)+2)*((n:ℝ)+1)*‖z‖^n by positivity)
  nlinarith [mul_pos (show 0 < (n:ℝ)+1 by positivity) hp]

private lemma norm_prod_lt_one (s : Multiset ℂ) (hs : s ≠ 0) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z t ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ht : ‖t.prod‖ ≤ 1 := by
      by_cases he : t = 0
      · simp [he]
      · exact (ih he (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    rw [Multiset.prod_cons, norm_mul]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt (by simpa using hz)

private lemma c0 (n : ℕ) : (polyS n).coeff 0 = 1 := by simpa using series_coeff ℤ n 0

/-- A divisor of Sun's polynomial with unit leading coefficient is a unit.
Indeed, a nonconstant such factor would have nonzero integer constant term
of absolute value strictly less than one. -/
theorem unit_of_unit_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n) (hl : IsUnit a.leadingCoeff) :
    IsUnit a := by
  by_cases hdeg : a.natDegree = 0
  · have h : a = C a.leadingCoeff := by simpa [leadingCoeff, hdeg] using eq_C_of_natDegree_eq_zero hdeg
    rw [h]; exact isUnit_C.mpr hl
  obtain ⟨b,hb⟩ := ha
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb, coeff_mul] using (c0 n).symm⟩
  let j := Int.castRingHom ℂ
  let A := a.map j
  have hsplit : A.Splits := IsAlgClosed.splits _
  have had : A.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hne : A.roots ≠ 0 := by
    intro h
    rw [← had, hsplit.natDegree_eq_card_roots, h, Multiset.card_zero] at hdeg
    contradiction
  have hsmall : ‖A.roots.prod‖ < 1 := by
    apply norm_prod_lt_one _ hne
    intro z hz
    apply root_norm_lt_one n z
    rw [hb, map_mul]
    have he := (mem_roots'.mp hz).2
    have hev : aeval z a = 0 := by simpa [A, j, IsRoot.def, eval_map, aeval_def] using he
    simp [hev]
  have habs {m : ℤ} (hm : IsUnit m) : ‖j m‖ = 1 := by
    rcases Int.isUnit_iff.mp hm with h | h <;> simp [j,h]
  have he := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_injective Int.cast_injective a
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hlead, habs hl, one_mul] at he
  have hc : A.coeff 0 = j (a.coeff 0) := coeff_map ..
  rw [hc] at he
  rw [habs hunit] at he
  linarith

private theorem coeff_at (n i : ℕ) (hi : i ≤ n) : (polyS n).coeff i = i+1 := by
  simpa [hi] using series_coeff ℤ n i

private theorem lc_abs (n : ℕ) : (polyS n).leadingCoeff.natAbs = n+1 := by
  rw [leadingCoeff, sunDegree, coeff_at n n le_rfl, ← Int.natCast_succ]
  rfl

private theorem unit_constant {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) : IsUnit (a.coeff 0) := by
  obtain ⟨b,h⟩ := ha
  apply isUnit_of_dvd_one
  refine ⟨b.coeff 0, ?_⟩
  simpa [h, coeff_mul] using (coeff_at n 0 (Nat.zero_le _)).symm

/-- Each prime divisor of the leading coefficient belongs to only one side of
an integral factorization. The coefficient just below the leading term is n. -/
theorem coprime_leading {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) :
    a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs := by
  by_contra h
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let : Fact p.Prime := ⟨hp⟩
  let j := Int.castRingHom (ZMod p)
  have drop (v : ℤ[X]) (hv : v ∣ polyS n) (hpd : p ∣ v.leadingCoeff.natAbs) :
      (v.map j).natDegree < v.natDegree := by
    have hvconst : v.natDegree ≠ 0 := by
      intro h0
      have hunit := unit_constant hv
      have hl : IsUnit v.leadingCoeff := by simpa [leadingCoeff,h0] using hunit
      exact hp.not_dvd_one ((Int.isUnit_iff_natAbs_eq.mp hl) ▸ hpd)
    have hj : j v.leadingCoeff = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using hpd))
    exact lt_of_le_of_ne natDegree_map_le (fun he => ((natDegree_map_eq_iff.mp he).resolve_right hvconst) hj)
  have ha := drop a ⟨b,hab⟩ hpa
  have hb := drop b ⟨a,hab.trans (mul_comm ..)⟩ hpb
  have hf : polyS n ≠ 0 := by
    intro he
    have hc := coeff_at n 0 (Nat.zero_le _)
    simp [he] at hc
  have ha0 : a ≠ 0 := fun he => hf (by simp [hab,he])
  have hb0 : b ≠ 0 := fun he => hf (by simp [hab,he])
  have hd := sunDegree n
  rw [hab, natDegree_mul ha0 hb0] at hd
  have hpn : p ∣ n+1 := by
    rw [← lc_abs, hab, leadingCoeff_mul, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left hpa _
  have hnz : j (n:ℤ) ≠ 0 := by
    intro he
    have hdn : p ∣ n := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hdn).mpr hpn)
  have low : n-1 ≤ ((polyS n).map j).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_map, coeff_at _ _ (Nat.sub_le ..)]
    have he : ((n-1 : ℕ):ℤ)+1 = n := by omega
    rwa [he]
  rw [hab, Polynomial.map_mul] at low
  have hi : (a.map j * b.map j).natDegree ≤ _ := natDegree_mul_le
  omega

private theorem two_le_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n)
    (h : 0 < a.natDegree) : 2 ≤ a.leadingCoeff.natAbs := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at h
  have hlpos := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr ha0)
  have hl1 : a.leadingCoeff.natAbs ≠ 1 := by
    intro h1
    have hu := unit_of_unit_leading n ha (Int.isUnit_iff_natAbs_eq.mpr h1)
    simp [natDegree_eq_zero_of_isUnit hu] at h
  omega

/-- Take the resultant with X^m or with 1. The answers agree whenever a
unit-leading polynomial divides their difference. -/
theorem coeff_relation {R : Type*} [CommRing R] (A : R[X]) (m : ℕ) (hm : 0 < m)
    (hl : IsUnit A.leadingCoeff) (hd : A ∣ X^m-1) :
    A.leadingCoeff^m = (-1)^(A.natDegree*m) * (A.coeff 0)^m := by
  nontriviality R
  obtain ⟨q,hq⟩ := hd
  have hM : (X^m-1 : R[X]).natDegree = m := by
    apply natDegree_eq_of_degree_eq_some
    simpa using degree_sub_eq_left_of_degree_lt (show (1 : R[X]).degree < (X^m).degree by simp [hm])
  have q0 : q ≠ 0 := by intro he; simp [hq,he] at hM; omega
  have hlead : A.leadingCoeff*q.leadingCoeff ≠ 0 := by
    intro h
    exact (leadingCoeff_ne_zero.mpr q0) ((hl.mul_right_inj).mp (h.trans (mul_zero _).symm))
  have hsum : q.natDegree + A.natDegree ≤ m := by
    rw [Nat.add_comm, ← natDegree_mul' hlead, ← hq, hM]
  have he := resultant_add_mul_right A (1:R[X]) q A.natDegree m hsum le_rfl
  rw [← hq, add_sub_cancel, resultant_X_pow_right _ _ _ le_rfl,
    resultant_one_right] at he
  exact he.symm

/-- Either arithmetic neighbor of n makes a power of X congruent to 1
modulo the whole Sun polynomial. -/
theorem divides_torsion {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) :
    (polyS n).map (Int.castRingHom (ZMod u)) ∣ X^e-1 := by
  have hz := (ZMod.natCast_eq_zero_iff e u).mpr hu
  have hs := series_sparse (ZMod u) n
  rcases hn with rfl | rfl
  · have h1 : (n:ZMod u)+1 = 0 := by simpa using hz
    have h2 : (n:ZMod u)+2 = 1 := by linear_combination h1
    rw [h1,h2,C_0,C_1,one_mul,zero_mul,add_zero] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring
  · have h2 : (n:ZMod u)+2 = 0 := by simpa using hz
    have h1 : (n:ZMod u)+1 = -1 := by linear_combination h2
    rw [h1,h2,C_0,zero_mul,sub_zero,map_neg,C_1,neg_one_mul] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring

private theorem sign_power {R : Type*} [CommRing R] (k : ℕ) :
    (-1:R)^k = 1 ∨ (-1:R)^k = -1 := by
  rcases Nat.even_or_odd k with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- The residue of the e-th power of a factor's absolute leading coefficient
is the e-th power of an integer unit, for composite moduli as well as primes. -/
theorem leading_sign {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 ∨ (a.leadingCoeff.natAbs : ZMod u)^e = (-1)^e := by
  let j := Int.castRingHom (ZMod u)
  let A := a.map j
  nontriviality ZMod u
  have he : 0 < e := by rcases hn with rfl | rfl <;> omega
  have hv : IsUnit (a.leadingCoeff.natAbs : ZMod u) := (ZMod.isUnit_iff_coprime ..).mpr hcop
  have hab : j a.leadingCoeff = (a.leadingCoeff.natAbs : ZMod u) ∨
      j a.leadingCoeff = -(a.leadingCoeff.natAbs : ZMod u) := by
    rcases Int.natAbs_eq a.leadingCoeff with h | h
    · exact Or.inl (by simpa [j] using congrArg j h)
    · exact Or.inr (by simpa [j] using congrArg j h)
  have hl : IsUnit (j a.leadingCoeff) := hab.elim (fun h => h ▸ hv) (fun h => h ▸ hv.neg)
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero _ hl.ne_zero
  have hrel := coeff_relation A e he (hlead ▸ hl) ((map_dvd j ha).trans (divides_torsion hn hu))
  have hconst : A.coeff 0 = 1 ∨ A.coeff 0 = -1 := by
    change (a.map j).coeff 0 = 1 ∨ (a.map j).coeff 0 = -1
    rw [coeff_map]
    rcases Int.isUnit_iff.mp (unit_constant ha) with h | h <;> simp [h]
  rw [hlead, pow_mul, ← mul_pow] at hrel
  have hsign : (-1:ZMod u)^A.natDegree * A.coeff 0 = 1 ∨
      (-1:ZMod u)^A.natDegree * A.coeff 0 = -1 := by
    rcases sign_power (R := ZMod u) A.natDegree with h | h <;> rcases hconst with hc | hc <;> simp [h,hc]
  rcases hab with h | h
  · rw [h] at hrel
    rcases hsign with h' | h' <;> simp_all
  · rw [h] at hrel
    have heq := congrArg (fun z : ZMod u => (-1)^e * z) hrel
    rw [← mul_pow, neg_one_mul, neg_neg, ← mul_pow, neg_one_mul] at heq
    rcases hsign with h' | h' <;> simp_all

theorem leading_even {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) (he : Even e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 := by
  simpa only [he.neg_one_pow, or_self] using leading_sign hn hu ha hcop

private theorem cancel_minFac_power {M : ℕ} (hM : 1 < M) {x : ZMod M.minFac}
    (hx : x^M = 1) : x = 1 := by
  let q := M.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let : Fact q.Prime := ⟨hq⟩
  change (x : ZMod q) = 1
  have hne : x ≠ 0 := by intro he; rw [he, zero_pow (by omega : M ≠ 0)] at hx; exact zero_ne_one hx
  have hco : M.Coprime (q-1) := Nat.coprime_of_lt_minFac (by have := hq.two_le; omega)
    (by change q-1<q; have := hq.two_le; omega)
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne))
  change orderOf x ∣ M.gcd (q-1) at ho
  rw [hco.gcd_eq_one] at ho
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)

/-- Every factor's leading coefficient is ±1 modulo the smallest prime
dividing n+2. -/
theorem next_minFac {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = 1 ∨
      (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = -1 := by
  obtain ⟨b,h⟩ := ha
  have hprod : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1 := by rw [← lc_abs n,h,leadingCoeff_mul,Int.natAbs_mul]
  have hdiv : a.leadingCoeff.natAbs ∣ n+1 := ⟨_,hprod.symm⟩
  have hc : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hq := Nat.minFac_dvd (n+2)
  have hpow := leading_sign (Or.inr rfl) hq (show a ∣ polyS n from ⟨b,h⟩)
    ((hc.coprime_dvd_left hdiv).coprime_dvd_right hq)
  rcases hpow with hh | hh
  · left; exact cancel_minFac_power (by omega) hh
  · right
    have hz : (-(a.leadingCoeff.natAbs : ZMod (n+2).minFac))^(n+2) = 1 := by
      rw [neg_eq_neg_one_mul, mul_pow,hh, ← mul_pow]; simp
    have := cancel_minFac_power (by omega) hz
    exact neg_eq_iff_eq_neg.mp this

private theorem three_of_two_sq {q : ℕ} (hq : q.Prime) (h : (2 : ZMod q)^2 = 1) : q = 3 := by
  have hz : (3:ZMod q) = 0 := by linear_combination h
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
  exact ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hd).symm

/-- No factor of positive degree can have absolute leading coefficient two
when its complementary factor also has positive degree. -/
theorem no_two {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) (hb : 0 < b.natDegree) :
    a.leadingCoeff.natAbs ≠ 2 := by
  intro he
  let B := b.leadingCoeff.natAbs
  have hB : 2 ≤ B := two_le_leading n ⟨a,hab.trans (mul_comm ..)⟩ hb
  have hn : n+1 = 2*B := by rw [← lc_abs n,hab,leadingCoeff_mul,Int.natAbs_mul,he]
  have hco : a.leadingCoeff.natAbs.Coprime B := coprime_leading hab
  have hp : B.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd B
  have hdN : B.minFac ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have heven : Even (n+1) := hn ▸ even_two_mul _
  have hh := leading_even (Or.inl rfl) hdN heven
    (show a ∣ polyS n from ⟨b,hab⟩) (hco.coprime_dvd_right hd)
  rw [he,hn,pow_mul] at hh
  have h3 := three_of_two_sq hp (cancel_minFac_power (by omega) (by simpa using hh))
  have hs := next_minFac (show a ∣ polyS n from ⟨b,hab⟩)
  rw [he] at hs
  have hp' : (n+2).minFac.Prime := Nat.minFac_prime (by omega)
  have h3' := three_of_two_sq hp' (by rcases hs with h | h <;> norm_cast at h <;> simp [h])
  rw [h3] at hd
  have h3N : 3 ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have h3N' := Nat.minFac_dvd (n+2)
  rw [h3'] at h3N'
  exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_right h3N).mpr h3N')

theorem constraints : ∀ (n : ℕ) (a b : ℤ[X]), polyS n = a*b → 0 < a.natDegree → 0 < b.natDegree →
  let A := a.leadingCoeff.natAbs
  let B := b.leadingCoeff.natAbs
  3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
    ∀ L e u : ℕ, (L = A ∨ L = B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
      (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e := by
  intro n a b h ha hb
  have h' := h.trans (mul_comm ..)
  have had : a ∣ polyS n := ⟨b,h⟩
  have hbd : b ∣ polyS n := ⟨a,h'⟩
  have ha2 := two_le_leading n had ha
  have hb2 := two_le_leading n hbd hb
  have hna := no_two h hb
  have hnb := no_two h' ha
  refine ⟨by omega, by omega, ?_, coprime_leading h, ?_⟩
  · rw [← lc_abs n, h, leadingCoeff_mul, Int.natAbs_mul]
  · intro L e u hL he hu hc
    rcases hL with rfl | rfl
    · exact leading_sign he hu had hc
    · exact leading_sign he hu hbd hc

lemma leading_obstruction {n : ℕ} (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ A B : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
      ∀ L e u : ℕ, (L=A ∨ L=B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
        (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e := by
  by_contra hex
  apply hi
  let f := polyS n
  have hd : f.natDegree = n := sunDegree n
  have hc : f.coeff 0 = 1 := by simpa [f] using series_coeff ℤ n 0
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => (show 0 < n from hn).ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  exact hex ⟨_, _, constraints n a b hab ha hb⟩

end SunResultantProof

namespace SunBasic
open Polynomial OeisA217785
open scoped Classical
set_option maxHeartbeats 800000 in
lemma sign_obstruction {n : ℕ} (hn : 1 ≤ n) (he : Even n)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ¬ (MulAction.toPermHom f.Gal A).range ≤ alternatingGroup A := by
  intro f A h
  have hs : f.Separable := separable n
  let L := f.SplittingField
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let e := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨d,hdet⟩ := SunSign.determinant_fixed (L := L) f e
    (fun σ => Equiv.Perm.mem_alternatingGroup.mp (h ⟨σ,rfl⟩))
  have hid := SunSign.discriminant_identity he (SplittingField.splits f) e
  rw [← hdet] at hid
  apply hx
  apply SunSign.exceptional hn he d
  apply (algebraMap ℚ L).injective
  simpa only [map_mul, map_pow, map_neg, map_one, map_div₀, map_add, map_natCast, map_ofNat]
    using hid

end SunBasic

open SunBasic

/- Orders and the Newton polygon at a neighbor prime.

Put M=n+2 and write x for the reciprocal of a root. Then
x^M = M*x - (M-1). At a prime p > 3 dividing M*(M-1) with
multiplicity a, translate by 1. The terms of degrees 0 and 1
cancel. The lower vertices occur at 2,p,p²,...,p^a. For the
successive widths p-2, p*(p-1), ..., p^(a-1)*(p-1), the roots
of positive order fall into layers of the corresponding size.
The order on each layer is the ramification index divided by
its width. The proof counts terms in the elementary symmetric
functions at the vertices, without assuming a polygon theorem.

The product of 1-x over each inertia orbit lies in the inertia
fixed field, so the width divides the orbit size. Hence inertia
acts transitively on that layer. To separate the first layer
from the others we also need orders of differences of pairs.
Taylor expansion at a root and the action on successive ideal
quotients show that a power of p*(p-1) kills the action outside
the first layer. This is coprime to p-2. -/
namespace SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hp : P.IsMaximal]
  {x y : R} {m n : ℕ}

omit hp in
lemma exact_eq (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : (multiplicity P (Ideal.span {x})) = m := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.1
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.2

lemma exact_ord (P : Ideal R) [hP : P.IsMaximal] (hx : x ≠ 0) : (x ∈ P^((multiplicity P (Ideal.span {x}))) ∧ x ∉ P^(((multiplicity P (Ideal.span {x})))+1)) := by
  classical
  have h : ∃ n : ℕ, x ∉ P^n := by
    by_contra! he
    have ht : x ∈ ⨅ n : ℕ, P^n := Ideal.mem_iInf.mpr he
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP.isPrime.ne_top,Ideal.mem_bot] at ht
    exact hx ht
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≠ 0 := fun hh => h1 (by simp [hh])
  have he : (x ∈ P^(Nat.find h - 1) ∧ x ∉ P^((Nat.find h - 1)+1)) := by
    refine ⟨by_contradiction (Nat.find_min h (by omega)),?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  rwa [(exact_eq he)]

omit hp in
lemma exact_unique (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (g : (x ∈ P^n ∧ x ∉ P^(n+1))) : m = n := (exact_eq h).symm.trans (exact_eq g)

omit hp in
lemma exact_emul (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : emultiplicity P (Ideal.span {x}) = ↑m := by
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact h

lemma exact_mul (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (g : (y ∈ P^n ∧ y ∉ P^(n+1))) (h0 : P ≠ ⊥) : ((x*y) ∈ P^(m+n) ∧ (x*y) ∉ P^((m+n)+1)) := by
  have ht : emultiplicity P (Ideal.span {x*y}) = ↑(m+n) := by
    rw [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul (Ideal.prime_of_isPrime h0 hp.isPrime),
      (exact_emul h),(exact_emul g),Nat.cast_add]
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem] at ht
  exact ht

omit [IsDedekindDomain R] hp in
lemma unit (hx : x ∉ P) : (x ∈ P^0 ∧ x ∉ P^(0+1)) := ⟨by simp,by simpa using hx⟩

lemma exact_pow (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (h0 : P ≠ ⊥) (k : ℕ) : ((x^k) ∈ P^(k*m) ∧ (x^k) ∉ P^((k*m)+1)) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact unit (fun h => hp.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (exact_mul ih) h h0

omit [IsDedekindDomain R] hp in
lemma exact_pos (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : 0 < m ↔ x ∈ P := by
  constructor
  · exact fun he => Ideal.pow_le_self he.ne' h.1
  · intro he
    by_contra! hn
    exact h.2 (by simpa [show m = 0 by omega] using he)

omit [IsDedekindDomain R] hp in
lemma exact_nz (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : x ≠ 0 := by
  rintro rfl
  exact h.2 (Ideal.zero_mem _)

omit [IsDedekindDomain R] hp in
lemma exact_lower (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (hn : n ≤ m) : x ∈ P^n := Ideal.pow_le_pow_right hn h.1

omit [IsDedekindDomain R] hp in
lemma exact_add_hi (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (hy : y ∈ P^(m+1)) : ((x+y) ∈ P^m ∧ (x+y) ∉ P^(m+1)) := by
  refine ⟨(P^m).add_mem h.1 (Ideal.pow_le_pow_right (by omega : m ≤ m+1) hy),fun he => h.2 ?_⟩
  simpa using (P^(m+1)).sub_mem he hy

lemma exact_div (h : ((x*y) ∈ P^n ∧ (x*y) ∉ P^(n+1))) (g : (x ∈ P^m ∧ x ∉ P^(m+1))) (h0 : P ≠ ⊥) :
    m ≤ n ∧ (y ∈ P^(n-m) ∧ y ∉ P^((n-m)+1)) := by
  have hy := exact_ord P (right_ne_zero_of_mul (exact_nz h))
  rw [(exact_unique h) ((exact_mul g) hy h0),Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,hy⟩
end SunNewton

namespace SunNewton
variable {p a M k i : ℕ}

lemma double_choose (hM : 2 ≤ M) (hk : 2 ≤ k) :
    M.choose k * (k*(k-1)) = M*(M-1)*(M-2).choose (k-2) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
  rw [hu,hv,add_comm 2 u,add_comm 2 v,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [show v+2-1 = v+1 by omega,show u+2-1 = u+1 by omega]
  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq (u+1) (v+1),mul_assoc,
    ← Nat.add_one_mul_choose_eq, mul_assoc]

lemma choose_prev (hp : p.Prime) (hd : p^i ∣ M) (hk : k < p^i) (hm : 0 < M) :
    ¬ p ∣ (M-1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    have hv : p ∣ M.choose (k+1) := by
      have h1 : p^i ∣ M.choose (k+1) * (k+1) := by
        have hh := Nat.add_one_mul_choose_eq (M-1) k
        rw [Nat.sub_add_cancel hm] at hh
        rw [← hh]
        exact dvd_mul_of_dvd_left hd _
      by_contra hn
      have hcop := (hp.coprime_iff_not_dvd.mpr hn).pow_left i
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk (hcop.dvd_of_dvd_mul_left h1)
    have h2 := Nat.choose_succ_succ (M-1) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at h2
    rw [h2] at hv
    exact fun h => ih (by omega) ((Nat.dvd_add_left h).mp hv)

lemma choose_power (hp : p.Prime) (hd : p^i ∣ M) (hm : 0 < M) :
    (M.choose (p^i)).factorization p + i = M.factorization p := by
  have ht : 0 < p^i := pow_pos hp.pos _
  have he := Nat.add_one_mul_choose_eq (M-1) (p^i-1)
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel ht] at he
  have h1 := choose_prev hp hd (by omega : p^i-1 < p^i) hm
  have h2 := Nat.le_of_dvd hm hd
  have h3 := congrArg (fun z : ℕ => z.factorization p) he

  rw [Nat.factorization_mul hm.ne' (Nat.choose_pos (by omega)).ne',
    Nat.factorization_mul (Nat.choose_pos h2).ne' ht.ne', Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_pow, Finsupp.smul_apply,
    hp.factorization_self, smul_eq_mul, mul_one,add_zero] at h3
  exact h3.symm

lemma choose_node (hp : p.Prime) (hi : 1 ≤ i) (hM : 2 ≤ M)
    (hd : p^i ∣ M ∨ p^i ∣ M-1) :
    (M.choose (p^i)).factorization p + i = (M*(M-1)).factorization p := by
  have ht := pow_dvd_pow p hi
  rw [pow_one] at ht
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hd with h|h
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub (ht.trans h) hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
    exact choose_power hp h (by omega)
  · have hn : ¬p ∣ M := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub hh (ht.trans h))
    have hlt := Nat.le_of_dvd (by omega : 0 < M-1) h
    have hn' : ¬p ∣ M-p^i := fun hh => hn (by
      simpa [Nat.sub_add_cancel (by omega : p^i ≤ M)] using dvd_add hh ht)
    have he := Nat.choose_mul_succ_eq (M-1) (p^i)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at he
    have hf := congrArg (fun z : ℕ => z.factorization p) he

    rw [Nat.factorization_mul (Nat.choose_pos hlt).ne' (by omega),
      Nat.factorization_mul (Nat.choose_pos (by omega)).ne' (by omega),Finsupp.add_apply,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hn',add_zero,add_zero] at hf
    rw [Nat.factorization_eq_zero_of_not_dvd hn,zero_add,← hf]
    exact choose_power hp h (by omega)
end SunNewton

namespace SunNewton
variable {p a M i k : ℕ}

lemma split_pow (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    p^i ∣ M ∨ p^i ∣ M-1 := by
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hi
  by_cases h : p ∣ M
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub h hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hi
    exact Or.inl ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)
  · rw [Nat.factorization_eq_zero_of_not_dvd h,zero_add] at hi
    exact Or.inr ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)

lemma split_bound (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : p^i ≤ M := by
  rcases split_pow hp hM hi with h|h
  · exact Nat.le_of_dvd (by omega) h
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)

lemma choose_lower (_hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    (M*(M-1)).factorization p ≤ (M.choose k).factorization p + (k*(k-1)).factorization p := by
  have hv := congrArg (fun z : ℕ => z.factorization p) (double_choose (by omega : 2 ≤ M) hk)
  rw [Nat.factorization_mul (Nat.choose_pos hk').ne' (Nat.mul_pos (by omega) (by omega)).ne',
    Nat.factorization_mul (Nat.mul_pos (by omega) (by omega)).ne' (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply,Finsupp.add_apply] at hv
  omega

lemma node_pos (hp : 2 < p) (i : ℕ) : 2 ≤ (if i = 0 then 2 else p^i) := by
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_le (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : (if i = 0 then 2 else p^i) ≤ M := by
  split
  · exact hM
  · exact split_bound hp hM hi

lemma node_eq (hp : p.Prime) (hp2 : 2 < p) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose ((if i = 0 then 2 else p^i))).factorization p + i = (M*(M-1)).factorization p := by
  by_cases h : i = 0
  · subst i
    have he := double_choose hM (show 2 ≤ 2 from le_rfl)
    have he' : M.choose 2 * 2 = M*(M-1) := by simpa using he
    have hv := congrArg (fun z : ℕ => z.factorization p) he'
    rw [Nat.factorization_mul (Nat.choose_pos hM).ne' (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)] at hv
    exact hv
  rw [if_neg h]
  exact choose_node hp (by omega) hM (split_pow hp hM hi)

lemma dominates (hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ∃ i ≤ (M*(M-1)).factorization p, (if i = 0 then 2 else p^i) ≤ k ∧
      (M*(M-1)).factorization p - i ≤ (M.choose k).factorization p := by
  have := choose_lower hp hk hk'
  let i := (M*(M-1)).factorization p - (M.choose k).factorization p
  refine ⟨i, Nat.sub_le _ _,?_,by unfold i; omega⟩
  split
  · exact hk
  · exact split_bound hp hk (by unfold i; omega)
end SunNewton

namespace SunNewton
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [NumberField L] hp in
lemma under_nat (P : Ideal (𝓞 L)) [P.LiesOver (Ideal.span {(p : ℤ)})] {n : ℕ} :
    (n : 𝓞 L) ∈ P ↔ p ∣ n := by
  have h := Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (n : ℤ)
  rw [Ideal.mem_span_singleton, map_natCast] at h
  exact h.symm.trans (by exact_mod_cast Iff.rfl)

lemma ram_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ((p : 𝓞 L) ∈ P^(P.ramificationIdx ℤ) ∧ (p : 𝓞 L) ∉ P^((P.ramificationIdx ℤ)+1)) := by
  have he := exact_ord P (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  let J := Ideal.span {(p : ℤ)}
  have hJ : J ≠ ⊥ := by simpa [J] using hp.out.ne_zero
  have hmap : J.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx J P hJ]
  rwa [Ideal.ramificationIdx'_spec (n := (multiplicity P (Ideal.span {(p : 𝓞 L)})))
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.1)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.2)]

lemma over_ne (p : ℕ) [h : Fact p.Prime] (P : Ideal (𝓞 L))
    [P.LiesOver (Ideal.span {(p : ℤ)})] : P ≠ ⊥ := by
  have hh := (under_nat (p := p) P).mpr (dvd_refl p)
  intro he
  rw [he,Ideal.mem_bot] at hh
  exact h.out.ne_zero (by exact_mod_cast hh)

lemma nat_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {n : ℕ} (hn : n ≠ 0) :
    ((n : 𝓞 L) ∈ P^(n.factorization p * P.ramificationIdx ℤ) ∧ (n : 𝓞 L) ∉ P^((n.factorization p * P.ramificationIdx ℤ)+1)) := by
  let m := n / p^(n.factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have he : p^(n.factorization p) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have h := (exact_mul ((exact_pow (ram_exact (p := p) P)) (over_ne p P) (n.factorization p)))
    (unit (mt (under_nat (p := p) P).mp hm)) (over_ne p P)
  rwa [← Nat.cast_pow,← Nat.cast_mul,he,add_zero] at h

omit hP in
lemma exact_smul (σ : P.inertia Gal(L/ℚ)) {x : 𝓞 L} {m : ℕ} (hx : (x ∈ P^m ∧ x ∉ P^(m+1))) :
    ((σ.val • x) ∈ P^m ∧ (σ.val • x) ∉ P^(m+1)) := by
  refine ⟨SunLift.preserves σ _ hx.1,fun h => hx.2 ?_⟩
  simpa using SunLift.preserves σ⁻¹ _ h

end SunNewton

namespace SunNewton
variable {p a e d i j w : ℕ}

lemma node_step (hp : 2 < p) (i : ℕ) : (if (i+1) = 0 then 2 else p^(i+1)) = (if i = 0 then 2 else p^i) + (if i = 0 then p-2 else p^i*(p-1)) := by
  simp only [Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 < p) (h : i ≤ j) : (if i = 0 then p-2 else p^i*(p-1)) ≤ (if j = 0 then p-2 else p^j*(p-1)) := by
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 < p) (hi : i < a) :
    ((a-(i+1))*e + (if (i+1) = 0 then 2 else p^(i+1))*d) + e = ((a-i)*e + (if i = 0 then 2 else p^i)*d) + (if i = 0 then p-2 else p^i*(p-1))*d := by
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 < p) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hj : (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hij : i < j) :
    (if i = 0 then p-2 else p^i*(p-1))*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma low_exists (p a e d : ℕ) : ∃ i, (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)) := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image (Finset.range (a+1)) (fun i => ((a-i)*e + (if i = 0 then 2 else p^i)*d))
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),
    fun j hj => h j (Finset.mem_range.mpr (by omega))⟩

lemma two_slopes (hp : 2 < p) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hj : (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (h : i ≠ j) :
    ∃ t < a, (if t = 0 then p-2 else p^t*(p-1))*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩

lemma first_low (hp : 2 < p) (h : e ≤ (p-2)*d) : (0 ≤ a ∧ ∀ u ≤ a, ((a-0)*e + (if 0 = 0 then 2 else p^0)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)) := by
  refine ⟨Nat.zero_le _,?_⟩
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have he := weight_step (e := e) (d := d) hp (show j < a by omega)
    have hm := Nat.mul_le_mul_right d (width_mono hp (Nat.zero_le j))
    rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at hm
    exact (ih (by omega)).trans (by omega)

lemma low_derivative (hp : 2 < p) (ha : 1 ≤ a) (he : 0 < e)
    (hw : (p-2)*w < e) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)))
    (ht : ((a-i)*e + (if i = 0 then 2 else p^i)*d) = a*e+w+d) :
    (p-1)*d = e+w := by
  have h1 := hi.2 1 ha
  have hu : ((a-1)*e + (if 1 = 0 then 2 else p^1)*d) + e = a*e + p*d := by
    rw [show (if 1 = 0 then 2 else p^1) = p by simp,add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel ha]
  have hd : e+w ≤ (p-1)*d := by rw [Nat.sub_mul,one_mul]; omega
  have hdp : w < d := by
    by_contra! h
    have hn := Nat.mul_le_mul_left (p-1) h
    rw [Nat.sub_mul,one_mul] at hd
    simp only [Nat.sub_mul,one_mul] at hn
    rw [Nat.sub_mul,two_mul] at hw
    omega
  rcases i with _|i
  · rw [show (if 0 = 0 then 2 else p^0) = 2 from rfl,Nat.sub_zero,two_mul] at ht
    omega
  rcases i with _|i
  · change ((a-1)*e + (if 1 = 0 then 2 else p^1)*d) = a*e+w+d at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have hv := hi.2 (i+1) (by have := hi.1; omega)
  have hs := weight_step (e := e) (d := d) hp (show i+1 < a from hi.1)
  have hh : p^(i+1) ≥ 2 := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  rw [if_neg (by omega : i+1 ≠ 0),if_neg (by omega : i+1 ≠ 0), mul_assoc (p^(i+1))] at hs
  rw [if_neg (by omega : i+1 ≠ 0)] at hv
  have hm := Nat.mul_le_mul hh hd
  omega
end SunNewton

namespace SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = ((a-i)*e + (if i = 0 then 2 else p^i)*d) →
      ∃ j, (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)) ∧ k = (if j = 0 then 2 else p^j)) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  omega

lemma term_exact (hx : x ∉ P) (ht : (t ∈ P^d ∧ t ∉ P^(d+1))) (hk : k ≤ M) :
    ((t^k*x^(M-k)*(M.choose k : 𝓞 L)) ∈ P^((M.choose k).factorization p * P.ramificationIdx ℤ + k*d) ∧ (t^k*x^(M-k)*(M.choose k : 𝓞 L)) ∉ P^(((M.choose k).factorization p * P.ramificationIdx ℤ + k*d)+1)) := by
  have h0 := over_ne p P
  have h := (exact_mul ((exact_mul ((exact_pow ht) h0 k)) ((exact_pow (unit hx)) h0 (M-k)) h0))
    (nat_exact (p := p) P (Nat.choose_pos hk).ne') h0
  rwa [mul_zero,add_zero,add_comm] at h

lemma taylor {R : Type} [CommRing R] (x t : R) {M : ℕ} (hM : 2 ≤ M) :
    (∑ k ∈ Icc 2 M, t^k*x^(M-k)*(M.choose k : R)) =
      (x+t)^M - x^M - M*x^(M-1)*t := by
  let f := fun k => t^k*x^(M-k)*(M.choose k : R)
  have h : range (M+1) = insert 0 (insert 1 (Icc 2 M)) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [add_comm x t,add_pow,h,sum_insert (by simp),sum_insert (by simp)]
  simp only [pow_zero,pow_one,one_mul, Nat.sub_zero,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,mul_one]
  ring

set_option maxHeartbeats 600000 in
lemma minimum_terms (hp2 : 2 < p) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : (t ∈ P^d ∧ t ∉ P^(d+1))) (hd : 0 < d) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(((a-i)*e + (if i = 0 then 2 else p^i)*d)) ∧
      ((S ∈ P^(((a-i)*e + (if i = 0 then 2 else p^i)*d)) ∧ S ∉ P^((((a-i)*e + (if i = 0 then 2 else p^i)*d))+1)) ∨ ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : ((f k) ∈ P^((M.choose k).factorization p * e + k*d) ∧ (f k) ∉ P^(((M.choose k).factorization p * e + k*d)+1)) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (exact_lower (hf k hk))
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have heq := node_eq hp.out hp2 hM hi'
  rw [ha] at heq
  have ht' : ((f ((if i = 0 then 2 else p^i))) ∈ P^(((a-i)*e + (if i = 0 then 2 else p^i)*d)) ∧ (f ((if i = 0 then 2 else p^i))) ∉ P^((((a-i)*e + (if i = 0 then 2 else p^i)*d))+1)) := by
    rw [show a-i = (M.choose ((if i = 0 then 2 else p^i))).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply (exact_add_hi ht')
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (exact_lower (hf _ hk'))
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))

end SunNewton

/- The number of roots above a fixed valuation threshold equals the
rightmost index of minimum weight. -/
namespace SunNewton
open Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] {e u : ℕ}

lemma scaled_cost [DecidableEq A] (w : A → ℕ) (s : Finset A) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e =
      ∑ i : A, if i ∈ s then u*w i else e := by
  rw [← sum_add_sum_compl s, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => (if_pos hi).symm
  · rw [← card_compl,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => (if_neg (mem_compl.mp hi)).symm

lemma cost_bound (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_le_sum
  intro i _
  split_ifs with h h' h''
  · exact le_rfl
  · exact ((hs i).mp h).le
  · exact le_of_not_gt (mt (hs i).mpr h)
  · exact le_rfl

lemma cost_strict (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) (ht : ¬ s ⊆ t) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e <
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_lt_sum
  · intro i _
    split_ifs with h h' h''
    · exact le_rfl
    · exact ((hs i).mp h).le
    · exact le_of_not_gt (mt (hs i).mpr h)
    · exact le_rfl
  · obtain ⟨i,h,h'⟩ := not_subset.mp ht
    exact ⟨i, mem_univ i, by rw [if_pos h,if_neg h']; exact (hs i).mp h⟩

omit [Fintype A] in
lemma exact_prod (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, ((x i) ∈ P^(w i) ∧ (x i) ∉ P^((w i)+1)))
    (s : Finset A) : ((∏ i ∈ s, x i) ∈ P^(∑ i ∈ s, w i) ∧ (∏ i ∈ s, x i) ∉ P^((∑ i ∈ s, w i)+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (exact_mul (hw i)) ih h0

lemma threshold_exact (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, ((x i) ∈ P^(w i) ∧ (x i) ∉ P^((w i)+1)))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    (((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) ∈ P^(∑ i ∈ s, w i) ∧ ((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) ∉ P^((∑ i ∈ s, w i)+1)) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rw [card_univ];omega),card_univ,
    Nat.sub_sub_self (card_le_univ s)]
  have hmem : s ∈ univ.powersetCard s.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [← add_sum_erase _ _ hmem]
  apply (exact_add_hi (exact_prod h0 x w hw s))
  apply Ideal.sum_mem
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  have he := (mem_powersetCard.mp ht').2
  have hlt := cost_strict w s t hs (fun h => hne (eq_of_subset_of_card_le h he.le).symm)
  rw [he] at hlt
  apply (exact_lower (exact_prod h0 x w hw t))
  by_contra! hn
  have := Nat.mul_le_mul_left u (show (∑ i ∈ t, w i) ≤ ∑ i ∈ s, w i by omega)
  omega

lemma threshold_bound (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, ((x i) ∈ P^(w i) ∧ (x i) ∉ P^((w i)+1)))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) {k v : ℕ} (hk : k ≤ Fintype.card A)
    (hv : (((∏ i, (X + C (x i))).coeff k) ∈ P^v ∧ ((∏ i, (X + C (x i))).coeff k) ∉ P^(v+1))) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤ u*v + k*e ∧
    (Fintype.card A - s.card < k → u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e < u*v + k*e) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rwa [card_univ]),card_univ] at hv
  obtain ⟨t,ht,hle⟩ : ∃ t ∈ univ.powersetCard (Fintype.card A - k), (∑ i ∈ t, w i) ≤ v := by
    by_contra! hn
    exact hv.2 (Ideal.sum_mem _ fun t ht => (exact_lower (exact_prod h0 x w hw t)) (hn t ht))
  have he := (mem_powersetCard.mp ht).2
  have he' : Fintype.card A - t.card = k := by omega
  have hm := Nat.mul_le_mul_left u hle
  constructor
  · have h := cost_bound w s t hs
    rw [he'] at h
    exact h.trans (Nat.add_le_add_right hm _)
  · intro hlt
    have h := cost_strict w s t hs (fun h => by have := card_le_card h; omega)
    rw [he'] at h
    exact h.trans_le (Nat.add_le_add_right hm _)
end SunNewton

namespace SunNewton
variable {p a M j i k : ℕ}

lemma width_strict (hp : 2 < p) (h : i < j) : (if i = 0 then p-2 else p^i*(p-1)) < (if j = 0 then p-2 else p^j*(p-1)) := by
  rw [if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 < p) (h : i ≤ j) : (if i = 0 then 2 else p^i) ≤ (if j = 0 then 2 else p^j) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 < p) (hj : j < a) (hi : i ≤ a) :
    ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) ≤ ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1) ∧
    (j+1 < i → ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) < ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1)) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        ((a-r)*((if j = 0 then p-2 else p^j*(p-1))) + (if r = 0 then 2 else p^r)*1) ≤ ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1) from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := (if j = 0 then p-2 else p^j*(p-1))) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) < ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1) from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) < ((a-r)*((if j = 0 then p-2 else p^j*(p-1))) + (if r = 0 then 2 else p^r)*1) from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := (if j = 0 then p-2 else p^j*(p-1))) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

lemma last_coeff (hp : p.Prime) (hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * (if j = 0 then p-2 else p^j*(p-1)) + t
    f ((if (j+1) = 0 then 2 else p^(j+1))) ≤ f k ∧ ((if (j+1) = 0 then 2 else p^(j+1)) < k → f ((if (j+1) = 0 then 2 else p^(j+1))) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : ((j+1) ≤ a ∧ ∀ u ≤ a, ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) ≤ ((a-u)*((if j = 0 then p-2 else p^j*(p-1))) + (if u = 0 then 2 else p^u)*1)) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp hp2 (by omega : 2 ≤ M) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f ((if (j+1) = 0 then 2 else p^(j+1))) = ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) := by
    unfold f
    rw [show a-(j+1) = (M.choose ((if (j+1) = 0 then 2 else p^(j+1)))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one k] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunNewton

namespace SunNewton
open Finset Polynomial NumberField
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}

lemma binomial_coeff (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (k : ℕ) :
    (∏ i, (X + C (1-x i))).coeff k = ((n+2).choose (k+2) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + 1)) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,add_sub_cancel_right,pow_comp,
    add_comp] at h
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [← coeff_mul_X_pow _ 2 k,h,coeff_add,coeff_X_add_one_pow]
  rw [coeff_sub,coeff_C,if_neg (by omega),coeff_C_mul,coeff_add,coeff_X,coeff_one]
  simp

lemma count_at_vertex {b e u : ℕ} (he : 0 < e)
    (f : ℕ → ℕ) (hb : 2 ≤ b) (_hb' : b ≤ n+2)
    (h : ∀ k, 2 ≤ k → k ≤ n+2 → f b*u+b ≤ f k*u+k ∧ (b < k → f b*u+b < f k*u+k))
    {r : ℕ} (hr : r ≤ n)
    (hw : u*(f (r+2)*e) + r*e ≤ u*(f b*e) + (b-2)*e)
    (ht : r < b-2 → u*(f (r+2)*e) + r*e < u*(f b*e) + (b-2)*e) :
    r+2 = b := by
  obtain ⟨hle,hlt⟩ := h (r+2) (by omega) (by omega)
  have eq : u*(f b*e) + (b-2)*e + 2*e = (f b*u+b)*e := by
    rw [add_assoc,← add_mul,Nat.sub_add_cancel hb]; ring
  have eq' : u*(f (r+2)*e) + r*e + 2*e = (f (r+2)*u+(r+2))*e := by ring
  rcases lt_trichotomy (r+2) b with h'|h'|h'
  · have := Nat.mul_le_mul_right e hle
    have := ht (by omega)
    omega
  · exact h'
  · have := Nat.mul_lt_mul_of_pos_right (hlt h') he
    omega

variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma count_layers (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ (if j = 0 then p-2 else p^j*(p-1)) * (multiplicity P (Ideal.span {(1-x i)})) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := (multiplicity P (Ideal.span {(1-x i)}))
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((exact_pos (ram_exact (p := p) P))).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      (((∏ i, (X + C (1-x i))).coeff k) ∈ P^(f (k+2)*P.ramificationIdx ℤ) ∧ ((∏ i, (X + C (1-x i))).coeff k) ∉ P^((f (k+2)*P.ramificationIdx ℤ)+1)) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := (exact_unique hsum) (hcoeff (n-s.card) (by omega))
  let b := (if (j+1) = 0 then 2 else p^(j+1))
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b] using hh
end SunNewton

namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : ((1-x) ∈ P^d ∧ (1-x) ∉ P^(d+1))) (hd : 0 < d) :
    ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : ((x-1) ∈ P^d ∧ (x-1) ∉ P^(d+1)) := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply (exact_nz h)
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring

lemma derivative_order (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : ((1-x) ∈ P^w ∧ (1-x) ∉ P^(w+1))) (hd : ((y-x) ∈ P^d ∧ (y-x) ∉ P^(d+1))) :
    (((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) ∈ P^(a*e+w+d) ∧ ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) ∉ P^((a*e+w+d)+1)) := by
  have h₀ := over_ne p P
  have h := nat_exact (p := p) P (Nat.mul_ne_zero (by omega) (by omega) : (n+2)*(n+2-1) ≠ 0)
  rw [ha,he] at h
  have h' := (exact_mul ((exact_mul h) hw h₀)) hd h₀
  have heq : (((n+2)*(n+2-1) : ℕ) : 𝓞 L)*(1-x)*(y-x) =
      x * ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) := by
    rw [add_sub_cancel,hy,hr,mul_sub x,show x*(((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) =
      ((n+2 : ℕ) : 𝓞 L)*x^(n+2)*(y-x) by rw [show n+2-1 = n+1 by omega,pow_succ' x (n+1)]; ring,hr]
    rw [show n+2-1 = n+1 by omega]
    push_cast
    ring
  rw [heq] at h'
  exact ((exact_div h') (unit hx) h₀).2

lemma pair_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : ((1-x) ∈ P^w ∧ (1-x) ∉ P^(w+1))) (hd : ((y-x) ∈ P^d ∧ (y-x) ∉ P^(d+1)))
    (hw' : (p-2)*w < e) (hd' : 0 < d) :
    (p-1)*d = e+w ∨ ∃ r < a, 1 ≤ r ∧ (if r = 0 then p-2 else p^r*(p-1))*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  obtain ⟨hmem,h⟩ := minimum_terms hp2 (by omega : 2 ≤ n+2) hx ha he hd hd' hi
  have hder := derivative_order ha he hx hr hy hw hd
  rcases h with h|⟨r,hra,h⟩
  · exact Or.inl (low_derivative hp2 ha' (by omega) hw' hi ((exact_unique h) hder))
  by_cases hr0 : r = 0
  · subst r
    rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at h
    have hz := first_low (a := a) hp2 h.ge
    have hv := hz.2 i hi.1
    change a*e+2*d ≤ ((a-i)*e + (if i = 0 then 2 else p^i)*d) at hv
    rw [two_mul] at hv
    have hwd : w < d := lt_of_not_ge fun hn => by
      have := Nat.mul_le_mul_left (p-2) hn
      omega
    exact (hder.2 (Ideal.pow_le_pow_right (by omega : a*e+w+d+1 ≤ ((a-i)*e + (if i = 0 then 2 else p^i)*d)) hmem)).elim
  exact Or.inr ⟨r,hra,by omega,h⟩
end SunNewton

namespace SunNewton
open NumberField IsDedekindDomain MulAction Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {k : ℕ}

lemma fraction (hx : (x ∈ P^k ∧ x ∉ P^(k+1))) (hy : (y ∈ P^k ∧ y ∉ P^(k+1))) (h0 : P ≠ ⊥) :
    ∃ a b : R, a ∉ P ∧ b ∉ P ∧ x*a = y*b := by
  obtain ⟨J,hJ⟩ : P^k ∣ Ideal.span {y} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact hy.1
  have hnp : ¬ J ≤ P := by
    intro h
    apply hy.2
    rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_succ]
    exact Ideal.mul_mono le_rfl h
  obtain ⟨a,ha,hap⟩ := SetLike.not_le_iff_exists.mp hnp
  have hh := Ideal.mul_mem_mul hx.1 ha
  rw [← hJ,Ideal.mem_span_singleton] at hh
  obtain ⟨b,hb⟩ := hh
  refine ⟨a,b,hap,fun h => ?_,hb⟩
  have hh := Ideal.mul_mem_mul hy.1 h
  rw [← pow_succ,← hb] at hh
  exact ((exact_mul hx) (unit hap) h0).2 hh

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma order_fixed (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∀ (z : 𝓞 M) (d : ℕ), ((algebraMap (𝓞 M) (𝓞 L) z) ∈ Q^d ∧ (algebraMap (𝓞 M) (𝓞 L) z) ∉ Q^(d+1)) →
      Q.ramificationIdx ℤ ∣ d := by
  intro M z d hz
  let J := Q.under (𝓞 M)
  let : J.IsMaximal := Ideal.IsMaximal.under _ Q
  have hpQ := (under_nat (p := p) Q).mpr (dvd_refl p)
  have h1 : (p : 𝓞 M) ∈ J := (Ideal.mem_under _ _).mpr (by simpa using hpQ)
  have h0 : J ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at h1
    exact hp.out.ne_zero (by exact_mod_cast h1)
  have ht : ((p : 𝓞 M) ∈ J^1 ∧ (p : 𝓞 M) ∉ J^(1+1)) := ⟨by simpa using h1,SunTame.unramified (p := p) Q⟩
  have hz0 : z ≠ 0 := fun h => (exact_nz hz) (by rw [h,map_zero])
  let m := (multiplicity J (Ideal.span {z}))
  have hm := (exact_pow ht) h0 m
  rw [mul_one] at hm
  obtain ⟨a,b,ha,hb,he⟩ := fraction (exact_ord J hz0) hm h0
  let f := algebraMap (𝓞 M) (𝓞 L)
  have ha' : f a ∉ Q := mt (Ideal.mem_under _ _).mpr ha
  have hb' : f b ∉ Q := mt (Ideal.mem_under _ _).mpr hb
  have he' := congrArg f he
  rw [map_mul,map_mul,map_pow,map_natCast] at he'
  have h := (exact_mul hz) (unit ha') (over_ne p Q)
  rw [show algebraMap (𝓞 M) (𝓞 L) z * f a = _ from he'] at h
  have ht' := (exact_mul ((exact_pow (ram_exact (p := p) Q)) (over_ne p Q) m)) (unit hb') (over_ne p Q)
  exact ⟨m, ((exact_unique h) ht').trans (mul_comm _ _)⟩

lemma orbit_order {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (i : A) {d : ℕ} (hd : ((x i) ∈ Q^d ∧ (x i) ∉ Q^(d+1))) :
    Q.ramificationIdx ℤ ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard * d := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let s := (orbit I i).toFinset
  have hi (σ : Gal(L/ℚ)) (hσ : σ ∈ I) (j : A) : σ • j ∈ s ↔ j ∈ s := by
    let u : I := ⟨σ,hσ⟩
    change u • j ∈ (orbit I i).toFinset ↔ j ∈ (orbit I i).toFinset
    simp only [Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  obtain ⟨z,hz⟩ := SunBlocks.fixed_product Q x he s hi
  apply order_fixed p Q z
  rw [hz,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
  have ht : ∀ j ∈ s, ((x j) ∈ Q^d ∧ (x j) ∉ Q^(d+1)) := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact exact_smul σ hd
  change ((∏ j ∈ s, x j) ∈ Q^(∑ _j ∈ s, d) ∧ (∏ j ∈ s, x j) ∉ Q^((∑ _j ∈ s, d)+1))
  suffices h : ∀ t ⊆ s, ((∏ j ∈ t, x j) ∈ Q^(∑ _j ∈ t, d) ∧ (∏ j ∈ t, x j) ∉ Q^((∑ _j ∈ t, d)+1)) from h _ (subset_refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty,sum_empty]
    exact unit (fun he => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he))
  | @insert j t hj ih =>
    intro h
    rw [prod_insert hj,sum_insert hj]
    exact (exact_mul (ht j (h (mem_insert_self _ _)))) (ih (fun _ hu => h (mem_insert_of_mem hu))) (over_ne p Q)

end SunNewton

/- A bound on the prime-to-p part of inertia acting on a difference of roots. -/
namespace SunNewton
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {d k : ℕ}

lemma expand (hx : (x ∈ P^d ∧ x ∉ P^(d+1))) (hy : y ∈ P^d) (h0 : P ≠ ⊥) :
    ∃ c : R, y-c*x ∈ P^(d+1) := by
  have he := Ideal.irreducible_pow_sup_of_ge (show Ideal.span {x} ≠ ⊥ by
    rw [Ne,Ideal.span_singleton_eq_bot];exact (exact_nz hx)) (Ideal.prime_of_isPrime h0 hP.isPrime).irreducible
    (d+1) (by rw [(exact_emul hx)]; exact_mod_cast Nat.le_succ d)
  rw [show multiplicity P (Ideal.span {x}) = d from (exact_eq hx)] at he
  rw [← he,Submodule.mem_sup] at hy
  obtain ⟨z,hz,w,hw,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨c,by simpa using hz⟩

omit [IsDedekindDomain R] hP in
lemma pow_error (hx : x ∈ P^d) (hy : y ∈ P^d) (h : x-y ∈ P^(d+1)) (k : ℕ) :
    x^k-y^k ∈ P^(k*d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Ideal.mul_mem_mul ih hx
    have hv := Ideal.mul_mem_mul (Ideal.pow_mem_pow hy k) h
    rw [← pow_mul,mul_comm d k,← pow_add] at hv
    rw [← pow_add] at hh
    rw [pow_succ x,pow_succ y,Nat.succ_mul,show x^k*x-y^k*y = (x^k-y^k)*x+y^k*(x-y) by ring]
    exact Ideal.add_mem _ (by rwa [show k*d+d+1=k*d+1+d by omega]) (by rwa [add_assoc])

variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))

omit hQ in
lemma action_iter {z c : 𝓞 L} (hz : z ∈ Q^d) (h : σ.val • z-c*z ∈ Q^(d+1)) (k : ℕ) :
    (σ^k).val • z-c^k*z ∈ Q^(d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := SunLift.preserves σ (d+1) ih
    rw [smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
    have hu := Ideal.mul_mem_mul (σ.prop (c^k)) hz
    rw [← pow_succ'] at hu
    have hs := (Q^(d+1)).add_mem ht ((Q^(d+1)).add_mem (Ideal.mul_mem_left _ (σ.val • c^k) h)
      (Ideal.mul_mem_left _ c hu))
    rw [pow_succ c]
    convert hs using 1
    ring

lemma fixed_order {z t : 𝓞 L} (h0 : Q ≠ ⊥) (ht : (t ∈ Q^d ∧ t ∉ Q^(d+1)))
    (hz : z ∈ Q^d) (hf : σ.val • t = t) :
    σ.val • z - z ∈ Q^(d+1) := by
  obtain ⟨b,hb⟩ := expand ht hz h0
  have hu := SunLift.preserves σ (d+1) hb
  rw [smul_sub,smul_mul',hf] at hu
  have hv := Ideal.mul_mem_mul (σ.prop b) ht.1
  rw [← pow_succ'] at hv
  have hs := (Q^(d+1)).add_mem ((Q^(d+1)).sub_mem hu hb) hv
  convert hs using 1
  ring

lemma denominator {z t : 𝓞 L} (h0 : Q ≠ ⊥) (hz : (z ∈ Q^d ∧ z ∉ Q^(d+1)))
    (ht : (t ∈ Q^(k*d) ∧ t ∉ Q^((k*d)+1))) (hf : σ.val • t = t) :
    (σ^k).val • z-z ∈ Q^(d+1) := by
  obtain ⟨c,hc⟩ := expand hz (SunLift.preserves σ d hz.1) h0
  have hpow := pow_error (SunLift.preserves σ d hz.1) (Ideal.mul_mem_left _ _ hz.1) hc k
  rw [← smul_pow',mul_pow] at hpow
  have hpow' := (exact_pow hz) h0 k
  have hu := (Q^(k*d+1)).sub_mem (fixed_order σ h0 ht hpow'.1 hf) hpow
  have h1 : c^k-1 ∈ Q := by
    by_contra hn
    apply ((exact_mul (unit hn)) hpow' h0).2
    rw [zero_add]
    convert hu using 1
    ring
  have hv := Ideal.mul_mem_mul h1 hz.1
  rw [← pow_succ'] at hv
  have hw := (Q^(d+1)).add_mem (action_iter σ hz.1 hc k) hv
  convert hw using 1
  ring
end SunNewton

/- A tame element that moves a root must have a nontrivial common factor
with the denominator of the order of the displacement. -/
namespace SunNewton
open NumberField IsDedekindDomain MulAction

lemma remove_primes {G : Type} [Group G] [Finite G] (m : ℕ) (g : G) (r : ℕ)
    (hr : orderOf g ≤ r) : m.Coprime (orderOf (g^(m^r))) := by
  induction r generalizing g with
  | zero => have := orderOf_pos g; omega
  | succ r ih =>
    by_cases hc : (orderOf g).Coprime m
    · exact hc.symm.coprime_dvd_right (orderOf_pow_dvd _)
    rw [pow_succ' m, pow_mul]
    apply ih
    rw [orderOf_pow]
    have hh := Nat.gcd_pos_of_pos_left m (orderOf_pos g)
    have ht : 1 < (orderOf g).gcd m := lt_of_le_of_ne hh (Ne.symm hc)
    exact Nat.le_of_lt_succ ((Nat.div_lt_self (orderOf_pos g) ht).trans_le hr)

variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
  {d k l w a n : ℕ} {x : 𝓞 L} (σ : Q.inertia Gal(L/ℚ))

lemma moved (h0 : Q ≠ ⊥) (hd : ((σ.val • x-x) ∈ Q^d ∧ (σ.val • x-x) ∉ Q^(d+1)))
    (hm : (orderOf σ : 𝓞 L) ∉ Q) (hs : σ.val • (σ.val • x-x)-(σ.val • x-x) ∈ Q^(d+1)) :
    False := by
  let z := σ.val • x-x
  have hh (j : ℕ) : (σ^j).val • x - x - j*z ∈ Q^(d+1) := by
    induction j with
    | zero => simp
    | succ j hj =>
      have ht := SunLift.preserves σ (d+1) hj
      rw [smul_sub,smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
      have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
        (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
      rw [hn] at ht
      have ht' := (Q^(d+1)).add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) hs)
      convert ht' using 1
      unfold z
      push_cast
      ring
  have h := hh (orderOf σ)
  rw [pow_orderOf_eq_one,Subgroup.coe_one,one_smul,sub_self,zero_sub] at h
  apply ((exact_mul (unit hm)) hd h0).2
  rw [zero_add]
  simpa [z] using (Q^(d+1)).neg_mem h

lemma cannot_move (hd : ((σ.val • x-x) ∈ Q^d ∧ (σ.val • x-x) ∉ Q^(d+1)))
    (hc : p.Coprime (orderOf σ)) (hk : k.Coprime (orderOf σ))
    (he : k*d = l*Q.ramificationIdx ℤ) : False := by
  have h0 := over_ne p Q
  have ht := (exact_pow (ram_exact (p := p) Q)) h0 l
  rw [← he] at ht
  have hf : σ.val • (p : 𝓞 L)^l = (p : 𝓞 L)^l := by
    rw [smul_pow',show σ.val • (p : 𝓞 L) = (p : 𝓞 L) from map_natCast
      (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) p]
  have hu := denominator σ h0 hd ht hf
  have hm : (orderOf σ : 𝓞 L) ∉ Q :=
    mt (under_nat (p := p) Q).mp (hp.out.coprime_iff_not_dvd.mp hc)
  apply moved σ h0 hd hm
  obtain ⟨m,he'⟩ := exists_pow_eq_self_of_coprime hk
  have h : (σ^k).val • (σ.val • x-x) - 1*(σ.val • x-x) ∈ Q^(d+1) := by rwa [one_mul]
  have hh := action_iter (σ^k) hd.1 h m
  rwa [he',one_pow,one_mul] at hh

lemma ordinary_fixed (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (hx : x ∉ Q)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hw : ((1-x) ∈ Q^w ∧ (1-x) ∉ Q^(w+1))) (hw' : (p-2)*w < Q.ramificationIdx ℤ)
    (hc : (p*(p-1)).Coprime (orderOf σ)) : σ.val • x = x := by
  by_contra h
  have hd := exact_ord Q (sub_ne_zero.mpr h)
  have hd' := (exact_pos hd).mpr (σ.prop x)
  have hy := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at hy
  obtain ⟨hp',hp1⟩ := Nat.coprime_mul_iff_left.mp hc
  rcases pair_order (y := σ.val • x) hp2 ha ha' rfl hx hr hy hw hd hw' hd' with hδ|⟨r,_,hr',hδ⟩
  · by_cases h0 : w = 0
    · exact cannot_move σ hd hp' hp1 (l := 1) (by rw [one_mul,hδ,h0,add_zero])
    obtain ⟨r,_,hwid⟩ := root_order hp2 ha rfl hr hw (by omega)
    have hr0 : r ≠ 0 := by rintro rfl; exact hw'.ne hwid
    rw [if_neg hr0] at hwid
    apply cannot_move σ hd hp' (((hp'.pow_left r).mul_left hp1).mul_left hp1)
      (l := p^r*(p-1)+1)
    rw [mul_assoc (p^r*(p-1)),hδ,mul_add,hwid,add_mul,one_mul]
  · rw [if_neg (by omega : r ≠ 0)] at hδ
    exact cannot_move σ hd hp' ((hp'.pow_left r).mul_left hp1) (l := 1) (by rw [one_mul];exact hδ)
end SunNewton

/- Each nonzero order near 1 occurs on exactly one inertia orbit. -/
namespace SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 < p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => (if j = 0 then p-2 else p^j*(p-1))*w i = e).card = (if j = 0 then p-2 else p^j*(p-1)) := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : (if r = 0 then p-2 else p^r*(p-1))*w i < (if t = 0 then p-2 else p^t*(p-1))*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => (if 0 = 0 then p-2 else p^0*(p-1))*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => (if (j+1) = 0 then p-2 else p^(j+1)*(p-1))*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

lemma level_orbit (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = (if j = 0 then p-2 else p^j*(p-1)) ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ (if j = 0 then p-2 else p^j*(p-1)) * (multiplicity P (Ideal.span {(1-x k)})) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := (multiplicity P (Ideal.span {(1-x i)}))
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (exact_pos (ram_exact (p := p) P)).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : ((1-x i) ∈ P^(w i) ∧ (1-x i) ∉ P^((w i)+1)) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => (if j = 0 then p-2 else p^j*(p-1))*w i = e
  have hcard : S.card = (if j = 0 then p-2 else p^j*(p-1)) := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < (if j = 0 then p-2 else p^j*(p-1)) := by
    split
    · omega
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hw' : 0 < S.card)
  have hei := (mem_filter.mp hi).2
  let I := P.inertia Gal(L/ℚ)
  let T := (orbit I i).toFinset
  have he' (σ : Gal(L/ℚ)) (k : A) : 1-x (σ • k) = σ • (1-x k) := by rw [he,smul_sub,smul_one]
  have hd : e ∣ (orbit I i).ncard * w i := orbit_order p P (fun i => 1-x i) he' i (hw i)
  have hwi : 0 < w i := Nat.pos_of_ne_zero (fun h => by simp [h] at hei;omega)
  have hs : T ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have ht : w (σ • i) = w i := by
      apply (exact_unique (hw _))
      rw [show 1-x (σ • i) = σ.val • (1-x i) from he' _ _]
      exact exact_smul σ (hw i)
    exact mem_filter.mpr ⟨mem_univ _,by rw [ht];exact hei⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hwi) hd
  have hec : T.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle : S.card ≤ T.card := by
    rw [hec,hcard]
    exact Nat.le_of_mul_le_mul_right (hei.le.trans hl) hwi
  have ht := eq_of_subset_of_card_le hs hle
  refine ⟨i,hec.symm.trans ((congrArg Finset.card ht).trans hcard),fun k => ?_⟩
  change k ∈ orbit I i ↔ (if j = 0 then p-2 else p^j*(p-1))*w k = e
  rw [← Set.mem_toFinset,show (orbit I i).toFinset = S from ht]
  simp [S]
end SunNewton

/- A single (p-2)-cycle without any squarefreeness assumption. -/
namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open SunBasic

variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] in
lemma zero_fixed {Q : Ideal (𝓞 L)} [Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∈ Q) : σ.val • x = x := by
  have hy : σ.val • x ∈ Q := by simpa using Q.add_mem (σ.prop x) hx
  have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have hh := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) hx)
      (Ideal.pow_mem_of_mem _ hx (n+2) (by omega))
    rw [hr,sub_sub_cancel] at hh
    exact hh
  apply SunBlocks.unique_zero Q (Nat.succ_pos n) hn _ _ hy hx _ hr
  have h := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at h
  exact h

set_option maxHeartbeats 800000 in
lemma isolate (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (ha : ((n+2)*(n+2-1)).factorization p = a) (ha' : 1 ≤ a)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    ∃ σ : Gal(L/ℚ), (toPermHom Gal(L/ℚ) A σ).IsCycle ∧
      orderOf (toPermHom Gal(L/ℚ) A σ) = p-2 := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : (multiplicity Q (Ideal.span {(1-x i)})) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)
  obtain ⟨σ,hσ,hcard⟩ := SunLift.isolate_long b (by omega) (hb.symm ▸ hM) ht hk
  exact ⟨σ.val,hσ,hσ.orderOf.trans (hcard.trans hb)⟩

theorem neighbor_cycle (hp : p.Prime) (hl : 3 < p) (hN : p ∣ n+1 ∨ p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycle ∧ g.support.card = p-2 := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h1 : 1 ≤ ((n+2)*(n+2-1)).factorization p := by
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨σ,hσ,hk⟩ := isolate hp hl rfl h1 Q hc x hx hu he hr
  refine ⟨_,⟨σ,rfl⟩,hσ,?_⟩
  rw [← Equiv.Perm.IsCycle.orderOf (show (toPermHom f.Gal A σ).IsCycle from hσ)]
  exact hk
end SunNewton

namespace SunNewton
open Finset NumberField
variable {R : Type} [CommRing R] {p : ℕ}

lemma expansion_p (hp : p.Prime) (t : R) :
    ∃ c : R, (t+1)^p - 1 = t^p + p*t*(1+t*c) := by
  let b (k : ℕ) := p.choose (k+2) / p
  have hb (k : ℕ) (hk : k < p-2) : p * b k = p.choose (k+2) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let c := ∑ k ∈ range (p-2), t^k * (b k : R)
  have ht : (p : R)*(t^2*c) = ∑ k ∈ range (p-2), t^(k+2) * (p.choose (k+2) : R) := by
    unfold c
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk),Nat.cast_mul,pow_add];ring
  refine ⟨c,?_⟩
  have hp2 := hp.two_le
  rw [add_pow,sum_range_succ,show p = p-2+1+1 by omega] -- expand the two bottom terms
  rw [sum_range_succ',sum_range_succ',show p-2+1+1=p by omega]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right,Nat.cast_one,
    pow_zero,zero_add,pow_one,Nat.choose_one_right,← ht]
  ring

variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L} {d d' e : ℕ}

lemma raise_step (he : Q.ramificationIdx ℤ = e)
    (hx : ((x-1) ∈ Q^d ∧ (x-1) ∉ Q^(d+1))) (ht : 0 < d) (hy : ((x^p-1) ∈ Q^d' ∧ (x^p-1) ∉ Q^(d'+1))) :
    (p*d < d+e ∧ d' = p*d) ∨ (p*d = d+e ∧ d+e ≤ d') ∨ (d+e < p*d ∧ d' = d+e) := by
  obtain ⟨c,hc⟩ := expansion_p hp.out (x-1)
  rw [sub_add_cancel] at hc
  have hu : 1+(x-1)*c ∉ Q := by
    intro h
    have hh := Q.sub_mem h (Ideal.mul_mem_right c Q ((exact_pos hx).mp ht))
    rw [add_sub_cancel_right] at hh
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
  have h0 := over_ne p Q
  have h1 := (exact_pow hx) h0 p
  have h2 := (exact_mul ((exact_mul (ram_exact (p := p) Q)) hx h0)) (unit hu) h0
  rw [add_zero,he,add_comm e d] at h2
  rw [hc] at hy
  rcases lt_trichotomy (p*d) (d+e) with h|h|h
  · exact Or.inl ⟨h,(exact_unique hy) ((exact_add_hi h1) ((exact_lower h2) h))⟩
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    by_contra! hl
    exact hy.2 (Ideal.add_mem _ ((exact_lower h1) (by omega)) ((exact_lower h2) hl))
  · rw [add_comm] at hy
    exact Or.inr (Or.inr ⟨h,(exact_unique hy) ((exact_add_hi h2) ((exact_lower h1) h))⟩)
end SunNewton

namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x : 𝓞 L} {a d e k : ℕ}

lemma power_order (he : Q.ramificationIdx ℤ = e) (he' : 0 < e)
    (hx : ((x-1) ∈ Q^d ∧ (x-1) ∉ Q^(d+1))) (ht : 0 < d)
    (hy : ((x^(p^a)-1) ∈ Q^((a+k)*e) ∧ (x^(p^a)-1) ∉ Q^(((a+k)*e)+1))) :
    d = k*e ∨ (0 < k ∧ (p-1)*d = e) ∨ ∃ m, p ∣ m ∧ m*d = e := by
  induction a generalizing k x d with
  | zero =>
    rw [pow_zero,pow_one,zero_add] at hy
    exact Or.inl ((exact_unique hx) hy)
  | succ a ih =>
    rw [pow_succ' p,pow_mul x p,show a+1+k = a+(k+1) by omega] at hy
    have h0 : x^p - 1 ≠ 0 := fun h => (exact_nz hy) (by rw [sub_eq_zero.mp h,one_pow,sub_self])
    have hw := exact_ord Q h0
    let b := (multiplicity Q (Ideal.span {(x^p-1)}))
    have hs := raise_step he hx ht hw
    have hb : 0 < b := by
      change 0 < (multiplicity Q (Ideal.span {(x^p-1)}))
      have := Nat.mul_pos hp.out.pos ht
      rcases hs with h|h|h <;> omega
    have hlarge (h : (p-1)*d ≤ e) : d ≤ e :=
      (Nat.le_mul_of_pos_left d (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    have ht' : (p-1)*d + d = p*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.out.pos]
    have hm (h : (p-1)*b ≤ e) : b ≤ e :=
      (Nat.le_mul_of_pos_left b (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    rcases ih hw hb hy with hj|hj|⟨m,hpm,hm'⟩
    · rw [Nat.succ_mul] at hj
      rcases hs with ⟨hs,hts⟩|⟨hs,hts⟩|⟨hs,hts⟩
      · have := hlarge (by omega)
        have hh : k = 0 := by
          by_contra hn
          have := Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero hn)
          omega
        rw [hh,zero_mul] at hj
        exact Or.inr (Or.inr ⟨p,dvd_refl _,by omega⟩)
      · refine Or.inr (Or.inl ⟨?_,by omega⟩)
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hj
        omega
      · exact Or.inl (by omega)
    · have hle := hm hj.2.le
      change (multiplicity Q (Ideal.span {(x^p-1)})) ≤ e at hle
      have h' : (multiplicity Q (Ideal.span {(x^p-1)})) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨(p-1)*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hj.2⟩)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm';omega)
      have hle := (Nat.le_mul_of_pos_left b hmpos).trans hm'.le
      change (multiplicity Q (Ideal.span {(x^p-1)})) ≤ e at hle
      have h' : (multiplicity Q (Ideal.span {(x^p-1)})) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨m*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hm'⟩)
end SunNewton

/- Inertia orbits away from 0 and 1 have size divisible by the residue characteristic. -/
namespace SunNewton
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n M : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [IsGalois ℚ L] in
lemma away_order {z : 𝓞 L} (hM : 0 < M) (hpM : p ∣ M)
    (hv : ((z^M-1) ∈ Q^(M.factorization p * Q.ramificationIdx ℤ) ∧ (z^M-1) ∉ Q^((M.factorization p * Q.ramificationIdx ℤ)+1))) :
    ∃ m d l : ℕ, ((z^m-1) ∈ Q^d ∧ (z^m-1) ∉ Q^(d+1)) ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
  let a := M.factorization p
  let m := M / p^a
  have hme : m*p^a = M := Nat.div_mul_cancel (Nat.ordProj_dvd M p)
  have ha : 0 < a := (hp.out.dvd_iff_one_le_factorization hM.ne').mp hpM
  have he := (exact_pos (ram_exact (p := p) Q)).mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hy : (((z^m)^(p^a)-1) ∈ Q^((a+0)*Q.ramificationIdx ℤ) ∧ ((z^m)^(p^a)-1) ∉ Q^(((a+0)*Q.ramificationIdx ℤ)+1)) := by rw [← pow_mul,hme];exact hv
  have hz : z^m-1 ≠ 0 := fun h => (exact_nz hy) (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < (multiplicity Q (Ideal.span {(z^m-1)})) := by
    apply (exact_pos ht).mpr
    let : Fact p.Prime := hp
    let r := Ideal.Quotient.mk Q
    let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
    have hpf : (p : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
    let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((exact_pos hy).mp (by rw [add_zero];exact Nat.mul_pos ha he))
  rcases power_order rfl he ht hd hy with h|h|⟨l,hp',hl⟩
  · rw [zero_mul] at h
    omega
  · omega
  exact ⟨m,_,l,ht,hd,hp',hl⟩

lemma away (hN : p ∣ n+1 ∨ p ∣ n+2)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hx : x i ∉ Q) (hu : 1-x i ∉ Q) :
    p ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hx1 : x i-1 ∉ Q := fun h => hu (by simpa using Q.neg_mem h)
  have hex : ∃ m d l : ℕ, ((x i^m-1) ∈ Q^d ∧ (x i^m-1) ∉ Q^(d+1)) ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
    rcases hN with hN|hN
    · apply away_order (by omega : 0 < n+1) hN
      have ht := (exact_mul (nat_exact (p := p) Q (show n+1 ≠ 0 by omega))) (unit hx1) (over_ne p Q)
      have heq : ((n+1 : ℕ) : 𝓞 L)*(x i-1) = x i*(x i^(n+1)-1) := by
        rw [mul_sub (x i),← pow_succ',hr];ring
      rw [heq,add_zero] at ht
      exact ((exact_div ht) (unit hx) (over_ne p Q)).2
    · apply away_order (by omega : 0 < n+2) hN
      rw [show x i^(n+2)-1 = ((n+2 : ℕ) : 𝓞 L)*(x i-1) by rw [hr];push_cast;ring]
      exact (exact_mul (nat_exact (p := p) Q (show n+2 ≠ 0 by omega))) (unit hx1) (over_ne p Q)
  obtain ⟨m,d,l,hd,hpos,hp',hl⟩ := hex
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hd
  rw [← hl] at hh
  exact hp'.trans (Nat.dvd_of_mul_dvd_mul_right hpos hh)
end SunNewton

/- Mixed blocks are fixed by inertia. -/
namespace SunDeep
open SunPartitions MulAction Equiv
open scoped Pointwise Classical
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

lemma fixed_pow {A : Type} [MulAction G A] {g : G} {x : A} (h : g • x = x) (k : ℕ) :
    g^k • x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,h,ih]

lemma mixed (a : A) {M : ℕ}
    (hc : M.Coprime (orbit G a).ncard)
    (ht : ∃ σ : G, ∀ i j : orbit G a, ∃ k : ℕ, (σ ^ k) • i = j)
    (hk : ∀ (σ : G) (i : A), i ∉ orbit G a → (σ^M) • i = i)
    (C : Set A) (hC : IsBlock G C) (ha : a ∈ C) (h : ¬ C ⊆ orbit G a) :
    (orbit G C).ncard = 1 := by
  let S := orbit G a
  obtain ⟨σ,hσ⟩ := ht
  let ρ := toPermHom G S σ
  have hr : ρ.IsCycleOn (Finset.univ : Finset S) := by
    rw [Finset.coe_univ]
    refine ⟨ρ.bijOn (fun _ => by simp),fun i _ j _ => ?_⟩
    obtain ⟨k,hk⟩ := hσ i j
    refine ⟨k,?_⟩
    rw [zpow_natCast]
    unfold ρ
    rw [← map_pow]
    exact hk
  have hd : orderOf ρ ∣ (orbit G a).ncard := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext i : 1
    apply (hr.pow_apply_eq (Finset.mem_univ i)).mpr
    rw [Finset.card_univ,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.coprime_dvd_right hd)
  let τ := (σ^M)^m

  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp h
  have hfix : τ • i = i := by
    unfold τ
    exact fixed_pow (hk σ i hi') _
  have hτ : τ • C = C := hC.smul_eq_of_mem hi (by rw [hfix];exact hi)
  have ht' : toPermHom G S τ = ρ := by unfold τ; rw [map_pow,map_pow]; exact hm
  rw [Set.ncard_eq_one]
  refine ⟨C,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨k,hk'⟩ := hσ ⟨a,mem_orbit_self _⟩ ⟨g • a,mem_orbit _ _⟩
  have hv : (τ^k) • a = g • a := by
    have he : toPermHom G S (τ^k) ⟨a,mem_orbit_self _⟩ = ⟨g • a,mem_orbit _ _⟩ := by
      rw [map_pow,ht']
      unfold ρ
      rw [← map_pow]
      exact hk'
    exact congrArg Subtype.val he
  apply hC.smul_eq_of_mem ha
  rw [← hv]
  have hpow : (τ^k) • C = C := fixed_pow hτ k
  exact hpow ▸ (show (τ^k) • a ∈ (τ^k) • C from ⟨a,ha,rfl⟩)

lemma count {p : ℕ} (s : Set A)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, p ∣ (orbit G i).ncard) : p ∣ s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub]
    apply dvd_add _ (hc a ha)
    apply ih _ (Set.ncard_lt_ncard hlt) _ (fun i hi => hc i hi.1)
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff, orbit_smul,orbit_eq_iff]
    rw [Set.mem_sdiff,Set.mem_sdiff,hinv,h]

lemma main_orbit {p : ℕ} {a : A} (hp : 2 < p) (ha : (orbit G a).ncard = p-2)
    {B : Set A} (h : a ∈ B) (hs : (orbit G B).ncard = 1)
    (hc : ∀ i ∈ B, i ∉ orbit G a → p ∣ (orbit G i).ncard) :
    p ∣ B.ncard+2 := by
  have hsub : orbit G a ⊆ B := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ _).mpr h
  have hd : p ∣ (B \ orbit G a).ncard := by
    apply count (G := G) _ _ (fun i hi => hc i hi.1 hi.2)
    intro σ i
    rw [Set.mem_sdiff,Set.mem_sdiff,stable hs,← orbit_eq_iff,orbit_smul,orbit_eq_iff]
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,ha,add_assoc,Nat.sub_add_cancel hp.le]
  exact dvd_add hd (dvd_refl _)

lemma no_simple [IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime) (hp2 : 2 < p)
    {a : A} (ha : (orbit I a).ncard = p-2) (hc : ∀ i ∉ orbit I a, p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    B.ncard ∣ p-2 ∨ p ∣ B.ncard+2 := by
  obtain ⟨C,hC,h,h'⟩ := translate_to hB hb a
  rw [← h']
  have hsub : IsBlock I C := hC.subgroup
  by_cases hs : C ⊆ orbit I a
  · left
    let j : MulActionHom (@id I) (orbit I a) A := ⟨Subtype.val,fun _ _ => rfl⟩
    have hb' := hsub.preimage j
    have hcard := hb'.ncard_dvd_card (show (j ⁻¹' C).Nonempty from
      ⟨⟨a,mem_orbit_self _⟩,h⟩)
    have hinj : Function.Injective j := Subtype.val_injective
    have hres : C ⊆ Set.range j := fun x hx => ⟨⟨x,hs hx⟩,rfl⟩
    rwa [Set.ncard_preimage_of_injective_subset_range hinj hres,
      Nat.card_coe_set_eq, ha] at hcard
  · right
    have hst := hmix C hsub h hs
    exact main_orbit hp2 ha h hst (fun i _ => hc i)

set_option maxHeartbeats 500000 in
lemma with_simple [ht : IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime)
    (hp3 : 3 < p) {a z : A} (ha : (orbit I a).ncard = p-2)
    (hz : (orbit I z).ncard = 1) (hc : ∀ i ∉ orbit I a, i ≠ z → p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    p ∣ Nat.card A - B.ncard := by
  have hp2 : 2 < p := by omega
  obtain ⟨T,hT,hzT,hcard⟩ := translate_to hB hb z
  rw [← hcard, ← Set.ncard_compl]
  have hst : (orbit I T).ncard = 1 := Nat.eq_one_of_dvd_one
    ((orbit_dvd hT.subgroup hzT).trans (dvd_of_eq hz))
  have haT : a ∈ T := by
    by_contra haT
    have hdis (i : A) (hi : i ∈ T) : i ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact haT ((stable hst σ a).mp hi)
    have hd : p ∣ (T \ {z}).ncard := by
      apply count (G := I) _ _ (fun i hi => hc i (hdis i hi.1) hi.2)
      intro σ i
      have hz' : σ • z = z := by
        obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp hz
        have he (k : A) (h : k ∈ orbit I z) : k = b := Set.mem_singleton_iff.mp (hb ▸ h)
        exact (he _ (mem_orbit z σ)).trans (he _ (mem_orbit_self z)).symm
      have hf : σ • i = z ↔ i = z := by
        conv_lhs => rhs; rw [← hz']
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst, Set.mem_singleton_iff,hf]
    have ht' := Set.ncard_sdiff_singleton_add_one hzT
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock I C := (hT.translate g).subgroup
    have haC : a ∈ C := ⟨z,hzT,hg⟩
    have hzC : z ∉ C := by
      intro h
      have he : C = T := hT.smul_eq_of_nonempty ⟨z,h,hzT⟩
      exact haT (he ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hsc := hmix C hC haC (fun h =>
      hlarge.not_ge (hct ▸ (Set.ncard_le_ncard h).trans ha.le))
    have hd' := main_orbit hp2 ha haC hsc (fun i hi hi' =>
      hc i hi' (fun he => hzC (he ▸ hi)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  apply count (G := I)
  · intro σ i
    rw [Set.mem_compl_iff,Set.mem_compl_iff,stable hst]
  · intro i hi
    apply hc i
    · rintro ⟨σ,rfl⟩
      exact hi ((stable hst σ a).mpr haT)
    · exact fun h => hi (h.symm ▸ hzT)
end SunDeep

namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical Pointwise
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 800000 in
lemma inertia_structure (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∃ b, (orbit I b).ncard = p-2 ∧ x b ∉ Q ∧
      (∀ i ∉ orbit I b, x i ∉ Q → p ∣ (orbit I i).ncard) ∧
      (∀ C : Set A, IsBlock I C → b ∈ C → ¬ C ⊆ orbit I b → (orbit I C).ncard = 1) := by
  intro I
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : (multiplicity Q (Ideal.span {(1-x i)})) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)

  refine ⟨b,hb,?_,?_,SunDeep.mixed b (hb.symm ▸ hM) ht hk⟩
  · intro hz
    have h1 : (orbit I b).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨b,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hx
      rw [show x (σ • b) = σ.val • x b from he _ _]
      exact zero_fixed σ _ (hr b) hz
    have hh : p-2 = 1 := hb.symm.trans h1
    omega
  · intro i hi hz
    by_cases h : 1-x i ∈ Q
    · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw ((exact_pos hw).mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i hz h
end SunNewton

/- A block system restricts to any union of its blocks, including the
roots with residue in the prime field under a small-period condition. -/
namespace SunFrobBlocks
open MulAction Equiv
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma union_dvd [IsPretransitive G A] {B : Set A} (hb : IsBlock G B)
    (hn : B.Nonempty) (S : Set A) (hs : ∀ g : G, ∀ x ∈ g • B, x ∈ S → g • B ⊆ S) :
    B.ncard ∣ S.ncard := by
  classical
  induction S using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    obtain ⟨b,hb'⟩ := hn
    obtain ⟨g,hg⟩ := exists_smul_eq G b a
    have ha' : a ∈ g • B := ⟨b,hb',hg⟩
    have hsub := hs g a ha' ha
    have hlt : S \ (g • B) ⊂ S := ⟨Set.sdiff_subset,fun h => (h ha).2 ha'⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub, Set.ncard_smul_set]
    apply dvd_add _ (dvd_refl _)
    apply ih _ (Set.ncard_lt_ncard hlt)
    rintro f x hx ⟨hxS,hxg⟩ y hy
    refine ⟨hs f x hx hxS hy, fun hyg => hxg ?_⟩
    have heq : (f*g⁻¹) • g • B = g • B :=
      (hb.translate g).smul_eq_of_nonempty ⟨y,by rw [← mul_smul,inv_mul_cancel_right];exact hy,hyg⟩
    rw [← mul_smul,inv_mul_cancel_right] at heq
    rwa [← heq]

lemma fixed_block {g : G} {B : Set A} (hg : g • B = B) {x : A} (hx : x ∈ B) :
    g^B.ncard.factorial • x = x := by
  have h : ∀ a, toPerm g a ∈ B ↔ a ∈ B := by
    intro a
    have ht : g • a ∈ g • B ↔ a ∈ B := Set.smul_mem_smul_set_iff
    rw [hg] at ht
    exact ht
  have hc : (toPerm g).subtypePerm h ^ B.ncard.factorial = 1 := by
    have he := pow_card_eq_one' (x := (toPerm g).subtypePerm h)
    rwa [Nat.card_perm,Nat.card_coe_set_eq] at he
  rw [Perm.subtypePerm_pow] at hc
  have hh := congrArg (fun u : Perm B => (u ⟨x,hx⟩).val) hc
  change ((toPermHom G A g)^B.ncard.factorial) x = x at hh
  rw [← map_pow] at hh
  exact hh

lemma pow_of_dvd {F : Type} [Monoid F] {x : F} {d m : ℕ} (hd : d ∣ m) (hx : x^d = 1) :
    x^m = 1 := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul,hx,one_pow]

lemma fixed_dvd [IsPretransitive G A] {F : Type} [Field F]
    {B : Set A} (hb : IsBlock G B) (hn : B.Nonempty)
    {m p d : ℕ} (hm : m ≠ 0) (hp : 0 < p) (hd : d ∣ p-1)
    (hper : m.gcd (p^B.ncard.factorial-1) ∣ d)
    (r : A → F) (hr : ∀ i, r i^m = 1)
    (hf : ∀ i, r i ^ p = r i → ∃ g : G, g • i = i ∧ ∀ j, r (g • j) = r j^p) :
    B.ncard ∣ {i | r i ^ d = 1}.ncard := by
  apply union_dvd hb hn
  intro g i hi hdi j hj
  change r i ^ d = 1 at hdi
  have hi' : r i ^ p = r i := by
    have he := pow_of_dvd hd hdi
    calc
      _ = r i^(p-1)*r i := by rw [← pow_succ,Nat.sub_add_cancel hp]
      _ = _ := by rw [he,one_mul]
  obtain ⟨σ,hσ,hf'⟩ := hf i hi'
  have hs : σ • g • B = g • B := (hb.translate g).smul_eq_of_mem hi (by rwa [hσ])
  have he (k : ℕ) : r (σ^k • j) = r j^(p^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' σ, mul_smul,hf',ih,pow_succ p,pow_mul]
  have hh := he B.ncard.factorial
  have hh' := fixed_block hs hj
  rw [Set.ncard_smul_set] at hh'
  rw [hh'] at hh
  have hr' : r j ≠ 0 := by
    intro hz
    have := hr j
    rw [hz,zero_pow hm] at this
    exact zero_ne_one this
  have hv : r j^(p^B.ncard.factorial-1) = 1 := by
    apply mul_right_cancel₀ hr'
    rw [← pow_succ,Nat.sub_add_cancel (pow_pos hp _),← hh,one_mul]
  exact pow_of_dvd ((Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (hr j)) (orderOf_dvd_of_pow_eq_one hv)).trans hper)
    (pow_orderOf_eq_one (r j))
end SunFrobBlocks

/- Count the roots that reduce to the prime field. -/
namespace SunFrobBlocks
open Polynomial Finset NumberField MulAction
variable {A F : Type} [Fintype A] [Field F] {d p m : ℕ}

lemma roots_card [hp : Fact p.Prime] [CharP F p] (hd : d ∣ p-1) :
    (nthRootsFinset d (1 : F)).card = d := by
  have hf : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [hf] at hg
  have h : IsPrimitiveRoot (g : ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  let f := ZMod.castHom (dvd_refl p) F
  have h' := h.map_of_injective f.injective
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hprim := h'.pow (by have := hp.out.two_le;omega) hk
  exact hprim.card_nthRootsFinset

open scoped Classical in
lemma count_fixed [hp : Fact p.Prime] [CharP F p] (hp2 : 2 < p) (hmp : (m : F) ≠ 0)
    (hd : d ∣ p-1) (hm : d ∣ m)
    (r : A → F) {c : ℕ} (hf : (∏ i, (X - C (r i))) * (X - 1)^2 =
      X^c * ((X : F[X])^m - 1)^p) :
    {i | r i ^ d = 1}.ncard = p*d-2 := by
  let s := univ.filter fun i => r i ^ d = 1
  let t := nthRootsFinset d (1 : F)
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmt : Set.MapsTo r s t := fun i hi =>
    (mem_nthRootsFinset hd' _).mpr (mem_filter.mp hi).2
  have he : {i | r i ^ d = 1} = (s : Set A) := by ext; simp [s]
  rw [he,Set.ncard_coe_finset,card_eq_sum_card_fiberwise hmt]
  have hc (b : F) (hb : b ∈ t) :
      (s.filter fun i => r i = b).card = if b = 1 then p-2 else p := by
    have hb' := (mem_nthRootsFinset hd' _).mp hb
    have hz : b ≠ 0 := fun h => zero_ne_one (α := F) (by rwa [h,zero_pow hd'.ne'] at hb')
    have h : s.filter (fun i => r i = b) = univ.filter (fun i => r i = b) := by
      ext i
      simp only [s,mem_filter,mem_univ,true_and]
      exact and_iff_right_of_imp (fun h => h.symm ▸ hb')
    rw [h]
    exact SunResidue.cluster_card hp2 hmp r hf b hz (pow_of_dvd hm hb')
  have h1 : (1 : F) ∈ t := (mem_nthRootsFinset hd' _).mpr (one_pow _)
  rw [← add_sum_erase _ _ h1,hc _ h1,if_pos rfl]
  have hsum : (∑ b ∈ t.erase 1, (s.filter fun i => r i = b).card) = (d-1)*p := by
    rw [sum_congr rfl (g := fun _ => p) (fun i hi =>
      (hc i (mem_erase.mp hi).2).trans (if_neg (mem_erase.mp hi).1)),
      sum_const,card_erase_of_mem h1,smul_eq_mul,show t.card = d from roots_card hd]
  rw [hsum,Nat.sub_mul,one_mul,mul_comm d p]
  have := Nat.le_mul_of_pos_right p hd'
  omega

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
lemma lift_frob [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ σ : Gal(L/ℚ), ∀ x : 𝓞 L, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x)^p := by
  have h : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← show Ideal.span {(p : ℤ)} = Q.under ℤ from Q.over_def _]
    rw [Nat.card_congr (Int.quotientSpanEquivZMod (p : ℤ)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card,Int.natAbs_natCast]
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  refine ⟨σ,fun x => ?_⟩
  rw [← map_pow,Ideal.Quotient.eq]
  have hh : σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hσ x
  rwa [h] at hh
end SunFrobBlocks

/- Combine transitive inertia fibers with the Frobenius permutation on residues. -/
namespace SunFrobBlocks
open SunResidue SunNewton Polynomial NumberField MulAction Finset
open scoped Classical
variable {A F : Type} [Fintype A] [Field F] {p n m d : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] [IsPretransitive Gal(L/ℚ) A]

set_option maxHeartbeats 1100000 in
lemma frob_test (hp : p.Prime) (hp2 : 2 < p) (hpm : ¬p ∣ m) (hN : n+2 = p*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    {B : Set A} (hb : IsBlock Gal(L/ℚ) B) (hn : B.Nonempty)
    (hd : d ∣ p-1) (hm : d ∣ m) (hper : m.gcd (p^B.ncard.factorial-1) ∣ d) :
    B.ncard ∣ p*d-2 := by
  have hm' : m ≠ 0 := fun h => hpm (by rw [h];exact dvd_zero _)
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  let I := Q.inertia Gal(L/ℚ)
  have hpf : (p : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hpm)
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨c,hc'⟩ := mod_factor f hpf (Or.inr hN) hc x hx hx1 hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^p = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m p,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := fun h => zero_ne_one (α := K) (by
    have := hr' i; rwa [h,zero_pow hm'] at this)
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  obtain ⟨a,ha,_,hother⟩ := clusters hp2 Q hpm (Or.inr hN) hc x hx he hr ho
  have hfiber (i : A) : {j | r j = r i} = orbit I i := by
    symm
    have hs : orbit I i ⊆ {j | r j = r i} := by
      rintro _ ⟨σ,rfl⟩;exact hinv σ i
    apply Set.eq_of_subset_of_ncard_le hs
    have heq : {j | r j = r i} = (↑(univ.filter fun j => r j = r i) : Set A) := by ext; simp
    rw [heq,Set.ncard_coe_finset,cluster_card hp2 hmf r hc' _ (hne i) (hr' i)]
    by_cases hi : i ∈ orbit I a
    · rw [orbit_eq_iff.mpr hi,ha]
      split
      · exact le_rfl
      · rename_i h
        have hh := cluster_card hp2 hmf r hc' 1 one_ne_zero (one_pow _)
        rw [if_pos rfl] at hh
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.filter fun j => r j = 1).card by omega)
        have hb' := (mem_filter.mp hb).2
        have hba : b ∉ orbit I a := by
          intro hba
          have hbi : b ∈ orbit I i := by rw [orbit_eq_iff.mpr hi];exact hba
          exact h ((show r b = r i from hs hbi).symm.trans hb')
        have hb'' := (hother b hba).resolve_left (fun h => hne b (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))
        have hsub : (orbit I b).toFinset ⊆ univ.filter fun j => r j = 1 := by
          intro j hj
          obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
          exact mem_filter.mpr ⟨mem_univ _,(hinv σ b).trans hb'⟩
        have hle := card_le_card hsub
        rw [← Set.ncard_eq_toFinset_card',hb'',hh] at hle
        omega
    · rw [(hother i hi).resolve_left (fun h => hne i (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))]
      split <;> omega
  rw [← count_fixed hp2 hmf hd hm r hc']
  apply fixed_dvd hb hn hm' hp.pos hd hper r hr'
  intro i hi
  obtain ⟨σ,hσ⟩ := lift_frob (p := p) Q
  have ht (j : A) : r (σ • j) = r j ^ p := by unfold r;rw [he];exact hσ _
  have hs : i ∈ orbit I (σ • i) := by
    rw [← hfiber]
    exact ((ht i).trans hi).symm
  obtain ⟨τ,hτ⟩ := hs
  exact ⟨τ.val * σ, by rw [mul_smul];exact hτ,fun j => by
    rw [mul_smul];exact (hinv τ _).trans (ht j)⟩
end SunFrobBlocks

namespace SunDeep
open SunPartitions SunNewton
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open SunBasic

set_option maxHeartbeats 850000 in
lemma strong_restrictions {n : ℕ} :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬ IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p ∣ n+1 → p ∣ b+1 ∧ p ∣ k-1) ∧ (p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2)) ∧
      (∀ p m d : ℕ, p.Prime → 2 < p → ¬p ∣ m → n+2 = p*m →
        d ∣ p-1 → d ∣ m → m.gcd (p^b.factorial-1) ∣ d → b ∣ p*d-2) := by
  intro f A hi h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  obtain ⟨k,hk⟩ := hB.ncard_dvd_card ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hk' : 1 < k := by
    by_contra! he
    exact hnt (Or.inr (hB.eq_univ_of_card_lt (by
      rw [hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))
  have hbk := hk.symm.trans hnat
  refine ⟨B.ncard,k,hb,hk',hbk,?_,?_⟩
  rotate_left
  ·
    intro p m d hp hp2 hm hN hd hm' hper
    obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
    exact SunFrobBlocks.frob_test hp hp2 hm hN hc x hx he hr ho hblock
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hd hm' hper
  intro p hp hp3
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hp2 : 2 < p := by omega
  constructor
  · intro hN
    obtain ⟨a,ha,ha',ho',hmix⟩ := inertia_structure hp hp3 (Or.inl hN) Q hc x hx hne he hr
    have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      exact (under_nat (p := p) Q).mpr hN
    obtain ⟨z,_,hz'⟩ := Ideal.IsPrime.prod_mem_iff.mp (hz.symm ▸ hNQ : (∏ i, -x i) ∈ Q)
    rw [neg_mem_iff] at hz'
    have hu (i : A) (h : x i ∈ Q) : i = z :=
      hx (SunBlocks.unique_zero Q (Nat.succ_pos n) hNQ _ _ h hz' (hr i) (hr z))
    have hz1 : (orbit I z).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨z,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hu
      rw [show x (σ • z) = σ.val • x z from he _ _]
      exact (SunBlocks.inertia_mem Q σ.val σ.prop _).mpr hz'
    apply block_congruences hp hN hb hk' hbk
    rw [← hnat]
    exact with_simple I hp hp3 ha hz1 (fun i hi hiz =>
      ho' i hi (fun h => hiz (hu i h))) hmix hblock hb
  · intro hN
    obtain ⟨a,ha,_,ho',hmix⟩ := inertia_structure hp hp3 (Or.inr hN) Q hc x hx hne he hr
    have hu (i : A) : x i ∉ Q := by
      intro h'
      have hpow := Ideal.pow_mem_of_mem Q h' (n+2) (by omega)
      rw [hr] at hpow
      have h1 := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) h') hpow
      rw [sub_sub_cancel] at h1
      have h2 : ((n+2 : ℕ) : 𝓞 L) ∈ Q := by
        exact (under_nat (p := p) Q).mpr hN
      have h3 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h2 h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h3)
    exact no_simple I hp hp2 ha (fun i hi => ho' i hi (hu i))
      hmix hblock hb
end SunDeep

/- The real-root obstruction in even degrees. -/
namespace SunPartitions
open Polynomial OeisA217785 MulAction SunResultantProof

open scoped Classical
theorem positive {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 < ((polyS n).map (Int.castRingHom ℝ)).eval x := by
  rw [eval_map]
  simp only [polyS, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  apply Finset.sum_pos'
  · intro i hi
    simp only [map_add, Int.coe_castRingHom, Int.cast_natCast, Int.cast_one]
    positivity
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp

theorem no_real_root_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    ¬ ((polyS n).map (Int.castRingHom ℝ)).IsRoot x := by
  rw [IsRoot.def]
  by_cases hx : 0 ≤ x
  · exact (positive hx n).ne'
  intro hz
  have hs := congrArg (eval x) (series_sparse ℝ n)
  simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_add, eval_C, hz, mul_zero] at hs
  have he : 0 ≤ x^n := hn.pow_nonneg x
  have hneg : x^(n+1) ≤ 0 := by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos he (le_of_not_ge hx)
  have hpos : 0 ≤ x^(n+2) := by rw [pow_succ]; exact mul_nonneg_of_nonpos_of_nonpos hneg (le_of_not_ge hx)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)+2 by positivity) hneg,
    mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hpos]

private theorem real_factor_no_root {n : ℕ} (hn : Even n) {a : ℚ[X]} (ha : a ∣ (polyS n).map (Int.castRingHom ℚ)) :
    ∀ x : ℝ, ¬ (a.map (algebraMap ℚ ℝ)).IsRoot x := by
  obtain ⟨b, hb⟩ := ha
  intro x h
  apply no_real_root_of_even hn x
  have he : (polyS n).map (Int.castRingHom ℝ) =
      ((polyS n).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [he,hb, Polynomial.map_mul, IsRoot.def, eval_mul, h.eq_zero, zero_mul]

theorem even_degree {n : ℕ} (hn : Even n) {a : ℚ[X]} (ha : a ∣ (polyS n).map (Int.castRingHom ℚ)) :
    Even a.natDegree := by
  let P := a.map (algebraMap ℚ ℝ)
  have hd : P.natDegree = a.natDegree := natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective a
  have hnr : ∀ x : ℝ, ¬ P.IsRoot x := real_factor_no_root hn ha
  have h1 : ∀ y, P.IsRoot y → y < 0 := fun y hy => (hnr y hy).elim
  have h2 : ∀ y, P.IsRoot y → (0 : ℝ) < y := fun y hy => (hnr y hy).elim
  rcases a.natDegree.even_or_odd with h | h
  · exact h
  exfalso
  have hs : Int.negOnePow (P.natDegree : ℤ) = -1 := Int.negOnePow_odd _ (by exact_mod_cast hd ▸ h)
  rcases le_total 0 P.leadingCoeff with hl | hl
  · have ht := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg h2 hl
    rw [hs] at ht
    have hp := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg h1 hl
    norm_num at ht
    linarith
  · have ht := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos h2 hl
    rw [hs] at ht
    have hp := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos h1 hl
    norm_num at ht
    linarith

lemma proper_even (f : ℚ[X]) (hd : 0 < f.natDegree) (hs : f.Separable)
    (hev : ∀ a : ℚ[X], a ∣ f → Even a.natDegree)
    (hi : ¬ Irreducible f) :
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ S : Finset A, 0 < S.card ∧ Even S.card ∧ S.card < Fintype.card A ∧
      ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S := by
  intro L A
  have hc : Fintype.card A = f.natDegree := card_rootSet_eq_natDegree hs (SplittingField.splits f)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ hd)
  let g := minpoly ℚ a.val
  have hg : Irreducible g := minpoly.irreducible (IsIntegral.of_finite ℚ a.val)
  have hf : f ≠ 0 := (mem_rootSet.mp a.prop).1
  have hdv : g ∣ f := minpoly.dvd ℚ a.val (mem_rootSet.mp a.prop).2
  have hl : g.natDegree < f.natDegree := by
    by_contra! h
    exact hi ((associated_of_dvd_of_natDegree_le hdv hf h).irreducible_iff.mp hg)
  have hsp : (g.map (algebraMap ℚ L)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf) (Polynomial.map_dvd _ hdv)

  let S := Finset.univ.filter (fun i : A => i.val ∈ g.rootSet L)
  have hs' (i : A) : i ∈ S ↔ i.val ∈ g.rootSet L := by simp [S]
  have heq : S.card = g.natDegree := by
    let e : ↑S → g.rootSet L := fun i => ⟨i.val.val,(hs' _).mp i.prop⟩
    have hinj : Function.Injective e := fun i j h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : g.rootSet L => z.val) h))
    have hsur : Function.Surjective e := by
      intro z
      let u : A := ⟨z.val,mem_rootSet.mpr ⟨hf,by
        obtain ⟨q,hq⟩ := hdv
        exact (congrArg (aeval z.val) hq).trans (by rw [map_mul,(mem_rootSet.mp z.prop).2,zero_mul])⟩⟩
      exact ⟨⟨u,(hs' u).mpr z.prop⟩,rfl⟩
    have hh := Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsur⟩)
    rwa [Fintype.card_coe,card_rootSet_eq_natDegree hg.separable hsp] at hh
  refine ⟨S,heq.symm ▸ hg.natDegree_pos,heq.symm ▸ hev g hdv,by omega,?_⟩
  intro σ i
  rw [hs',hs',mem_rootSet,mem_rootSet]
  change (_ ∧ aeval (σ i.val) g = 0) ↔ _
  rw [aeval_algHom_apply,← map_zero σ,σ.injective.eq_iff,map_zero]
end SunPartitions

/- A restriction on the degree of a proper factor at each of the two neighbors. -/
namespace SunPartitions
open SunBlocks SunResidue NumberField Polynomial MulAction OeisA217785 Finset
open scoped Classical
open SunBasic

set_option maxHeartbeats 850000 in
lemma degree_test {n : ℕ} (heven : Even n) (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ d < n ∧
      ∀ p : ℕ, p.Prime → 3 < p → (p ∣ n+1 ∨ p ∣ n+2) →
        p ∣ d ∨ p ∣ n-d ∨ (p ∣ n+1 ∧ (p ∣ d-1 ∨ p ∣ n-d-1)) := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  obtain ⟨S,hS,hE,hsmall,hinv⟩ := proper_even f (hd.symm ▸ hn) hs (fun _ h => even_degree heven h) hi
  refine ⟨S.card,hS,hE,hsmall.trans_eq hc,?_⟩
  intro p hp hp3 hN
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))

  obtain ⟨x,hx,he,hr,_,ho⟩ := reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨z,_,_,hord,_⟩ := SunNewton.inertia_structure hp hp3 hN Q hc x hx hne he hr
  have cut (T : Finset A) (ht : ∀ σ ∈ I, ∀ i : A, σ • i ∈ T ↔ i ∈ T)
      (hu : z ∉ T) : p ∣ T.card ∨ (p ∣ n+1 ∧ p ∣ T.card-1) := by
    have hd (i : A) (hi : i ∈ T) (h : x i ∉ Q) : p ∣ (orbit I i).ncard := by
      apply hord i _ h
      rintro ⟨σ,rfl⟩
      exact hu ((ht σ.val σ.prop _).mp hi)
    by_cases hz : ∀ i ∈ T, x i ∉ Q
    · left
      rw [← Set.ncard_coe_finset]
      exact SunDeep.count (G := I) (T : Set A) (fun σ => ht σ.val σ.prop)
        (fun i hi => hd i hi (hz i hi))
    push Not at hz
    obtain ⟨a,ha,hz⟩ := hz
    have hpow := Ideal.pow_mem_of_mem Q hz (n+2) (by omega)
    rw [hr] at hpow
    have h1 := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) hz) hpow
    rw [sub_sub_cancel] at h1
    have hN1 : p ∣ n+1 := (SunNewton.under_nat (p := p) Q).mp h1
    have hu' (i : A) : x i ∈ Q ↔ i = a :=
      ⟨fun h => hx (unique_zero Q (Nat.succ_pos n) h1 _ _ h hz (hr i) (hr a)),by rintro rfl; exact hz⟩
    refine Or.inr ⟨hN1,?_⟩
    rw [← card_erase_of_mem ha,← Set.ncard_coe_finset]
    apply SunDeep.count (G := I)
    · intro σ i
      have hf : σ.val • i = a ↔ i = a := by rw [← hu',he,inertia_mem Q σ.val σ.prop,hu']
      change σ.val • i ∈ T.erase a ↔ i ∈ T.erase a
      rw [mem_erase,mem_erase,ht σ.val σ.prop]
      exact and_congr (not_congr hf) Iff.rfl
    · intro i h
      have hi := mem_erase.mp h
      exact hd i hi.2 (mt (hu' i).mp hi.1)
  by_cases hu : z ∈ S
  · have hcut := cut Sᶜ (by
      intro σ _ i
      rw [mem_compl,mem_compl,hinv]) (by simpa)
    have hcs : Sᶜ.card = n-S.card := card_compl _ |>.trans (congrArg (· - S.card) hc)
    rw [hcs] at hcut
    exact Or.inr (hcut.imp_right (fun h => ⟨h.1,Or.inr h.2⟩))
  · exact (cut S (fun σ _ => hinv σ) hu).imp_right fun h => Or.inr ⟨h.1,Or.inl h.2⟩
end SunPartitions

/- Verified primitivity up to 10,000. -/
namespace SunCensus
open Polynomial OeisA217785 MulAction
open scoped Classical

lemma power_bound {N D : ℕ} (hN : 0 < N) (h : N ≤ 10002) (hD : 0 < D)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D) :
    N ∣ D^13 := by
  rw [← Nat.factorization_le_iff_dvd hN.ne' (by positivity),Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h0 : N.factorization p = 0
  · simp [h0]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0)
  have hb := hp p hprime (Nat.dvd_of_factorization_pos h0)
  have hc := (hprime.dvd_iff_one_le_factorization hD.ne').mp hb
  have hle : N.factorization p ≤ 13 := by
    by_contra! he
    have h1 := Nat.le_of_dvd hN ((hprime.pow_dvd_iff_le_factorization hN.ne').mpr
      (show 14 ≤ N.factorization p from he))
    have h2 := Nat.pow_le_pow_left hprime.two_le 14
    norm_num at h2
    omega
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 65000000 in
lemma found {b k : ℕ} (hb : 1 < b) (hk : 1 < k) (h : b*k ≤ 10000) (ht : (fun b k : ℕ =>
      (6*(b+1))^13 % (b*k+1) == 0 &&
      (b*k+2).minFac != b*k+2 &&
      (b*k+2).primeFactorsList.all (fun p => p ≤ 3 || (p-2)%b == 0 || (b+2)%p == 0)) b k) :
    b = 3 ∧ k = 341 := by
  let test := (fun b k : ℕ =>
      (6*(b+1))^13 % (b*k+1) == 0 &&
      (b*k+2).minFac != b*k+2 &&
      (b*k+2).primeFactorsList.all (fun p => p ≤ 3 || (p-2)%b == 0 || (b+2)%p == 0))
  let check := (fun a len : ℕ =>
      (List.range' a len).flatMap fun b =>
        ((List.range' 2 (10000/b-1)).filter (test b)).map (fun k => (b,k)))
  have b0 : check 2 20 = [(3,341)] := by
    unfold check test
    decide +kernel
  have b1 : check 22 100 = [] := by
    unfold check test
    decide +kernel
  have b2 : check 122 500 = [] := by
    unfold check test
    decide +kernel
  have b3 : check 622 1000 = [] := by
    unfold check test
    decide +kernel
  have b4 : check 1622 1000 = [] := by
    unfold check test
    decide +kernel
  have b5 : check 2622 1000 = [] := by
    unfold check test
    decide +kernel
  have b6 : check 3622 1379 = [] := by
    unfold check test
    decide +kernel
  have hb' : b ≤ 5000 := by have := Nat.mul_le_mul_left b hk;omega
  have hk' : k ≤ 10000/b := by rw [Nat.le_div_iff_mul_le (by omega),mul_comm];exact h
  have he (a len : ℕ) (ha : a ≤ b) (hl : b < a+len) : (b,k) ∈ check a len := by
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range'.mpr ⟨b-a,by omega,by omega⟩,?_⟩
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨k-2,by omega,by omega⟩,ht⟩,rfl⟩
  by_cases h1 : b < 22
  · have hv := he 2 20 hb h1
    rw [b0] at hv
    simpa using hv
  by_cases h2 : b < 122
  · have hv := he 22 100 (by omega) h2; rw [b1] at hv;exact (List.not_mem_nil hv).elim
  by_cases h3 : b < 622
  · have hv := he 122 500 (by omega) h3; rw [b2] at hv;exact (List.not_mem_nil hv).elim
  by_cases h4 : b < 1622
  · have hv := he 622 1000 (by omega) h4; rw [b3] at hv;exact (List.not_mem_nil hv).elim
  by_cases h5 : b < 2622
  · have hv := he 1622 1000 (by omega) h5; rw [b4] at hv;exact (List.not_mem_nil hv).elim
  by_cases h6 : b < 3622
  · have hv := he 2622 1000 (by omega) h6; rw [b5] at hv;exact (List.not_mem_nil hv).elim
  have hv := he 3622 1379 (by omega) (by omega); rw [b6] at hv;exact (List.not_mem_nil hv).elim

theorem primitive {n : ℕ} (hn : n ≤ 10000) (hM : ¬ (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A := by
  intro f A hi
  by_contra h
  obtain ⟨b,k,hb,hk,hbk,ht,hf⟩ := SunDeep.strong_restrictions (n := n) hi h
  subst n
  have hp : b*k+1 ∣ (6*(b+1))^13 := by
    apply power_bound (by omega) (by omega) (by positivity)
    intro p hprime hd
    by_cases h3 : 3 < p
    · exact dvd_mul_of_dvd_right (((ht p hprime h3).1 hd).1) _
    have := hprime.two_le
    have h6 : p ∣ 6 := by interval_cases p <;> decide
    exact dvd_mul_of_dvd_left h6 _
  let test := (fun b k : ℕ =>
      (6*(b+1))^13 % (b*k+1) == 0 &&
      (b*k+2).minFac != b*k+2 &&
      (b*k+2).primeFactorsList.all (fun p => p ≤ 3 || (p-2)%b == 0 || (b+2)%p == 0))
  have hh : test b k := by
    have hm := (Nat.not_prime_iff_minFac_lt (show 2 ≤ b*k+2 by omega)).mp hM
    simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Nat.mod_eq_zero_of_dvd hp,
      List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨trivial,hm.ne⟩,?_⟩
    intro p hmem
    by_cases h3 : p ≤ 3
    · exact Or.inl (Or.inl h3)
    rcases (ht p (Nat.prime_of_mem_primeFactorsList hmem) (by omega)).2
      (Nat.dvd_of_mem_primeFactorsList hmem) with h|h
    · exact Or.inl (Or.inr (Nat.mod_eq_zero_of_dvd h))
    · exact Or.inr (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨rfl,rfl⟩ := found hb hk hn hh
  have hbad := hf 41 25 5 (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide)
  exact (by decide : ¬ 3 ∣ 41*5-2) hbad
end SunCensus

/- When the local cycle has no proper cofactor. -/
namespace SunEven
lemma three_mod_eight (a : ℕ) : 3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

lemma residual {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) ∧ 2*(p-2) < n) :
    (n+1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3 := by
  have hM : ¬ (n+2).Prime :=
    by
      intro hp
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := he
      omega
  have hsmall (m : ℕ) (hm : m = n+1 ∨ m = n+2) (hc : ¬m.Prime)
      (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p = 2 ∨ p = 3 := by
    have := hp.two_le
    by_contra hh
    have hd' : p ∣ n+1 ∨ p ∣ n+2 := by rcases hm with rfl|rfl <;> simp [hd]
    apply h
    refine ⟨p,hp,by omega,hd',?_⟩
    obtain ⟨k,hk⟩ := hd
    have h2 : 2 ≤ k := by
      by_contra! h'
      interval_cases k
      · simp at hk;omega
      · rw [mul_one] at hk
        exact hc (hk.symm ▸ hp)
    have hb := Nat.mul_le_mul_left p h2
    rcases hm with hm|hm <;> omega
  have hm := hsmall _ (Or.inr rfl) hM
  refine ⟨?_,hm⟩
  by_contra hc
  have h3 : n+1 = 3^(n+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hp hd
    apply (hsmall _ (Or.inl rfl) hc d hp hd).resolve_left
    rintro rfl
    have hh := even_iff_two_dvd.mp he
    omega
  have hd : 3 ∣ n+1 := by
    have hk : (n+1).primeFactorsList.length ≠ 0 := by
      intro h0;rw [h0,pow_zero] at h3;omega
    exact h3.symm ▸ (dvd_pow_self 3 hk)
  have h2 : n+2 = 2^(n+2).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hp h'
    apply (hm d hp h').resolve_right
    rintro rfl;omega
  have hk : 3 ≤ (n+2).primeFactorsList.length := by
    by_contra! ht
    interval_cases h' : (n+2).primeFactorsList.length <;> norm_num at h2 <;> omega
  have h8 : 8 ∣ n+2 := by rw [h2]; exact pow_dvd_pow 2 hk
  have hl := three_mod_eight (n+1).primeFactorsList.length
  omega
end SunEven

/- Frobenius on the reciprocal roots at an unramified prime. -/
namespace SunFrob
open NumberField MulAction Polynomial OeisA217785 SunNewton Finset Equiv
open SunBasic

open scoped Classical
variable {n p : ℕ} {A R K : Type} [CommRing R] [IsDomain R] [Field K]

lemma different (f : R →+* K) (x : A → R) (hx : Function.Injective x)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (hN : ((n+1 : ℕ) : K) ≠ 0) (hM : ((n+2 : ℕ) : K) ≠ 0)
    (hu : ∀ i, f (x i) ≠ 1) : Function.Injective (fun i => f (x i)) := by
  intro i j hij
  change f (x i) = f (x j) at hij
  by_contra h
  have hs : (∑ k ∈ range (n+2), x i^k * x j^(n+2-1-k)) = ((n+2 : ℕ) : R) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.ne h))
    rw [geom_sum₂_mul,hr,hr]
    push_cast;ring
  have ht := congrArg f hs
  simp only [map_sum,map_mul,map_pow,← hij,map_natCast,geom_sum₂_self] at ht
  have ht' : f (x i)^(n+1) = 1 := by
    apply mul_left_cancel₀ hM
    rwa [mul_one]
  have hv := congrArg f (hr i)
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,pow_succ,ht'] at hv
  apply hu i
  apply mul_left_cancel₀ hN
  linear_combination -hv

set_option maxHeartbeats 800000 in
theorem lift (hp : p.Prime) (hpN : ¬p ∣ n+1) (hpM : ¬p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Fintype.card A = n ∧
    ∃ (σ : Perm A), σ ∈ (toPermHom f.Gal A).range ∧
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (r : A → K),
      Function.Injective r ∧ (∀ i, r i ≠ 1) ∧
      (∀ i, r i ^ (n+2) = ((n+2 : ℕ) : K)*r i - ((n+1 : ℕ) : K)) ∧
      ∀ d i, r ((σ^d) i) = r i ^ (p^d) := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hN : ((n+1 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpN
  have hM : ((n+2 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpM
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let r (i : A) := q (x i)
  have hu (i : A) : r i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-r i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    have h := congrArg q ho
    simp only [map_mul,map_prod,map_sub,map_one,map_natCast] at h
    rw [ht,mul_zero] at h
    exact mul_ne_zero hN hM h.symm
  obtain ⟨τ,hτ⟩ := SunFrobBlocks.lift_frob (p := p) Q
  let σ : Perm A := toPermHom f.Gal A τ
  refine ⟨hc,σ,⟨τ,rfl⟩,K,inferInstance,inferInstance,r,different q x hx hr hN hM hu,hu,?_,?_⟩
  · intro i
    have h := congrArg q (hr i)
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,← Nat.cast_succ] at h
    exact h
  · intro d i
    induction d with
    | zero => simp
    | succ d ih =>
      have h (j : A) : r (σ j) = r j ^ p := by
        change q (x (τ • j)) = _
        rw [he]; exact hτ _
      rw [pow_succ',Perm.mul_apply,h,ih,← pow_mul,pow_succ]
end SunFrob

/- A direct six-cycle via Frobenius modulo three. -/
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical

lemma six_root {K : Type} [Field K] [CharP K 3] (x : K)
    (hx : x ≠ 1) (he : x^8 = ((8 : ℕ) : K)*x - ((7 : ℕ) : K)) :
    x^9 ≠ x ∧ x^27 ≠ x := by
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hf : x^8 + x + 1 = 0 := by
    norm_num at he
    linear_combination he + (3*x-2)*h3
  have hn : x ≠ 0 := by rintro rfl;simp at hf
  constructor
  · intro h
    have h₁ : x^8 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    apply hx
    linear_combination hf - h₁ - h3
  · intro h
    have h₁ : x^26 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    have ht : x^5+x^2+1 = 0 := by
      have h₂ : x^8 = -(x+1) := by linear_combination hf
      rw [show 26 = 8*3+2 by decide,pow_add,pow_mul,h₂,neg_pow,add_pow_char,one_pow] at h₁
      linear_combination -h₁
    apply hx
    linear_combination (x^2+x-1)*hf + (-x^5-x^4+x^3+x^2+x)*ht - (x^3+x^2)*h3

lemma six_perm {A : Type} [Fintype A] (hc : Fintype.card A = 6) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i ∧ (σ^3) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i).1 (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 4 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i).1 (by simpa [hn] using hv)
    · exact (h i).2 (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem six :
    let f := (polyS 6).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 6) (p := 3) (by decide) (by decide) (by decide)
  apply SunCycles.lift_cycle hσ
  apply six_perm hc
  intro i
  obtain ⟨h2,h3⟩ := six_root (x i) (hu i) (hx i)
  constructor
  · intro h;exact h2 ((hf 2 i).symm.trans (congrArg x h))
  · intro h;exact h3 ((hf 3 i).symm.trans (congrArg x h))
end SunFrob

/- A full cycle in degree four. -/
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical

lemma four_root {K : Type} [Field K] [CharP K 7] (x : K)
    (hx : x ≠ 1) (he : x^6 = ((6 : ℕ) : K)*x - ((5 : ℕ) : K)) : x^49 ≠ x := by
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : (7:K) = 0 := by simpa using CharP.cast_eq_zero K 7
  have hf : x^6 + x - 2 = 0 := by
    norm_num at he
    linear_combination he + (x-1)*h7
  have h₁ : x^7 = 2*x-x^2 := by linear_combination x*hf
  have ht : 2*(2*x-x^2)-(2*x-x^2)^2 = x := by
    rw [show 49=7*7 by decide,pow_mul,h₁,sub_pow_char,mul_pow,show (x^2)^7 = (x^7)^2 from
      by rw [← pow_mul,← pow_mul,mul_comm],h₁] at h
    linear_combination h - 18*(2*x-x^2)*h7
  apply hx
  linear_combination (x^2+4*x+4)*hf + (x^4+x^3+2*x^2+5*x+4)*ht -
    (x^7+x^4-x^3-x^2+x-1)*h7

lemma four_perm {A : Type} [Fintype A] (hc : Fintype.card A = 4) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i) (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 3 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i) (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem four :
    let f := (polyS 4).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 4) (p := 7) (by decide) (by decide) (by decide)
  apply SunCycles.lift_cycle hσ
  apply four_perm hc
  intro i h
  exact four_root (x i) (hu i) (hx i) ((hf 2 i).symm.trans (congrArg x h))
end SunFrob

namespace OMA.R_OeisA217785_conjecture_4_R2_H2_R2

open Polynomial OeisA217785 MulAction
open scoped Classical

/-- Rational irreducibility when both the leading coefficients and an even
proper factor degree survive the arithmetic tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
    (∃ A B : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
      ∀ L e u : ℕ, (L=A ∨ L=B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
        (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e) →
    (∃ d : ℕ, 0 < d ∧ Even d ∧ d < n ∧
      ∀ p : ℕ, p.Prime → 3 < p → (p ∣ n+1 ∨ p ∣ n+2) →
        p ∣ d ∨ p ∣ n-d ∨ (p ∣ n+1 ∧ (p ∣ d-1 ∨ p ∣ n-d-1))) →
    Irreducible ((polyS n).map (Int.castRingHom ℚ))

/-- Primitivity is needed only above ten thousand and when the block
sizes pass the simultaneous tests at all primes of both neighbors. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
    (∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p ∣ n+1 → p ∣ b+1 ∧ p ∣ k-1) ∧ (p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2)) ∧
      (∀ p m d : ℕ, p.Prime → 2 < p → ¬p ∣ m → n+2 = p*m →
        d ∣ p-1 → d ∣ m → m.gcd (p^b.factorial-1) ∣ d → b ∣ p*d-2)) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A

/-- The only remaining cycle question has n+1 prime and n+2 supported
on 2 and 3. The cases n=4 and n=6 are proved directly. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ n → Even n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
    (n+1).Prime → (∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y

open SunBasic

lemma cyclic (hi : H1) (hb : H2) (hs : H3) (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A
  let G := (toPermHom f.Gal A).range
  have hn1 : 1 ≤ n := by omega
  have hirr : Irreducible f := by
    by_contra h
    exact h (hi n hn he hx (SunResultantProof.leading_obstruction hn1 h)
      (SunPartitions.degree_test he hn1 h))
  have hprim : IsPreprimitive G A := by
    by_cases hl : n ≤ 10000
    · have hm : ¬ (n+2).Prime := by
        intro hp
        obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
        obtain ⟨b,hb⟩ := he
        omega
      exact SunCensus.primitive hl hm hirr
    by_contra h
    exact h (hb n (by omega) he hx (SunDeep.strong_restrictions hirr h) hirr)
  by_cases h : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) ∧ 2*(p-2) < n
  · obtain ⟨p,hp,hp3,hN,hsmall⟩ := h
    obtain ⟨g,hg,hcy,hcard⟩ := SunNewton.neighbor_cycle hp hp3 hN
    have hd : f.natDegree = n :=
      (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
    have hc : Fintype.card A = n :=
      (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f)).trans hd
    have ha : alternatingGroup A ≤ G := SunShort.half hprim hg hcy
      (by rw [Nat.card_eq_fintype_card,hc,hcard];exact hsmall)
    obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha (by omega) (fun _ =>
      SunBasic.sign_obstruction hn1 he hx)
    exact SunCycles.lift_cycle ht htc
  obtain ⟨hp,hm⟩ := SunEven.residual hn he h
  by_cases h10 : 10 ≤ n
  · exact hs n h10 he hx hp hm hirr hprim
  have hc : n = 4 ∨ n = 6 := by
    have h8 : n ≠ 8 := by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
    obtain ⟨k,hk⟩ := he
    omega
  rcases hc with rfl|rfl
  · exact SunFrob.four
  · exact SunFrob.six

theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R2.H2 := by
  intro hi hb hs n hn he hx
  obtain ⟨p,hp,_,_,hirr⟩ := SunPrimeSpecialization.cycle_irreducible_mod (polyS n)
    (by rw [exact_degree];omega) ∅ (separable n) (cyclic hi hb hs n hn he hx)
  exact ⟨p,hp,hirr⟩

end OMA.R_OeisA217785_conjecture_4_R2_H2_R2
