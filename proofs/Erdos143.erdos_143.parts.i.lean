import FormalConjectures.ErdosProblems.«143»
import Mathlib

/-!
# Erdős 143(i)

Following Koukoulopoulos, Lamzouri and Lichtman, arXiv:2502.09539, §2.
The contradiction hypothesis is an eventual positive lower bound for the counting density.
It supplies reciprocal mass on each late geometric layer. Behrend's theorem allows
each new block to avoid a finite union of scaled integer grids from earlier blocks.
The resulting family has controlled rough-multiple mass and separation across blocks.

The overlap estimates reduce the rational case to a weighted graph of bounded-height
fractions. The graph argument uses exponent three, records exact valuations for
nonsharp primes, and prunes edges at the remaining primes. Negative centers are
absorbed before the numerator factorization and the two primitive-family sums of §8.
-/

/- The following Behrend estimate is from TheWaler, open-math-agents PR #6319. -/
open scoped BigOperators
namespace Behrend

noncomputable section

def weight (s : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-s)

def avg (s : ℝ) (f : ℕ → ℝ) : ℝ := ∑' n, weight s n * f n

def bounded (f : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ n, |f n| ≤ C

lemma zz0t (c : ℝ) : bounded (fun _ => c) := ⟨|c|, fun _ => le_rfl⟩

lemma bounded_add {f g : ℕ → ℝ} (hf : bounded f) (hg : bounded g) :
    bounded (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun n => (abs_add_le _ _).trans (add_le_add (ha n) (hb n))⟩

lemma bounded_mul {f g : ℕ → ℝ} (hf : bounded f) (hg : bounded g) :
    bounded (fun n => f n * g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a*b, fun n => (abs_mul _ _).le.trans
    (mul_le_mul (ha n) (hb n) (abs_nonneg _) ((abs_nonneg _).trans (ha n)))⟩

lemma bounded_sum {ι : Type*} (P : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ p ∈ P, bounded (f p)) : bounded (fun n => ∑ p ∈ P, f p n) := by
  choose! C hC using hf
  exact ⟨∑ p ∈ P, C p, fun n => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p hp => hC p hp n)⟩

lemma zz0s (s : ℝ) (n : ℕ) : 0 ≤ weight s n := Real.rpow_nonneg (by positivity) _

lemma weight_mul (s : ℝ) (p n : ℕ) : weight s (p*n) = weight s p * weight s n := by
  simp only [weight, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

lemma weight_summable {s : ℝ} (hs : 1 < s) : Summable (weight s) :=
  Real.summable_nat_rpow.mpr (by linarith)

lemma zz14 {s : ℝ} (hs : 1 < s) {f : ℕ → ℝ} (hf : bounded f) :
    Summable (fun n => weight s n * f n) := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_norm_bounded ((weight_summable hs).mul_right C) fun n => ?_
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zz0s s n)] using
    mul_le_mul_of_nonneg_left (hC n) (zz0s s n)

lemma avg_mono {s : ℝ} (hs : 1 < s) {f g : ℕ → ℝ} (hf : bounded f) (hg : bounded g)
    (h : ∀ n, f n ≤ g n) : avg s f ≤ avg s g :=
  (zz14 hs hf).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (h n) (zz0s _ _))
    (zz14 hs hg)

lemma avg_add {s : ℝ} (hs : 1 < s) {f g : ℕ → ℝ} (hf : bounded f) (hg : bounded g) :
    avg s (fun n => f n + g n) = avg s f + avg s g := by
  simpa only [avg, mul_add] using (zz14 hs hf).tsum_add (zz14 hs hg)

lemma zz24 (s c : ℝ) (f : ℕ → ℝ) :
    avg s (fun n => c * f n) = c * avg s f := by
  simp only [avg, mul_left_comm (weight s _) c, tsum_mul_left]

lemma avg_sum {s : ℝ} (hs : 1 < s) {ι : Type*} (P : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ p ∈ P, bounded (f p)) :
    avg s (fun n => ∑ p ∈ P, f p n) = ∑ p ∈ P, avg s (f p) := by
  simp only [avg, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun p hp => zz14 hs (hf p hp))

def divIndicator (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma bounded_div (p : ℕ) : bounded (divIndicator p) := by
  refine ⟨1, fun n => ?_⟩
  simp only [divIndicator]
  split <;> norm_num

lemma avg_dilate (s : ℝ) {p : ℕ} (hp : p ≠ 0) (f : ℕ → ℝ) :
    avg s (fun n => divIndicator p n * f n) = weight s p * avg s (fun n => f (p*n)) := by
  let g (n : ℕ) := weight s n * (divIndicator p n * f n)
  have hind : Function.Injective (fun n : ℕ => p*n) := fun a b h => (Nat.mul_right_inj hp).mp h
  have hsub : Function.support g ⊆ Set.range (fun n : ℕ => p*n) := by
    intro n hn
    by_contra h
    have hn' : ¬ p ∣ n := by
      rintro ⟨k, hk⟩
      exact h ⟨k, hk.symm⟩
    exact hn (by simp [g, divIndicator, hn'])
  change (∑' n, g n) = _
  rw [← hind.tsum_eq hsub]
  simp only [g, divIndicator, Nat.dvd_mul_right, if_true, one_mul, weight_mul, mul_assoc,
    tsum_mul_left, avg]

def omegaP (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, divIndicator p n
def mass (s : ℝ) (P : Finset ℕ) : ℝ := ∑ p ∈ P, weight s p

lemma bounded_omega (P : Finset ℕ) : bounded (omegaP P) :=
  bounded_sum _ _ (fun p _ => bounded_div p)

lemma avg_div (s : ℝ) {p : ℕ} (hp : p ≠ 0) :
    avg s (divIndicator p) = weight s p * avg s (fun _ => 1) := by
  simpa using avg_dilate s hp (fun _ => 1)

lemma avg_omega {s : ℝ} (hs : 1 < s) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    avg s (omegaP P) = mass s P * avg s (fun _ => 1) := by
  unfold omegaP mass
  rw [avg_sum hs P _ (fun p _ => bounded_div p), Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp => avg_div s (hP p hp).ne_zero

lemma avg_pair_le (s : ℝ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    avg s (fun n => divIndicator p n * divIndicator q n) ≤
      (weight s p * weight s q + (if p = q then weight s p else 0)) * avg s (fun _ => 1) := by
  by_cases hpq : p = q
  · subst q
    have hf (n : ℕ) : divIndicator p n * divIndicator p n = divIndicator p n := by
      by_cases h : p ∣ n <;> simp [divIndicator, h]
    simp only [hf, avg_div s hp.ne_zero, if_true]
    apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun n => mul_nonneg (zz0s s n) (by norm_num))
    nlinarith [sq_nonneg (weight s p)]
  · have hc := (Nat.coprime_primes hp hq).mpr hpq
    have hf (n : ℕ) : divIndicator p n * divIndicator q n = divIndicator (p*q) n := by
      have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(Nat.dvd_mul_right p q).trans h, (Nat.dvd_mul_left q p).trans h⟩,
          fun ⟨h1, h2⟩ => hc.mul_dvd_of_dvd_of_dvd h1 h2⟩
      by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n <;> simp [divIndicator, hiff, h1, h2]
    simp only [hf, avg_div s (Nat.mul_ne_zero hp.ne_zero hq.ne_zero), weight_mul, if_neg hpq, add_zero,
      le_refl]

lemma second_moment {s : ℝ} (hs : 1 < s) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    avg s (fun n => omegaP P n * omegaP P n) ≤
      (mass s P * mass s P + mass s P) * avg s (fun _ => 1) := by
  let Z := avg s (fun _ => 1)
  have hω (n : ℕ) : omegaP P n * omegaP P n =
      ∑ p ∈ P, ∑ q ∈ P, divIndicator p n * divIndicator q n := by
    simp only [omegaP, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hb (p : ℕ) := bounded_sum P (fun q n => divIndicator p n * divIndicator q n)
    (fun q _ => bounded_mul (bounded_div p) (bounded_div q))
  simp only [hω]
  rw [avg_sum hs P _ (fun p _ => hb p)]
  simp_rw [avg_sum hs P _ (fun q _ => bounded_mul (bounded_div _) (bounded_div q))]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (weight s p * weight s q + (if p = q then weight s p else 0)) * Z :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => avg_pair_le s (hP p hp) (hP q hq)
    _ = _ := by
      simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq, mass, Finset.sum_mul, Z]

lemma variance_bound {s : ℝ} (hs : 1 < s) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    avg s (fun n => (omegaP P n - mass s P)^2) ≤ mass s P * avg s (fun _ => 1) := by
  let L := mass s P
  let ω := omegaP P
  have hω : bounded ω := bounded_omega _
  have h1 := avg_add hs (bounded_mul hω hω) (bounded_mul (zz0t (-2*L)) hω)
  have h2 := avg_add hs (bounded_add (bounded_mul hω hω) (bounded_mul (zz0t (-2*L)) hω))
    (bounded_mul (zz0t (L^2)) (zz0t 1))
  have hsq (n : ℕ) : (omegaP P n - mass s P)^2 = ω n * ω n + (-2*L) * ω n + L^2 * 1 := by
    dsimp [ω, L]
    ring
  simp_rw [hsq]
  rw [h2, h1, zz24, zz24, show avg s ω = L * avg s (fun _ => 1) from avg_omega hs hP]
  linarith only [show avg s (fun n => ω n * ω n) ≤ (L*L+L)*avg s (fun _ => 1)
    from second_moment hs hP]

def charFn (T : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if T n then 1 else 0

lemma charFn_eq (T : ℕ → Prop) (n : ℕ) [Decidable (T n)] :
    charFn T n = if T n then 1 else 0 := by classical simp [charFn]

lemma bounded_char (T : ℕ → Prop) : bounded (charFn T) := by
  classical
  exact ⟨1, fun n => by by_cases h : T n <;> simp [charFn_eq, h]⟩

lemma charFinset_avg (s : ℝ) (S : Finset ℕ) :
    avg s (charFn (· ∈ S)) = ∑ a ∈ S, weight s a := by
  classical
  change (∑' n, weight s n * charFn (· ∈ S) n) = _
  rw [tsum_eq_sum (s := S) (fun n hn => by simp [charFn_eq, hn])]
  exact Finset.sum_congr rfl fun n hn => by simp [charFn_eq, hn]

/-- A random prime dilation takes the upward closure of an antichain into its strict upward closure. -/
lemma primitive_shift {s : ℝ} (hs : 1 < s) {P S : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hS : ∀ a ∈ S, 2 ≤ a) (hprimitive : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ a ∣ b) :
    ∃ v : ℕ → ℝ, bounded v ∧ (∀ n, v n = 0 ∨ v n = 1) ∧
      mass s P * ((∑ a ∈ S, weight s a) + avg s v) ≤ avg s (fun n => omegaP P n * v n) := by
  classical
  let U (n : ℕ) := ∃ a ∈ S, a ∣ n
  let V (n : ℕ) := U n ∧ n ∉ S
  let v := charFn V
  refine ⟨v, bounded_char _, (fun n => by by_cases h : V n <;> simp [v, charFn_eq, h]), ?_⟩
  have hu (n : ℕ) : charFn U n = charFn (· ∈ S) n + v n := by
    by_cases hn : n ∈ S
    · have hU : U n := ⟨n, hn, dvd_rfl⟩
      simp [v, V, charFn_eq, hn, hU]
    · by_cases hU : U n <;> simp [v, V, charFn_eq, hn, hU]
  have hshift {p : ℕ} (hp : p.Prime) (n : ℕ) : charFn U n ≤ v (p*n) := by
    by_cases hu : U n
    · obtain ⟨a, ha, had⟩ := hu
      have hab : a ∣ p*n := had.trans (Nat.dvd_mul_left n p)
      have hV : V (p*n) := by
        refine ⟨⟨a, ha, hab⟩, fun hs' => ?_⟩
        have hpn := hS _ hs'
        have hn : 0 < n := by
          by_contra! hn
          have : n = 0 := by omega
          simp [this] at hpn
        have hal := Nat.le_of_dvd hn had
        have hlt : n < p*n := by nlinarith [hp.two_le]
        exact hprimitive a ha (p*n) hs' (by omega) hab
      simp [v, charFn_eq, show U n from ⟨a, ha, had⟩, hV]
    · by_cases hv : V (p*n) <;> simp [v, charFn_eq, hu, hv]
  have hUavg : avg s (charFn U) = (∑ a ∈ S, weight s a) + avg s v := by
    calc
      _ = avg s (fun n => charFn (· ∈ S) n + v n) := congrArg (avg s) (funext hu)
      _ = _ := by rw [avg_add hs (bounded_char _) (bounded_char _), charFinset_avg]
  rw [← hUavg]
  have hm (p : ℕ) (hp : p ∈ P) :
      weight s p * avg s (charFn U) ≤ avg s (fun n => divIndicator p n * v n) := by
    rw [avg_dilate s (hP p hp).ne_zero]
    apply mul_le_mul_of_nonneg_left _ (zz0s s p)
    exact avg_mono hs (bounded_char _) ⟨1, fun n =>
      by by_cases h : V (p*n) <;> simp [v, charFn_eq, h]⟩ (hshift (hP p hp))
  simp only [mass, omegaP, Finset.sum_mul]
  rw [avg_sum hs P _ (fun p _ => bounded_mul (bounded_div p) (bounded_char _))]
  exact Finset.sum_le_sum hm

/-- The finite-prime Dirichlet-weight bound, uniform over primitive sets. -/
theorem primitive_dirichlet_bound {s K : ℝ} (hs : 1 < s) (hK : 0 < K) {P S : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hL : K^2 ≤ mass s P)
    (hS : ∀ a ∈ S, 2 ≤ a) (hprimitive : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ a ∣ b) :
    K * (∑ a ∈ S, weight s a) ≤ 2 * ∑' n, weight s n := by
  obtain ⟨v, hv, hv01, hshift⟩ := primitive_shift hs hP hS hprimitive
  let L := mass s P
  let w := omegaP P
  let Z := avg s (fun _ => 1)
  have hz : 0 ≤ Z := tsum_nonneg fun n => mul_nonneg (zz0s s n) (by norm_num)
  have hLpos : 0 < L := (sq_pos_of_pos hK).trans_le hL
  have B := bounded_omega P
  have Bc : bounded (fun n => w n - L) := by
    simpa only [sub_eq_add_neg] using bounded_add B (zz0t (-L))
  have Bsq : bounded (fun n => (w n - L)^2) := by
    simpa only [sq] using bounded_mul Bc Bc
  have Bv := bounded_mul (zz0t (K*L)) hv
  have Bt := bounded_mul (zz0t (K^2)) (zz0t 1)
  have hpt (n : ℕ) : K * (w n * v n) ≤ (K*L) * v n + (w n - L)^2 + K^2 * 1 := by
    obtain h | h := hv01 n
    · rw [h]
      nlinarith only [sq_nonneg (w n - L), sq_nonneg K]
    · rw [h]
      nlinarith only [sq_nonneg (w n - L - K/2), sq_nonneg K]
  have hmajor := avg_mono hs (bounded_mul (zz0t K) (bounded_mul B hv))
    (bounded_add (bounded_add Bv Bsq) Bt) hpt
  rw [avg_add hs (bounded_add Bv Bsq) Bt, avg_add hs Bv Bsq,
    zz24, zz24, zz24] at hmajor
  have hvar : avg s (fun n => (w n - L)^2) ≤ L * Z := variance_bound hs hP
  have hh := mul_le_mul_of_nonneg_left hshift hK.le
  have hsmall := mul_le_mul_of_nonneg_right hL hz
  have hfinal : L * (K * ∑ a ∈ S, weight s a) ≤ L * (2*Z) := by
    change K * (L * ((∑ a ∈ S, weight s a) + avg s v)) ≤ K * avg s (fun n => w n * v n) at hh
    change K * avg s (fun n => w n * v n) ≤ K*L*avg s v + avg s (fun n => (w n-L)^2) + K^2*Z at hmajor
    change K^2 * Z ≤ L * Z at hsmall
    linarith only [hh, hmajor, hvar, hsmall]
  have h := (mul_le_mul_iff_right₀ hLpos).mp hfinal
  simpa [Z, avg] using h

end
end Behrend

namespace Behrend

/-- Up to the cutoff, moving from reciprocal to Dirichlet weights costs a factor of e. -/
theorem reciprocal_le_dirichlet {a M : ℕ} (ha : 0 < a) (haM : a ≤ M) (hM : 1 < M) :
    (a : ℝ)⁻¹ ≤ Real.exp 1 * weight (1 + 1 / Real.log (M : ℝ)) a := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hM' : 1 < (M : ℝ) := by exact_mod_cast hM
  have hlog := Real.log_pos hM'
  have hr : (a : ℝ)^(1 / Real.log (M : ℝ)) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos ha']
    apply Real.exp_le_exp.mpr
    rw [mul_one_div, div_le_one hlog]
    exact Real.log_le_log ha' (by exact_mod_cast haM)
  have hfactor : (a : ℝ)^(1 / Real.log (M : ℝ)) * weight (1 + 1 / Real.log (M : ℝ)) a
      = (a : ℝ)⁻¹ := by
    unfold weight
    rw [← Real.rpow_add ha']
    rw [show (1 / Real.log (M : ℝ) + - (1 + 1 / Real.log (M : ℝ))) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [← hfactor]
  exact mul_le_mul_of_nonneg_right hr (zz0s _ _)

end Behrend

namespace Behrend
open Filter Finset
open scoped Topology

private lemma finite_primes (L : ℝ) : ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) ∧ L < mass 1 P := by
  have exists_large : ∃ T : Finset Nat.Primes, L < ∑ p ∈ T, (1 / p : ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  obtain ⟨T,hT⟩ := exists_large
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨T.map e, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := mem_map.mp hp
    exact q.property
  · simp only [mass, sum_map, weight, Real.rpow_neg_one]
    convert hT using 1
    apply sum_congr rfl
    intro p hp
    change ((p.val : ℝ)⁻¹) = 1 / (p : ℝ)
    rw [one_div]

private noncomputable def tilt (M : ℕ) : ℝ := 1 + 1 / Real.log M

private lemma tilt_lim : Tendsto tilt atTop (𝓝[>] 1) := by
  have hlog : Tendsto (fun M : ℕ => Real.log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun M : ℕ => 1 + 1 / Real.log (M:ℝ)) atTop (𝓝 1)
    simpa [one_div] using
      ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp hlog))
  · filter_upwards [eventually_ge_atTop 2] with M hM
    change 1 < 1 + 1 / Real.log (M:ℝ)
    have : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by omega)
    have := Real.log_pos this
    exact lt_add_of_pos_right _ (one_div_pos.mpr ‹0 < Real.log (M:ℝ)›)

private lemma mass_cont {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Continuous (fun s : ℝ => mass s P) := by
  apply continuous_finsetSum
  intro p hp
  exact (Real.continuous_const_rpow (show (p:ℝ) ≠ 0 by exact_mod_cast (hP p hp).ne_zero)).comp
    continuous_neg

private lemma zeta_lim : Tendsto
    (fun M => (tilt M-1)*(∑' n : ℕ, weight (tilt M) n)) atTop (𝓝 1) := by
  apply (tendsto_sub_mul_tsum_nat_rpow.comp tilt_lim).congr
  intro M
  simp only [Function.comp_apply, weight, Real.rpow_neg (Nat.cast_nonneg _), one_div]

/-- The Dirichlet estimate is uniform over all primitive sets. Choose a fixed finite
prime set of large reciprocal mass, then approach 1 along 1+1/log M. -/
theorem harmonic_endpoint :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ S : Finset ℕ, (∀ a ∈ S, 2 ≤ a ∧ a ≤ M) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ a ∣ b) →
      ∑ a ∈ S, (1:ℝ)/(a:ℝ) ≤ ε * Real.log M := by
  intro ε hε
  let K := 4 * Real.exp 1 / ε
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨P,hP,hm⟩ := finite_primes (K^2)
  have hmass := ((mass_cont hP).continuousAt.tendsto.comp
    (tendsto_nhds_of_tendsto_nhdsWithin tilt_lim)).eventually_const_lt hm
  have hzeta := zeta_lim.eventually_lt_const (show (1:ℝ)<2 by norm_num)
  have both := (hmass.and hzeta).and (eventually_ge_atTop (2:ℕ))
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp both
  refine ⟨M₀, ?_⟩
  intro M hM S hS hprim
  obtain ⟨⟨hmM,hzM⟩,hle⟩ := hM₀ M hM
  have hM2 : 1 < M := by omega
  have hlog := Real.log_pos (show 1 < (M:ℝ) by exact_mod_cast hM2)
  have ht : 1 < tilt M := by dsimp [tilt]; linarith [one_div_pos.mpr hlog]
  have bound := primitive_dirichlet_bound ht hK hP hmM.le (fun a ha => (hS a ha).1) hprim
  have hz : (∑' n : ℕ, weight (tilt M) n) ≤ 2 * Real.log M := by
    change (tilt M - 1) * _ < 2 at hzM
    rw [show tilt M-1 = 1 / Real.log M by dsimp [tilt]; ring, one_div_mul_eq_div,
      div_lt_iff₀ hlog] at hzM
    exact hzM.le
  calc
    ∑ a ∈ S, (1:ℝ)/(a:ℝ) ≤ ∑ a ∈ S, Real.exp 1 * weight (tilt M) a := by
      apply sum_le_sum
      intro a ha
      simpa only [tilt, one_div] using reciprocal_le_dirichlet (by have := (hS a ha).1; omega) (hS a ha).2 hM2
    _ = Real.exp 1 * ∑ a ∈ S, weight (tilt M) a := (mul_sum ..).symm
    _ ≤ ε * Real.log M := by
      apply (mul_le_mul_iff_right₀ hK).mp
      have he : ε*K = 4*Real.exp 1 := by dsimp [K]; field_simp
      calc
        K * (Real.exp 1 * ∑ a ∈ S, weight (tilt M) a) =
          Real.exp 1 * (K * ∑ a ∈ S, weight (tilt M) a) := by ring
        _ ≤ Real.exp 1 * (2*(2*Real.log M)) :=
          mul_le_mul_of_nonneg_left (bound.trans (by linarith)) (Real.exp_pos _).le
        _ = K * (ε * Real.log M) := by linear_combination -Real.log M * he

end Behrend

namespace OMA.KLL
open Erdos143 Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-- Distinct elements of a well-separated set are at distance at least `1`.
This and the following two floor-counting lemmas are from the R1 reduction by Need17Bread. -/
lemma zz1k {A : Set ℝ} (hA : WellSeparatedSet A)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : 1 ≤ |x - y| := by
  have h := hA.2.2.2 x hx y hy hxy 1 le_rfl
  simpa using h

/-- `Nat.floor` is injective on `A ∩ [1, x]` for any well-separated set `A`. -/
lemma zz0l {A : Set ℝ} (hA : WellSeparatedSet A) (x : ℝ) :
    Set.InjOn Nat.floor (A ∩ Set.Icc 1 x) := by
  intro a ha b hb hfl
  by_contra hab
  have hdist := zz1k hA ha.1 hb.1 hab
  have ha0 : 0 ≤ a := by linarith [ha.2.1]
  have hb0 : 0 ≤ b := by linarith [hb.2.1]
  have ha1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha0
  have ha2 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hb1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
  have hb2 : b < (⌊b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one b
  rw [hfl] at ha1 ha2
  have hlt : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- For a well-separated set `A`, `A ∩ [1, x]` is finite and has at most `⌊x⌋₊` elements. -/
lemma zz09 {A : Set ℝ} (hA : WellSeparatedSet A) (x : ℝ) :
    (A ∩ Set.Icc 1 x).Finite ∧ (A ∩ Set.Icc 1 x).ncard ≤ ⌊x⌋₊ := by
  have hmaps : Set.MapsTo Nat.floor (A ∩ Set.Icc 1 x) (Finset.Icc 1 ⌊x⌋₊ : Set ℕ) := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.le_floor (by simpa using ha.2.1), Nat.floor_mono ha.2.2⟩
  have hinj := zz0l hA x
  have hfin : (A ∩ Set.Icc 1 x).Finite :=
    Set.Finite.of_finite_image ((Finset.Icc 1 ⌊x⌋₊).finite_toSet.subset hmaps.image_subset) hinj
  have hle : (A ∩ Set.Icc 1 x).ncard ≤ ((Finset.Icc 1 ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard :=
    Set.ncard_le_ncard_of_injOn Nat.floor hmaps hinj (Finset.Icc 1 ⌊x⌋₊).finite_toSet
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hle
  exact ⟨hfin, by omega⟩

def cell (a : ℝ) : Set ℝ := Ioo (a - 1/2) (a + 1/2)

def multiples (a : ℝ) : Set ℝ := ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), cell (n * a)

def cover (F : Finset ℝ) : Set ℝ := ⋃ a ∈ F, multiples a

lemma zz1j {a b : ℝ} (h : 1 ≤ |a-b|) : Disjoint (cell a) (cell b) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨hl, hr⟩ := hz
  obtain ⟨hl', hr'⟩ := hz'
  exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith, by linarith⟩)

lemma measurable_cover (F : Finset ℝ) : MeasurableSet (cover F) := by
  exact F.finite_toSet.measurableSet_biUnion fun _ _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma cell_disjoint_cover {A : Set ℝ} (hA : WellSeparatedSet A)
    {F : Finset ℝ} (hF : ↑F ⊆ A) {b : ℝ} (hb : b ∈ A) (hbF : b ∉ F) :
    Disjoint (cell b) (cover F) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  simp only [cover, multiples, mem_iUnion] at hz'
  obtain ⟨a, ha, n, hn, hnz⟩ := hz'
  have hne : a ≠ b := fun h => hbF (h ▸ ha)
  exact (Set.disjoint_left.mp (zz1j (hA.2.2.2 a (hF ha) b hb hne n hn))) hnz hz

/-- Use the window ending at x+1 so every unit interval counted at x fits fully.
Only the chosen centers in F can escape the uncovered region. -/
theorem count_add_covered_le {A : Set ℝ} (hA : WellSeparatedSet A)
    {F : Finset ℝ} (hF : ↑F ⊆ A) {x : ℝ} (hx : 0 ≤ x) :
    ((A ∩ Icc 1 x).ncard : ℝ) + volume.real (Icc 0 (x+1) ∩ cover F) ≤
      x + 1 + F.card := by
  classical
  let hf := (zz09 hA x).1
  let S := hf.toFinset
  let B := S \ F
  have hmem {b : ℝ} (hb : b ∈ B) : b ∈ A ∩ Icc 1 x ∧ b ∉ F := by
    simpa [B, S] using hb
  have hd : PairwiseDisjoint (↑B) cell := by
    intro a ha b hb hab
    exact zz1j (zz1k hA (hmem ha).1.1 (hmem hb).1.1 hab)
  have hvol : volume.real (⋃ b ∈ B, cell b) = B.card := by
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
      (fun b _ => by simp [cell, Real.volume_Ioo])]
    simp [cell, Real.volume_real_Ioo]
    ring_nf
  let W := Icc 0 (x+1)
  have hsub : (⋃ b ∈ B, cell b) ⊆ W \ cover F := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
    have hm := hmem hb
    have hz' : b-1/2 < z ∧ z < b+1/2 := hzb
    exact ⟨⟨by linarith [hm.1.2.1], by linarith [hm.1.2.2]⟩,
      Set.disjoint_left.mp (cell_disjoint_cover hA hF hm.1.1 hm.2) hzb⟩
  have hw : volume W ≠ ⊤ := by simp [W, Real.volume_Icc]
  have hle := measureReal_mono (μ := volume) hsub (measure_ne_top_of_subset sdiff_subset hw)
  rw [hvol] at hle
  have hsum := measureReal_sdiff_add_inter (μ := volume) (s := W) (measurable_cover F) hw
  have hvW : volume.real W = x+1 := by simp [W, Real.volume_real_Icc_of_le (by linarith : 0 ≤ x+1)]
  rw [hvW] at hsum
  have hc : (S.card : ℝ) ≤ B.card + (F.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := S) (t := F))
  rw [Set.ncard_eq_toFinset_card _ hf]
  change (S.card : ℝ) + volume.real (W ∩ cover F) ≤ _
  linarith

def density (A : Set ℝ) (x : ℝ) : ℝ := (A ∩ Icc 1 x).ncard / x

def LargeCover (A : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset ℝ, ↑F ⊆ A ∧
    ∀ᶠ T : ℝ in atTop, (1-ε)*T ≤ volume.real (Icc 0 T ∩ cover F)

/-- Equation (2.4) under the paper's large-cover hypothesis. -/
theorem tendsto_density_of_largeCover {A : Set ℝ} (hA : WellSeparatedSet A)
    (h : LargeCover A) : Tendsto (density A) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF, T₀, hT⟩ := (show ∃ F : Finset ℝ, ↑F ⊆ A ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (1-ε/2)*T ≤ volume.real (Icc 0 T ∩ cover F) by
    simpa only [eventually_atTop] using h (ε/2) (half_pos hε))
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop ((F.card + ε/2)/(ε/2))] with x hx hx0 hlarge
  have hbig := (div_lt_iff₀ (half_pos hε)).mp hlarge
  have hbound := count_add_covered_le hA hF hx0.le
  have hmeasure := hT (x+1) (by linarith)
  rw [Real.dist_eq, sub_zero, density, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hx0.le)]
  apply (div_lt_iff₀ hx0).2
  nlinarith


/-- Positive integers having no prime factor at most a. This includes 1. -/
def Rough (a : ℝ) (m : ℕ) : Prop := 1 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → a < p

def roughMultiples (a : ℝ) : Set ℝ := ⋃ m : ℕ, ⋃ (_ : Rough a m), cell (m*a)

lemma zz0g (a : ℝ) : MeasurableSet (roughMultiples a) := by
  unfold roughMultiples cell
  measurability

lemma rough_subset (a : ℝ) : roughMultiples a ⊆ multiples a := by
  intro z hz
  obtain ⟨m, hm, h⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨m, hm.1, h⟩

/-- Write a/b = s/t in lowest terms. The small denominator cannot divide a rough
multiplier, ruling out the diagonal in §2.4. -/
lemma rough_ne_diagonal {a : ℝ} {m n s t : ℕ}
     (hst : s.Coprime t) (ht : 1 < t) (hta : (t : ℝ) ≤ a)
    (hm : Rough a m) : m*s ≠ n*t := by
  intro e
  have hd : t ∣ m*s := e ▸ dvd_mul_left t n
  have htm := hst.symm.dvd_of_dvd_mul_right hd
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have hpa := hm.2 p hp (hpt.trans htm)
  have hle : (p : ℝ) ≤ t := by exact_mod_cast Nat.le_of_dvd (by omega) hpt
  linarith

/-- No overlap in the small-bracket case. The condition t ≤ b says that
the common lattice of the two progressions has spacing at least one. -/
theorem zz1n {a b : ℝ} {s t : ℕ}
    (hab : b ≤ a) (hr : a*t = b*s) (hst : s.Coprime t) (ht : 1 < t)
    (htb : (t : ℝ) ≤ b) : Disjoint (roughMultiples a) (roughMultiples b) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨m, hm, hmz⟩ := mem_iUnion₂.mp hz
  obtain ⟨n, _, hnz⟩ := mem_iUnion₂.mp hz'
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hne := rough_ne_diagonal hst ht (htb.trans hab) hm (n := n)
  have he : (m*a-n*b)*t = ((m*s : ℕ) - ((n*t : ℕ) : ℝ))*b := by
    push_cast
    linear_combination (m : ℝ) * hr
  have hsep : 1 ≤ |m*a-n*b| := by
    apply (le_of_mul_le_mul_right _ ht0)
    have scale : |(m*a-n*b)*t| = |m*a-n*b| * t := by rw [abs_mul, abs_of_pos ht0]
    rw [one_mul, ← scale, he, abs_mul, abs_of_pos (ht0.trans_le htb)]
    have hunit : (1 : ℝ) ≤ |((m*s : ℕ) : ℝ) - ((n*t : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
        have h' : (m*s : ℕ) + 1 ≤ n*t := h
        exact_mod_cast (show (1 : ℤ) ≤ -(((m*s : ℕ) : ℤ) - (n*t : ℕ)) by omega)
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        exact_mod_cast (show (1 : ℤ) ≤ ((m*s : ℕ) : ℤ) - (n*t : ℕ) by omega)
    exact htb.trans (le_mul_of_one_le_left (ht0.trans_le htb).le hunit)
  exact Set.disjoint_left.mp (zz1j hsep) hmz hnz


def periodIndex (a : ℝ) : ℕ := primorial ⌊a⌋₊

def kappa (a : ℝ) : ℝ := (periodIndex a).totient / ((periodIndex a : ℝ)*a)

/-- Identify the periodic density with KLL's prime product. -/
theorem zz0c (a : ℝ) : kappa a =
    (1/a) * ∏ p ∈ Nat.primesLE ⌊a⌋₊, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors (periodIndex a))
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv, periodIndex, primeFactors_primorial] at h
  have hp : (primorial ⌊a⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primorial_ne_zero _)
  rw [kappa, periodIndex, h]
  simp [div_eq_mul_inv, hp, mul_comm, mul_left_comm, mul_assoc]

lemma zz0b {a : ℝ} (ha : 1 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    Rough a m ↔ (periodIndex a).Coprime m := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, hp, hpP, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hle := hp.dvd_primorial_iff.mp hpP
    exact (not_le.mpr (h.2 p hp hpm)) ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith)))
  · intro h
    refine ⟨hm, fun p hp hpm => ?_⟩
    by_contra! hle
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hp.dvd_primorial_iff.mpr (Nat.le_floor hle), hpm⟩) h

private lemma coprime_blocks (P k : ℕ) :
    ((Finset.Ico 1 (1+k*P)).filter (P.Coprime ·)).card = k*P.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Finset.Ico_union_Ico_eq_Ico
      (show 1 ≤ 1+k*P by omega) (Nat.le_add_right (1+k*P) P), Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih, Nat.filter_coprime_Ico_eq_totient,
      Nat.succ_mul]

/-- Exact volume after k complete periods of the rough-multiple event. -/
theorem rough_volume_blocks {a : ℝ} (ha : 1 ≤ a) (k : ℕ) :
    volume.real (Icc 0 ((k : ℝ)*((periodIndex a : ℝ)*a)+1/2) ∩ roughMultiples a)
      = k * ((periodIndex a).totient : ℝ) := by
  classical
  let N := k*periodIndex a
  let S := (Finset.Ico 1 (1+N)).filter ((periodIndex a).Coprime ·)
  have hmem {m : ℕ} : m ∈ S ↔ Rough a m ∧ m ≤ N := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hm, hN⟩, hc⟩
      exact ⟨(zz0b ha hm).mpr hc, by omega⟩
    · rintro ⟨hm, hN⟩
      exact ⟨⟨hm.1, by omega⟩, (zz0b ha hm.1).mp hm⟩
  rw [show (k : ℝ)*((periodIndex a : ℝ)*a) = N*a by simp [N, mul_assoc]]
  have heq : Icc 0 ((N : ℝ)*a+1/2) ∩ roughMultiples a =
      ⋃ m ∈ S, cell (m*a) := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨m, hm, hmx⟩ := mem_iUnion₂.mp hx'
      refine mem_iUnion₂.mpr ⟨m, hmem.mpr ⟨hm, ?_⟩, hmx⟩
      by_contra! h
      have hg : (N : ℝ)+1 ≤ m := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ a)
      have hl := hmx.1
      linarith [hx.2]
    · intro hx
      obtain ⟨m, hm, hmx⟩ := mem_iUnion₂.mp hx
      obtain ⟨hr, hle⟩ := hmem.mp hm
      have hlow : (1 : ℝ) ≤ m := by exact_mod_cast hr.1
      have hma := mul_le_mul_of_nonneg_right hlow (by linarith : 0 ≤ a)
      have hma' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by linarith : 0 ≤ a)
      exact ⟨⟨by linarith [hmx.1], by linarith [hmx.2]⟩, mem_iUnion₂.mpr ⟨m, hr, hmx⟩⟩
  have hd : PairwiseDisjoint (↑S) (fun m : ℕ => cell (m*a)) := by
    intro m _ n _ hne
    apply zz1j
    rcases lt_or_gt_of_ne hne with h | h
    · have hg : (m : ℝ)+1 ≤ n := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ a)
      exact le_abs_self (-(m*a-n*a)) |>.trans_eq (abs_neg _) |>.trans' (by linarith)
    · have hg : (n : ℝ)+1 ≤ m := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ a)
      exact (le_abs_self _).trans' (by linarith)
  rw [heq, measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
    (fun _ _ => by simp [cell, Real.volume_Ioo])]
  have hv (x : ℝ) : volume.real (cell x) = 1 := by simp [cell, Real.volume_real_Ioo]; ring_nf
  simp only [hv, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast coprime_blocks (periodIndex a) k

/-- The natural density of each rough-multiple event is the coprime fraction
of one period divided by its real spacing (KLL §2.3). -/
theorem zz1c {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun T : ℝ => volume.real (Icc 0 T ∩ roughMultiples a) / T)
      atTop (𝓝 (kappa a)) := by
  let P : ℝ := (periodIndex a : ℝ)*a
  let f : ℝ := (periodIndex a).totient
  have hp : 0 < P := mul_pos (Nat.cast_pos.mpr (primorial_pos _)) (by linarith)
  have hf : 0 ≤ f := Nat.cast_nonneg _
  let V (T : ℝ) := volume.real (Icc 0 T ∩ roughMultiples a)
  have monoV : Monotone V := by
    intro u v huv
    exact measureReal_mono (inter_subset_inter_left _ (Icc_subset_Icc_right huv))
      (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Icc]))
  have hblocks (k : ℕ) : V (k*P + 1/2) = k*f := rough_volume_blocks ha k
  change Tendsto (fun T : ℝ => V T / T) atTop (𝓝 (f/P))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_gt_atTop ((f + f/P + 1)/ε)] with T hT hbig
  let k := ⌊(T-1/2)/P⌋₊
  have hleft : (k : ℝ)*P ≤ T-1/2 :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith) hp.le))
  have hright : T-1/2 < ((k : ℝ)+1)*P :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have vlo := monoV (show (k : ℝ)*P+1/2 ≤ T by linarith)
  have vhi := monoV (show T ≤ ((k+1 : ℕ) : ℝ)*P+1/2 by push_cast; linarith)
  rw [hblocks] at vlo vhi
  push_cast at vhi
  have hratio : (f/P)*P = f := div_mul_cancel₀ _ hp.ne'
  have hfP : 0 ≤ f/P := div_nonneg hf hp.le
  have lo := mul_le_mul_of_nonneg_right hleft hfP
  have hi := mul_le_mul_of_nonneg_right hright.le hfP
  have heps := (div_lt_iff₀ hε).mp hbig
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ (by linarith : 0 < T)).mpr
    nlinarith only [hi, vlo, heps, hfP, hratio, congrArg (fun u : ℝ => (k : ℝ)*u) hratio]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ (by linarith : 0 < T)).mpr
    nlinarith only [lo, vhi, heps, hfP, hratio, congrArg (fun u : ℝ => (k : ℝ)*u) hratio]

section SecondMoment
variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A linearized form of the second moment bound, valid for every scalar c. -/
lemma union_measure_lower (F : Finset ι) (E : ι → Set X) (hE : ∀ i ∈ F, MeasurableSet (E i))
    (c : ℝ) :
    2*c * (∑ i ∈ F, μ.real (E i)) -
      c^2 * (∑ i ∈ F, ∑ j ∈ F, μ.real (E i ∩ E j)) ≤ μ.real (⋃ i ∈ F, E i) := by
  classical
  let U := ⋃ i ∈ F, E i
  let I (s : Set X) := s.indicator (1 : X → ℝ)
  let L (x : X) := ∑ i ∈ F, I (E i) x
  let Q (x : X) := ∑ i ∈ F, ∑ j ∈ F, I (E i ∩ E j) x
  have hi {s : Set X} (hs : MeasurableSet s) : Integrable (I s) μ :=
    (integrable_const 1).indicator hs
  have hL : Integrable L μ := integrable_finsetSum F fun i h => hi (hE i h)
  have hrow (i : ι) (h : i ∈ F) := integrable_finsetSum F fun j hj =>
    hi ((hE i h).inter (hE j hj))
  have hQ : Integrable Q μ := integrable_finsetSum F hrow
  have hU : MeasurableSet U := F.measurableSet_biUnion hE
  have hineq (x : X) : 2*c * L x - c^2 * Q x ≤ I U x := by
    have prodI (i j : ι) : I (E i ∩ E j) x = I (E i) x * I (E j) x := by
      by_cases h : x ∈ E i <;> by_cases h' : x ∈ E j <;> simp [I, h, h']
    have hsq : Q x = L x * L x := by
      simp only [Q, L, Finset.sum_mul, Finset.mul_sum, prodI]
      simp only [mul_comm]
    rw [hsq]
    by_cases hx : x ∈ U
    · simp only [I, indicator_of_mem hx, Pi.one_apply]
      nlinarith [sq_nonneg (1-c*L x)]
    · have hzero : L x = 0 := by
        apply Finset.sum_eq_zero
        intro i hiF
        have hxi : x ∉ E i := fun hx' => hx (mem_iUnion₂.mpr ⟨i, hiF, hx'⟩)
        simp [I, hxi]
      simp [hzero, I, hx]
  have h := integral_mono ((hL.const_mul (2*c)).sub (hQ.const_mul (c^2))) (hi hU) hineq
  change (∫ x, 2*c * L x - c^2 * Q x ∂μ) ≤ ∫ x, U.indicator 1 x ∂μ at h
  rw [integral_sub (hL.const_mul _) (hQ.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_one hU] at h
  have lint : ∫ x, L x ∂μ = ∑ i ∈ F, μ.real (E i) := by
    rw [show (∫ x, L x ∂μ) = _ from integral_finsetSum F fun i hiF => hi (hE i hiF)]
    exact Finset.sum_congr rfl fun i hiF => integral_indicator_one (hE i hiF)
  have qint : ∫ x, Q x ∂μ = ∑ i ∈ F, ∑ j ∈ F, μ.real (E i ∩ E j) := by
    rw [show (∫ x, Q x ∂μ) = _ from integral_finsetSum F hrow]
    apply Finset.sum_congr rfl
    intro i hiF
    rw [integral_finsetSum F fun j hj => hi ((hE i hiF).inter (hE j hj))]
    exact Finset.sum_congr rfl fun j hj => integral_indicator_one ((hE i hiF).inter (hE j hj))
  rwa [lint, qint] at h

/-- KLL's second moment inequality for a finite measure. -/
theorem secondMoment (F : Finset ι) (E : ι → Set X) (hE : ∀ i ∈ F, MeasurableSet (E i)) :
    (∑ i ∈ F, μ.real (E i))^2 / (∑ i ∈ F, ∑ j ∈ F, μ.real (E i ∩ E j)) ≤
      μ.real (⋃ i ∈ F, E i) := by
  let L := ∑ i ∈ F, μ.real (E i)
  let Q := ∑ i ∈ F, ∑ j ∈ F, μ.real (E i ∩ E j)
  change L^2 / Q ≤ _
  by_cases hQ : Q = 0
  · simp [hQ, measureReal_nonneg]
  have h := union_measure_lower μ F E hE (L/Q)
  change 2*(L/Q)*L - (L/Q)^2*Q ≤ _ at h
  convert h using 1
  field_simp
  ring

end SecondMoment

/-- The elementary error E₁ in KLL §2.6. Its constant is independent of F. -/
def logWeight (a : ℝ) : ℝ := 1 / (a * Real.log a)

theorem diagonal_error_le {A : Set ℝ} (hA : WellSeparatedSet A) {F : Finset ℝ}
    (hF : ↑F ⊆ A) (h2 : ∀ a ∈ F, 2 ≤ a) :
    (∑ a ∈ F, ∑ b ∈ F with b < a,
      logWeight a * logWeight b * (1/b + Real.log b / (a/b))) ≤
    (1 + (∑' n : ℕ, 1 / (n : ℝ)^2) / Real.log 2) * ∑ a ∈ F, logWeight a := by
  classical
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hfin (a : ℝ) : (A ∩ Icc 1 a).Finite := (zz09 hA a).1
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  apply (Finset.sum_le_sum (fun a (ha : a ∈ F) => ?_)).trans_eq (Finset.mul_sum ..).symm
  let B := F.filter (· < a)
  have hsub : (↑B : Set ℝ) ⊆ A ∩ Icc 1 a := by
    intro b hb
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hb
    exact ⟨hF h, (by linarith [h2 b h]), h'.le⟩
  have hc : (B.card : ℝ) ≤ a := by
    have h := Set.ncard_le_ncard hsub (hfin a)
    rw [Set.ncard_coe_finset] at h
    exact (Nat.cast_le.mpr (h.trans (zz09 hA a).2)).trans
      (Nat.floor_le (by linarith [h2 a ha]))
  have hsum : (∑ b ∈ B, (1 : ℝ) / (⌊b⌋₊ : ℝ)^2) ≤ ∑' n : ℕ, 1/(n : ℝ)^2 := by
    rw [← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)^2)
      (fun _ hu _ hv he => zz0l hA a (hsub hu) (hsub hv) he)]
    exact hs.sum_le_tsum _ fun _ _ => by positivity
  have hwa : 0 ≤ logWeight a := by
    exact one_div_nonneg.mpr (mul_nonneg (by linarith [h2 a ha]) (Real.log_nonneg (by linarith [h2 a ha])))
  have hstep (b : ℝ) (hb : b ∈ B) :
      logWeight a * logWeight b * (1/b + Real.log b / (a/b)) ≤
      logWeight a * ((1 / (⌊b⌋₊ : ℝ)^2) / Real.log 2 + 1/a) := by
    have hb2 := h2 b (Finset.mem_filter.mp hb).1
    have ha0 : 0 < a := by linarith [h2 a ha]
    have hb0 : 0 < b := by linarith
    have hl : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb2
    have hbfl := Nat.floor_le hb0.le
    have hb1 : 1 ≤ ⌊b⌋₊ := Nat.le_floor (by simpa using (show (1 : ℝ) ≤ b by linarith))
    have hfl : (0 : ℝ) < ⌊b⌋₊ := by exact_mod_cast (by omega : 0 < ⌊b⌋₊)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hwa
    have hid : logWeight b * (1/b + Real.log b / (a/b)) = 1/(b^2 * Real.log b) + 1/a := by
      unfold logWeight
      field_simp [ha0.ne', hb0.ne', (hlog.trans_le hl).ne']
    rw [hid, div_div]
    apply add_le_add_left
    apply one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hfl) hlog)
    gcongr
  change (∑ b ∈ B, _) ≤ _
  calc
    _ ≤ ∑ b ∈ B, logWeight a * ((1 / (⌊b⌋₊ : ℝ)^2) / Real.log 2 + 1/a) :=
      Finset.sum_le_sum hstep
    _ = logWeight a * ((∑ b ∈ B, (1 : ℝ)/(⌊b⌋₊ : ℝ)^2)/Real.log 2 + B.card/a) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
      simp [div_eq_mul_inv]
    _ ≤ logWeight a * ((∑' n : ℕ, 1/(n : ℝ)^2)/Real.log 2 + 1) := by
      apply mul_le_mul_of_nonneg_left _ hwa
      exact add_le_add (div_le_div_of_nonneg_right hsum hlog.le)
        ((div_le_one (by linarith [h2 a ha])).mpr hc)
    _ = _ := by ring

/-- A fixed real lattice gℕ contributes a vanishing fraction of log N on any
interval above 2g. This is the pruning estimate used in §2.5. -/
theorem scaled_grid_sparse {g : ℝ} (hg : 0 < g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (A : Set ℝ), WellSeparatedSet A → ∀ S : Finset ℝ,
    (↑S ⊆ A) → (∀ x ∈ S, 2*g ≤ x ∧ x ≤ N ∧ ∃ n : ℕ, x = g*n) →
    ∑ x ∈ S, 1/x ≤ ε*Real.log N := by
  classical
  let D := ⌈1/g⌉₊
  have hD : 0 < D := Nat.ceil_pos.mpr (one_div_pos.mpr hg)
  obtain ⟨N₀, hN₀⟩ := Behrend.harmonic_endpoint (ε*g/2) (by positivity)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop D] with N hn hd
  intro A hA S hS hx
  let f (x : ℝ) := ⌊x/g⌋₊
  have hf {x : ℝ} (h : x ∈ S) : g*(f x : ℝ) = x := by
    obtain ⟨n, e⟩ := (hx x h).2.2
    simp [f, e, hg.ne']
  have hinj : InjOn f ↑S := fun x hx y hy h =>
    (hf hx).symm.trans ((congrArg (fun n : ℕ => g*n) h).trans (hf hy))
  have hr : ∀ n ∈ S.image f, 2 ≤ n ∧ n ≤ D*N := by
    intro n hn
    obtain ⟨x, h, rfl⟩ := Finset.mem_image.mp hn
    have h1 : (2 : ℝ) ≤ f x := by
      apply (le_of_mul_le_mul_left _ hg)
      rw [hf h, mul_comm g]; exact (hx x h).1
    have h2 : (f x : ℝ) ≤ (D : ℝ)*N := by
      calc
        _ = x / g := (eq_div_iff hg.ne').mpr ((mul_comm _ _).trans (hf h))
        _ ≤ (N : ℝ)/g := div_le_div_of_nonneg_right (hx x h).2.1 hg.le
        _ = (1/g)*N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hprim : ∀ n ∈ S.image f, ∀ m ∈ S.image f, n ≠ m → ¬ n ∣ m := by
    intro n hn m hm hne hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hk1 : 1 ≤ k := by
      have := (hr m hm).1
      by_contra! h
      interval_cases k
      simp_all
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hm
    have hy' : (f y : ℝ) = (f x : ℝ)*k := by exact_mod_cast hk
    have s := hA.2.2.2 x (hS hxS) y (hS hyS) (fun e => hne (congrArg f e)) k hk1
    have hzero : k*x-y = 0 := by
      rw [← hf hxS, ← hf hyS, hy']; ring
    norm_num [hzero] at s
  have hb := hN₀ (D*N) (hn.trans (Nat.le_mul_of_pos_left N hD)) (S.image f) hr hprim
  rw [Finset.sum_image hinj] at hb
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (hD.trans_le hd)
  have hlog : Real.log ((D*N : ℕ) : ℝ) ≤ 2*Real.log N := by
    rw [Nat.cast_mul, Real.log_mul hD'.ne' hN'.ne']
    linarith [Real.log_le_log hD' (Nat.cast_le.mpr hd)]
  calc
    _ = (∑ x ∈ S, 1/(f x : ℝ))/g := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x h => by rw [div_div, mul_comm, hf h]
    _ ≤ ((ε*g/2)*(2*Real.log N))/g := div_le_div_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) hg.le
    _ = _ := by field_simp

/-- A fixed finite union of lattices can be discarded at arbitrary logarithmic
cost, even when they overlap. -/
theorem finite_grids_sparse (G : Finset ℝ) (hg : ∀ g ∈ G, 0 < g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (A : Set ℝ), WellSeparatedSet A → ∀ S : Finset ℝ,
    (↑S ⊆ A) → (∀ x ∈ S, x ≤ N ∧ (∀ g ∈ G, 2*g ≤ x) ∧
      ∃ g ∈ G, ∃ n : ℕ, x = g*n) → ∑ x ∈ S, 1/x ≤ ε*Real.log N := by
  classical
  induction G using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    intro A _ S _ hx
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x h => by simpa using (hx x h).2.2
    simp [he, mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N))]
  | insert g G _ ih =>
    have hgp := hg g (Finset.mem_insert_self ..)
    filter_upwards [scaled_grid_sparse hgp (half_pos hε),
      ih (fun x h => hg x (Finset.mem_insert_of_mem h)) (half_pos hε)] with N hOne hRest
    intro A hA S hS hx
    let p (x : ℝ) := ∃ n : ℕ, x = g*n
    have h1 := hOne A hA (S.filter p) (fun x h => hS (Finset.mem_filter.mp h).1)
      (fun x h => ⟨(hx x (Finset.mem_filter.mp h).1).2.1 g (Finset.mem_insert_self ..),
        (hx x (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩)
    have h2 := hRest A hA (S.filter fun x => ¬p x) (fun x h => hS (Finset.mem_filter.mp h).1)
      (fun x h => by
        obtain ⟨hxS, hn⟩ := Finset.mem_filter.mp h
        obtain ⟨hle, hlo, g', hg', n, he⟩ := hx x hxS
        refine ⟨hle, fun t ht => hlo t (Finset.mem_insert_of_mem ht), g', ?_, n, he⟩
        exact (Finset.mem_insert.mp hg').resolve_left (fun e => hn ⟨n, e ▸ he⟩))
    rw [← Finset.sum_filter_add_sum_filter_not S p]
    linarith

private def countingFinset (A : Set ℝ) (hA : WellSeparatedSet A) (t : ℝ) : Finset ℝ :=
  (zz09 hA t).1.toFinset

private lemma mem_prefix {A : Set ℝ} {hA : WellSeparatedSet A} {t a : ℝ} :
    a ∈ countingFinset A hA t ↔ a ∈ A ∩ Icc 1 t := Set.Finite.mem_toFinset _

private lemma prefix_card (A : Set ℝ) (hA : WellSeparatedSet A) (t : ℝ) :
    (countingFinset A hA t).card = (A ∩ Icc 1 t).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

/-- When d is an eventual lower bound for the density, each sufficiently late
geometric layer (q^j,q^(j+1)] carries reciprocal mass at least d/2. -/
theorem geometric_layer {A : Set ℝ} (hA : WellSeparatedSet A) {d : ℝ}
    (hl : ∀ᶠ x : ℝ in atTop, d ≤ density A x) {q : ℕ} (hq : 1 < q) (hdq : 2 ≤ d*q) :
    ∀ᶠ j : ℕ in atTop, ∃ S : Finset ℝ, (∀ a ∈ S, a ∈ A ∧ (q : ℝ)^j < a ∧ a ≤ (q : ℝ)^(j+1)) ∧
      d/2 ≤ ∑ a ∈ S, 1/a := by
  classical
  have hg : (1 : ℝ) < q := by exact_mod_cast hq
  have ht : Tendsto (fun j : ℕ => (q : ℝ)^(j+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hg).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually hl] with j hj
  let x := (q : ℝ)^j
  let y := (q : ℝ)^(j+1)
  let S := countingFinset A hA y \ countingFinset A hA x
  have hx : 0 < x := pow_pos (by positivity) _
  have hy : y = x*q := pow_succ _ _
  have hy0 : 0 < y := by rw [hy]; positivity
  have hxy : x ≤ y := by rw [hy]; nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hg.le)]
  have hsub : countingFinset A hA x ⊆ countingFinset A hA y := fun a h =>
    mem_prefix.mpr ⟨(mem_prefix.mp h).1, (mem_prefix.mp h).2.1, (mem_prefix.mp h).2.2.trans hxy⟩
  have hmem (a : ℝ) (h : a ∈ S) : a ∈ A ∧ x < a ∧ a ≤ y := by
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hA', h1, h2'⟩ := mem_prefix.mp hh
    exact ⟨hA', lt_of_not_ge fun hle => hn (mem_prefix.mpr ⟨hA', h1, hle⟩), h2'⟩
  refine ⟨S, hmem, ?_⟩
  have hc : (S.card : ℝ) + (countingFinset A hA x).card = (countingFinset A hA y).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  rw [prefix_card, prefix_card] at hc
  have hcount := (le_div_iff₀ hy0).mp hj
  have hupper : ((A ∩ Icc 1 x).ncard : ℝ) ≤ x :=
    (Nat.cast_le.mpr (zz09 hA x).2).trans (Nat.floor_le hx.le)
  calc
    d/2 ≤ S.card/y := by
      apply (le_div_iff₀ hy0).mpr
      change d*y ≤ _ at hcount
      nlinarith only [hcount, hupper, hc, hy, mul_le_mul_of_nonneg_right hdq hx.le,
        congrArg (fun u : ℝ => d*u) hy]
    _ = ∑ _a ∈ S, (1/y) := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum fun a ha => one_div_le_one_div_of_le
      (lt_trans zero_lt_one (hA.1 (hmem a ha).1)) (hmem a ha).2.2

/-- Group k consecutive disjoint geometric layers into one block (q^k,q^(2k)]. -/
theorem geometric_block {A : Set ℝ} (hA : WellSeparatedSet A) {d : ℝ}
    (hl : ∀ᶠ x : ℝ in atTop, d ≤ density A x) {q : ℕ} (hq : 1 < q) (hdq : 2 ≤ d*q) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℝ, (∀ a ∈ S, a ∈ A ∧ (q : ℝ)^k < a ∧ a ≤ (q : ℝ)^(2*k)) ∧
      k*(d/2) ≤ ∑ a ∈ S, 1/a := by
  classical
  obtain ⟨j₀, hj⟩ := eventually_atTop.mp (geometric_layer hA hl hq hdq)
  filter_upwards [eventually_ge_atTop j₀] with k hk
  let J := Finset.Ico k (2*k)
  have hJ {j : ℕ} (h : j ∈ J) := Finset.mem_Ico.mp h
  choose S hmem hmass using fun j : J => hj j (hk.trans (hJ j.2).1)
  let U := Finset.univ.biUnion S
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  refine ⟨U, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨haA, hl', hu⟩ := hmem j a h
    exact ⟨haA, (pow_le_pow_right₀ hq' (hJ j.2).1).trans_lt hl',
      hu.trans (pow_le_pow_right₀ hq' (hJ j.2).2)⟩
  · have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) S := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro a hi hj'
      have hn : i.val ≠ j.val := fun e => hij (Subtype.ext e)
      rcases lt_or_gt_of_ne hn with h | h
      · exact (not_lt_of_ge ((hmem i a hi).2.2.trans (pow_le_pow_right₀ hq' h))) (hmem j a hj').2.1
      · exact (not_lt_of_ge ((hmem j a hj').2.2.trans (pow_le_pow_right₀ hq' h))) (hmem i a hi).2.1
    rw [Finset.sum_biUnion hd]
    calc
      _ = ∑ _i : J, d/2 := by simp [J, Nat.card_Ico, show 2*k-k = k by omega]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hmass i

/-- KLL §2.5: discard any fixed finite family of scaled integer grids and
retain a positive amount of reciprocal mass per logarithmic scale. -/
theorem fresh_block {A : Set ℝ} (hA : WellSeparatedSet A) {d : ℝ} (hd : 0 < d)
    (hl : ∀ᶠ x : ℝ in atTop, d ≤ density A x) {q : ℕ} (hq : 1 < q) (hdq : 2 ≤ d*q)
    (G : Finset ℝ) (hG : ∀ g ∈ G, 0 < g) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℝ, (∀ a ∈ S, a ∈ A ∧ (q : ℝ)^k < a ∧
      a ≤ (q : ℝ)^(2*k) ∧ ∀ g ∈ G, ∀ n : ℕ, a ≠ g*n) ∧
      k*(d/4) ≤ ∑ a ∈ S, 1/a := by
  classical
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog := Real.log_pos hq'
  have ht : Tendsto (fun k : ℕ => q^(2*k)) atTop atTop := by
    apply (tendsto_pow_atTop_atTop_of_one_lt hq).comp
    exact tendsto_atTop_mono (fun k => by omega : ∀ k : ℕ, k ≤ 2*k) tendsto_id
  let pred (a : ℝ) := ∃ g ∈ G, ∃ n : ℕ, a = g*n
  have hcut : ∀ᶠ k : ℕ in atTop, ∀ g ∈ G, 2*g ≤ (q : ℝ)^k := by
    apply (eventually_all_finset G).mpr
    intro g _
    exact (tendsto_pow_atTop_atTop_of_one_lt hq').eventually_ge_atTop _
  filter_upwards [geometric_block hA hl hq hdq, hcut,
    ht.eventually (finite_grids_sparse G hG (ε := d/(8*Real.log q)) (by positivity))]
    with k hb hcut' hsp
  obtain ⟨S, hS, hm⟩ := hb
  refine ⟨S.filter (fun a => ¬pred a), ?_, ?_⟩
  · intro a ha
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp ha
    obtain ⟨haA, hlow, hup⟩ := hS a hs
    exact ⟨haA, hlow, hup, fun g hg n he => hn ⟨g, hg, n, he⟩⟩
  · have hp := hsp A hA (S.filter pred) (fun a h => (hS a (Finset.mem_filter.mp h).1).1)
      (fun a h => by
        obtain ⟨hs, hg⟩ := Finset.mem_filter.mp h
        obtain ⟨_, hlo, hup⟩ := hS a hs
        exact ⟨by exact_mod_cast hup, fun g h => (hcut' g h).trans hlo.le, hg⟩)
    rw [Nat.cast_pow, Real.log_pow] at hp
    push_cast at hp
    rw [← Finset.sum_filter_add_sum_filter_not S pred] at hm
    have he : d/(8*Real.log q) * (2*k*Real.log q) = k*(d/4) := by field_simp; ring
    linarith

/-- Avoid the small-bracket exceptions for *all* previously selected elements.
For a rational ratio a/b=s/t, the bracket is t/b. A bound for that bracket
puts a on one of finitely many fixed grids (b/t)ℕ. -/
theorem fresh_separated_block {A : Set ℝ} (hA : WellSeparatedSet A) {d : ℝ} (hd : 0 < d)
    (hl : ∀ᶠ x : ℝ in atTop, d ≤ density A x) {q : ℕ} (hq : 1 < q) (hdq : 2 ≤ d*q)
    (old : Finset ℝ) (hold : ↑old ⊆ A) (bound : ℝ → ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℝ, (∀ a ∈ S, a ∈ A ∧ (q : ℝ)^k < a ∧
      a ≤ (q : ℝ)^(2*k) ∧ ∀ b ∈ old, ∀ s t : ℕ, 0 < t →
        a*t = b*s → bound b < t/b) ∧ k*(d/4) ≤ ∑ a ∈ S, 1/a := by
  classical
  let G := old.biUnion fun b => (Finset.Icc 1 ⌈bound b * b⌉₊).image (fun t : ℕ => b/t)
  have hpos : ∀ g ∈ G, 0 < g := by
    intro g hg
    obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact div_pos (lt_trans zero_lt_one (hA.1 (hold hb)))
      (Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1)
  filter_upwards [fresh_block hA hd hl hq hdq G hpos] with k hk
  obtain ⟨S, hS, hmass⟩ := hk
  refine ⟨S, ?_, hmass⟩
  intro a ha
  obtain ⟨h, hl', hu, hskip⟩ := hS a ha
  refine ⟨h, hl', hu, ?_⟩
  intro b hb s t ht he
  by_contra! hsmall
  have hb0 : 0 < b := lt_trans zero_lt_one (hA.1 (hold hb))
  have ht' : t ≤ ⌈bound b * b⌉₊ := Nat.cast_le.mp
    (((div_le_iff₀ hb0).mp hsmall).trans (Nat.le_ceil _))
  have hg : b/t ∈ G := Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr
    ⟨t, Finset.mem_Icc.mpr ⟨ht, ht'⟩, rfl⟩⟩
  apply hskip (b/t) hg s
  field_simp [Nat.cast_ne_zero.mpr ht.ne']
  linarith

/-- On each geometric layer, Chebyshev's upper bound for θ controls the
sum of (log p)/p by a constant independent of the layer. -/
private theorem prime_log_sum {q : ℕ} (hq : 1 < q) (k : ℕ) :
    (∑ p ∈ Nat.primesLE (q^k), Real.log p / p) ≤ k * ((q : ℝ)*Real.log 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let N := q^k
    have hn : 0 < N := pow_pos (by omega) _
    have hnr : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
    have hsub : Nat.primesLE N ⊆ Nat.primesLE (q^(k+1)) := Nat.primesLE_mono
      (Nat.pow_le_pow_right (by omega) (by omega))
    let P := Nat.primesLE (q^(k+1)) \ Nat.primesLE N
    have htail : (∑ p ∈ P, Real.log p / p) ≤ q * Real.log 4 := by
      calc
        _ ≤ ∑ p ∈ P, Real.log p / N := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hm, hnot⟩ := Finset.mem_sdiff.mp hp
          have hpr := Nat.prime_of_mem_primesLE hm
          have hlt : N < p := lt_of_not_ge fun hh => hnot (Nat.mem_primesLE.mpr ⟨hh, hpr⟩)
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hpr.one_le))
            hnr (Nat.cast_le.mpr hlt.le)
        _ ≤ (∑ p ∈ Nat.primesLE (q^(k+1)), Real.log p) / N := by
          rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hnr.le
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
        _ ≤ _ := by
          rw [← Chebyshev.theta_eq_sum_primesLE_log, div_le_iff₀ hnr]
          have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (q^(k+1)))
          exact h.trans_eq (by simp only [N, pow_succ, Nat.cast_mul, Nat.cast_pow]; ring)
    rw [← Finset.sum_sdiff hsub]
    push_cast
    change _ ≤ _ at ih
    dsimp [P, N] at htail
    linarith

private theorem tilted_product_le_zeta {s : ℝ} (hs : 1 < s) (N : ℕ) :
    (∏ p ∈ Nat.primesLE N, (1-Behrend.weight s p)⁻¹) ≤ ∑' n : ℕ, Behrend.weight s n := by
  let f : ℕ →* ℝ := ⟨⟨Behrend.weight s, by simp [Behrend.weight]⟩, Behrend.weight_mul s⟩
  have hf : Summable f := Behrend.weight_summable hs
  change (∏ p ∈ (N+1).primesBelow, (1-f p)⁻¹) ≤ ∑' n, f n
  rw [EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hf]
  exact (hf.comp_injective (Subtype.val_injective (p := fun n => n ∈ (N+1).smoothNumbers))).tsum_le_tsum_of_inj
    Subtype.val Subtype.val_injective (fun n _ => Behrend.zz0s s n) (fun _ => le_rfl) hf

/-- Compare the local Euler factor at 1 to its value at 1+u. -/
private theorem factor_tilt {p : ℕ} (hp : p.Prime) {u : ℝ} (hu : 0 < u) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2*u*(Real.log p / p)) *
      (1-Behrend.weight (1+u) p)⁻¹ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  let v := u*Real.log p
  have hv : 0 ≤ v := mul_nonneg hu.le (Real.log_pos hp').le
  have hw : Behrend.weight (1+u) p = (p : ℝ)⁻¹ * Real.exp (-v) := by
    rw [Behrend.weight, show -(1+u) = -1 + -u by ring, Real.rpow_add hp0, Real.rpow_neg_one,
      Real.rpow_def_of_pos hp0]
    congr 2
    dsimp [v]
    ring
  have hi : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  have hi' : 0 < 1-Behrend.weight (1+u) p := by
    rw [hw]
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
    nlinarith [mul_le_mul_of_nonneg_left h (inv_pos.mpr hp0).le]
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hi hi', one_mul, hw]
  have h₁ := Real.add_one_le_exp (-v)
  have h₂ := Real.add_one_le_exp (2*v/p)
  have hhalf : (p : ℝ)⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
  have harg : 2*u*(Real.log p / p) = 2*v/p := by dsimp [v]; ring
  rw [harg]
  have halfBound := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hv (inv_pos.mpr hp0).le)
  have hle := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hp0).le
  have hhi := mul_le_mul_of_nonneg_right h₂ hi.le
  simp only [div_eq_mul_inv] at hhi ⊢
  nlinarith only [halfBound, hle, hhi]

/-- A Mertens lower bound at geometric cutoffs; the constant may depend on q.
This suffices for the first moment of the selected blocks. -/
theorem sieve_product_lower {q : ℕ} (hq : 1 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c ≤ k * ∏ p ∈ Nat.primesLE (q^k), (1-(p : ℝ)⁻¹) := by
  let H := Real.exp (2*q*Real.log 4/Real.log q)
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog := Real.log_pos hq'
  have hH : 0 < H := Real.exp_pos _
  refine ⟨1/(H*2*Real.log q), by positivity, ?_⟩
  have hζ := Behrend.zeta_lim.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually hζ, eventually_ge_atTop (1 : ℕ)] with k hz hk
  let N := q^k
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlogN : Real.log N = k*Real.log q := by simp [N, Real.log_pow]
  have hlogNpos : 0 < Real.log N := hlogN ▸ mul_pos hk' hlog
  let u := 1 / Real.log N
  have hu : 0 < u := one_div_pos.mpr hlogNpos
  let P := Nat.primesLE N
  have hweights : (∏ p ∈ P, (1-(p : ℝ)⁻¹)⁻¹) ≤ H * ∑' n, Behrend.weight (1+u) n := by
    calc
      _ ≤ ∏ p ∈ P, (Real.exp (2*u*(Real.log p / p)) * (1-Behrend.weight (1+u) p)⁻¹) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀
            (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp : (1:ℝ) < p)).le)
        · exact fun p hp => factor_tilt (Nat.prime_of_mem_primesLE hp) hu
      _ = Real.exp (2*u*(∑ p ∈ P, Real.log p / p)) *
          ∏ p ∈ P, (1-Behrend.weight (1+u) p)⁻¹ := by
        rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
      _ ≤ H * _ := by
        have hh : Real.exp (2*u*(∑ p ∈ P, Real.log p / p)) ≤ H := by
          apply Real.exp_le_exp.mpr
          calc
            _ ≤ 2*u*(k*((q:ℝ)*Real.log 4)) :=
              mul_le_mul_of_nonneg_left (prime_log_sum hq k) (by positivity)
            _ = _ := by dsimp [u]; rw [hlogN]; field_simp
        apply le_trans (mul_le_mul_of_nonneg_left (tilted_product_le_zeta (by linarith : 1 < 1+u) N)
          (Real.exp_pos _).le)
        exact mul_le_mul_of_nonneg_right hh (tsum_nonneg (Behrend.zz0s _))
  have hz' : u*(∑' n, Behrend.weight (1+u) n) < 2 := by
    simpa only [Behrend.tilt, add_sub_cancel_left, u, N] using hz
  have hzupper : (∑' n, Behrend.weight (1+u) n) ≤ 2*Real.log N := by
    dsimp [u] at hz'
    rw [one_div_mul_eq_div, div_lt_iff₀ hlogNpos] at hz'
    exact hz'.le
  let prod := ∏ p ∈ P, (1-(p : ℝ)⁻¹)
  have hprod : 0 < prod := Finset.prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
    (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp : (1 : ℝ) < p))
  have hbound : prod⁻¹ ≤ H*(2*(k*Real.log q)) := by
    rw [← hlogN, show prod⁻¹ = ∏ p ∈ P, (1-(p : ℝ)⁻¹)⁻¹ by simp [prod]]
    exact hweights.trans (mul_le_mul_of_nonneg_left hzupper hH.le)
  change 1/(H*2*Real.log q) ≤ k*prod
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right hbound hprod.le
  rw [inv_mul_cancel₀ hprod.ne'] at hh
  linarith only [show H*(2*(k*Real.log q))*prod = k*prod*(H*2*Real.log q) by ring, hh]

/-- Bounding a harmonic sum by the partial Euler product gives the upper
bound for the density of rough multiples, with constant one. -/
theorem zz0j {a : ℝ} (ha : 1 < a) : kappa a ≤ logWeight a := by
  classical
  let N := ⌊a⌋₊
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ)⁻¹, by simp⟩, fun m n => by simp [mul_comm]⟩
  have hsmall {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hsmall (N+1)).2
  let I := Finset.Icc 1 N
  let e : I ↪ (N+1).smoothNumbers :=
    ⟨fun n => ⟨n.val, Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp n.2).1
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp n.2).2)⟩, fun i j h => Subtype.ext (congrArg (fun x : (N+1).smoothNumbers => x.val) h)⟩
  have hfin := hh.summable.sum_le_tsum (Finset.univ.map e) (fun n _ => by
    change 0 ≤ ((n.val : ℝ)⁻¹); positivity)
  rw [hh.tsum_eq, Finset.sum_map] at hfin
  have hl : Real.log a ≤ ∏ p ∈ Nat.primesLE N, (1-(p : ℝ)⁻¹)⁻¹ := by
    apply (log_le_harmonic_floor _ (zero_lt_one.trans ha).le).trans
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    change ∑ n ∈ I, (n : ℝ)⁻¹ ≤ _
    rw [← Finset.sum_attach]
    exact hfin
  let prod := ∏ p ∈ Nat.primesLE N, (1-(p : ℝ)⁻¹)
  have hprod : 0 < prod := Finset.prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
    (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp : (1 : ℝ) < p))
  have hle : prod ≤ 1/Real.log a := by
    apply (le_div_iff₀ (Real.log_pos ha)).mpr
    have h := mul_le_mul_of_nonneg_right hl hprod.le
    rw [show (∏ p ∈ Nat.primesLE N, (1-(p:ℝ)⁻¹)⁻¹) = prod⁻¹ by simp [prod],
      inv_mul_cancel₀ hprod.ne', mul_comm] at h
    exact h
  rw [zz0c, logWeight, ← one_div_mul_one_div]
  exact mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr (zero_lt_one.trans ha).le)

/-- Uniform positive lower first-moment mass on a late block carrying the
reciprocal mass supplied by the construction. -/
theorem block_mass_lower {q : ℕ} (hq : 1 < q) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℝ,
      (∀ a ∈ S, 1 ≤ a ∧ a ≤ (q : ℝ)^(2*k)) →
      k*(d/4) ≤ ∑ a ∈ S, 1/a → c ≤ ∑ a ∈ S, kappa a := by
  obtain ⟨c, hc, hk⟩ := sieve_product_lower hq
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega : ∀ k : ℕ, k ≤ 2*k) tendsto_id
  refine ⟨c*d/8, by positivity, ?_⟩
  filter_upwards [ht.eventually hk] with k h
  intro S hs hm
  let N := q^(2*k)
  let p := ∏ i ∈ Nat.primesLE N, (1-(i : ℝ)⁻¹)
  have hp : 0 ≤ p := Finset.prod_nonneg fun i hi => sub_nonneg.mpr (inv_lt_one_of_one_lt₀
    (by exact_mod_cast Nat.one_lt_of_mem_primesLE hi : (1 : ℝ) < i)).le
  have hk' : c ≤ (2*(k : ℝ))*p := by exact_mod_cast h
  calc
    _ ≤ (k*(d/4))*p := by nlinarith only [mul_le_mul_of_nonneg_right hk' hd.le]
    _ ≤ (∑ a ∈ S, 1/a)*p := mul_le_mul_of_nonneg_right hm hp
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a ha
      rw [zz0c]
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (by linarith [(hs a ha).1]))
      have hN : ⌊a⌋₊ ≤ N := Nat.floor_le_of_le (by exact_mod_cast (hs a ha).2)
      exact Finset.prod_le_prod_of_subset_of_le_one (Nat.primesLE_mono hN)
        (fun i hi => sub_nonneg.mpr (inv_lt_one_of_one_lt₀
          (by exact_mod_cast Nat.one_lt_of_mem_primesLE hi : (1 : ℝ) < i)).le)
        fun i _ _ => sub_le_self _ (by positivity)

private lemma reciprocal_sum_le {A : Set ℝ} (hA : WellSeparatedSet A) {S : Finset ℝ}
    {N : ℕ} (hS : (↑S : Set ℝ) ⊆ A ∩ Icc 1 N) :
    (∑ a ∈ S, 1/a) ≤ 1 + Real.log N := by
  classical
  calc
    _ ≤ ∑ a ∈ S, (⌊a⌋₊ : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro a ha
      have h1 := (hS ha).2.1
      have hpos : 0 < ⌊a⌋₊ := Nat.floor_pos.mpr h1
      rw [← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (Nat.floor_le (by linarith))
    _ = ∑ n ∈ S.image Nat.floor, (n : ℝ)⁻¹ := (Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹)
      (fun _ hu _ hv he => zz0l hA N (hS hu) (hS hv) he)).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro n hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.floor_pos.mpr (hS ha).2.1, Nat.floor_le_of_le (hS ha).2.2⟩
    _ ≤ _ := by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log N

theorem block_logWeight_upper {q : ℕ} (hq : 1 < q) {A : Set ℝ} (hA : WellSeparatedSet A)
    {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hS : ∀ a ∈ S, a ∈ A ∧ (q : ℝ)^k < a ∧ a ≤ (q : ℝ)^(2*k)) :
    (∑ a ∈ S, logWeight a) ≤ 2 + 1/Real.log q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have logq := Real.log_pos hq'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hsum := reciprocal_sum_le (N := q^(2*k)) hA (S := S) (fun a ha =>
    ⟨(hS a ha).1, (hA.1 (hS a ha).1).le, by exact_mod_cast (hS a ha).2.2⟩)
  rw [Nat.cast_pow, Real.log_pow] at hsum
  push_cast at hsum
  calc
    _ ≤ ∑ a ∈ S, (1/a)/(k*Real.log q) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' : 1 < a := hA.1 (hS a ha).1
      rw [logWeight, ← div_div]
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hk0 logq)
      simpa only [Real.log_pow] using Real.log_le_log (pow_pos (zero_lt_one.trans hq') _)
        (hS a ha).2.1.le
    _ = (∑ a ∈ S, 1/a)/(k*Real.log q) := (Finset.sum_div ..).symm
    _ ≤ _ := by
      apply (div_le_iff₀ (mul_pos hk0 logq)).mpr
      have he : (2 + 1/Real.log q)*(k*Real.log q) = 2*k*Real.log q+k := by field_simp
      rw [he]
      linarith

theorem block_mass_upper {q : ℕ} (hq : 1 < q) {A : Set ℝ} (hA : WellSeparatedSet A)
    {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ}
    (hS : ∀ a ∈ S, a ∈ A ∧ (q : ℝ)^k < a ∧ a ≤ (q : ℝ)^(2*k)) :
    (∑ a ∈ S, kappa a) ≤ 2 + 1/Real.log q := by
  exact (Finset.sum_le_sum fun a ha => zz0j (hA.1 (hS a ha).1)).trans
    (block_logWeight_upper hq hA hk hS)

/-- KLL's block construction with any prescribed number of blocks. The list is
in descending order of scale. Choosing bound b = 10^b gives §2.5(b). -/
theorem select_blocks {A : Set ℝ} (hA : WellSeparatedSet A) {d : ℝ} (hd : 0 < d)
    (hl : ∀ᶠ x : ℝ in atTop, d ≤ density A x) {q : ℕ} (hq : 1 < q) (hdq : 2 ≤ d*q)
    (bound : ℝ → ℝ) (k₀ J : ℕ) :
    ∃ L : List (ℕ × Finset ℝ), L.length = J ∧
      (∀ u ∈ L, k₀ ≤ u.1 ∧
        (∀ a ∈ u.2, a ∈ A ∧ (q : ℝ)^u.1 < a ∧ a ≤ (q : ℝ)^(2*u.1)) ∧
        u.1*(d/4) ≤ ∑ a ∈ u.2, 1/a) ∧
      L.Pairwise (fun u v => 2*v.1 < u.1 ∧ ∀ (a : ℝ), a ∈ u.2 → ∀ (b : ℝ), b ∈ v.2 →
        ∀ s t : ℕ, 0 < t → a*t = b*s → bound b < t/b) := by
  classical
  induction J with
  | zero => exact ⟨[], by simp⟩
  | succ J ih =>
    obtain ⟨L, hlen, hblocks, hp⟩ := ih
    let prev := L.toFinset.biUnion Prod.snd
    have hprev : ↑prev ⊆ A := by
      intro b hb
      obtain ⟨v, hv, hvb⟩ := Finset.mem_biUnion.mp hb
      exact ((hblocks v (List.mem_toFinset.mp hv)).2.1 b hvb).1
    have hsize : ∀ᶠ k : ℕ in atTop, ∀ v ∈ L.toFinset, 2*v.1 < k :=
      (eventually_all_finset _).mpr fun v _ => eventually_gt_atTop _
    obtain ⟨k, ⟨S, hS, hm⟩, hk, hlarge⟩ :=
      ((fresh_separated_block hA hd hl hq hdq prev hprev bound).and
        ((eventually_ge_atTop k₀).and hsize)).exists
    refine ⟨(k,S)::L, by simp [hlen], ?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨hk, fun a ha => ⟨(hS a ha).1, (hS a ha).2.1, (hS a ha).2.2.1⟩, hm⟩
      · exact hblocks u hu
    · intro v hv
      exact ⟨hlarge v (List.mem_toFinset.mpr hv), fun a ha b hb =>
        (hS a ha).2.2.2 b (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, hb⟩)⟩

/-- Each block has first-moment mass bounded above and below, uniformly in the
number of blocks. All cross-block pairs with a rational ratio have large bracket. -/
theorem weighted_blocks {A : Set ℝ} (hA : WellSeparatedSet A) {d : ℝ} (hd : 0 < d)
    (hl : ∀ᶠ x : ℝ in atTop, d ≤ density A x) {q : ℕ} (hq : 1 < q) (hdq : 2 ≤ d*q)
    (bound : ℝ → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, ∃ L : List (ℕ × Finset ℝ), L.length = J ∧
      (∀ u ∈ L, 1 ≤ u.1 ∧
        (∀ a ∈ u.2, a ∈ A ∧ (q : ℝ)^u.1 < a ∧ a ≤ (q : ℝ)^(2*u.1)) ∧
        c ≤ ∑ a ∈ u.2, kappa a ∧ (∑ a ∈ u.2, kappa a) ≤ 2 + 1/Real.log q) ∧
      L.Pairwise (fun u v => 2*v.1 < u.1 ∧ ∀ (a : ℝ), a ∈ u.2 → ∀ (b : ℝ), b ∈ v.2 →
        ∀ s t : ℕ, 0 < t → a*t = b*s → bound b < t/b) := by
  obtain ⟨c, hc, hmass⟩ := block_mass_lower hq hd
  obtain ⟨k₀, hk⟩ := eventually_atTop.mp (hmass.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨c, hc, fun J => ?_⟩
  obtain ⟨L, hn, hL, hp⟩ := select_blocks hA hd hl hq hdq bound k₀ J
  refine ⟨L, hn, ?_, hp⟩
  intro u hu
  obtain ⟨hu₀, hb, hr⟩ := hL u hu
  obtain ⟨hm, hk1⟩ := hk u.1 hu₀
  exact ⟨hk1, hb, hm u.2 (fun a h => ⟨(hA.1 (hb a h).1).le, (hb a h).2.2⟩) hr,
    block_mass_upper hq hA hk1 hb⟩

/-- For a fixed putative counterexample construct a finite selection of rough-multiple
events whose first and second moments give the required coverage. -/
def LargeMoment : Prop :=
  ∀ (A : Set ℝ), WellSeparatedSet A → ∀ d : ℝ, 0 < d →
    (∀ᶠ x : ℝ in atTop, d ≤ density A x) → ∀ ε : ℝ, 0 < ε →
    ∃ F : Finset ℝ, ↑F ⊆ A ∧ ∀ᶠ T : ℝ in atTop,
      let μ := volume.restrict (Icc 0 T)
      (1-ε)*T ≤ (∑ a ∈ F, μ.real (roughMultiples a))^2 /
        (∑ a ∈ F, ∑ b ∈ F, μ.real (roughMultiples a ∩ roughMultiples b))

def windowMass (T : ℝ) (s : Set ℝ) : ℝ := volume.real (Icc 0 T ∩ s) / T

def firstMoment (F : Finset ℝ) (T : ℝ) : ℝ := ∑ a ∈ F, windowMass T (roughMultiples a)

def offDiagonal (F : Finset ℝ) (T : ℝ) : ℝ :=
  ∑ a ∈ F, ∑ b ∈ F.erase a, windowMass T (roughMultiples a ∩ roughMultiples b)

theorem tendsto_firstMoment {F : Finset ℝ} (hF : ∀ a ∈ F, 1 ≤ a) :
    Tendsto (firstMoment F) atTop (𝓝 (∑ a ∈ F, kappa a)) := by
  unfold firstMoment
  simpa only [Finset.sum_apply, windowMass] using
    tendsto_finsetSum F (fun a ha => zz1c (hF a ha))

/-- KLL §2.6, equation (CS). The coefficient C is fixed before requesting
arbitrarily large total weight. The estimates concern ordered distinct pairs. -/
def PairSelection : Prop :=
  ∀ (A : Set ℝ), WellSeparatedSet A → ∀ d : ℝ, 0 < d →
    (∀ᶠ x : ℝ in atTop, d ≤ density A x) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, ∃ F : Finset ℝ, ↑F ⊆ A ∧
      K < ∑ a ∈ F, kappa a ∧ ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
        offDiagonal F T ≤ (1+η)*(∑ a ∈ F, kappa a)^2 + C*(∑ a ∈ F, kappa a)

/-- The geometric and mass hypotheses available for KLL's average overlap estimate. -/
def AdmissibleBlocks (A : Set ℝ) (q : ℕ) (c : ℝ) (L : List (ℕ × Finset ℝ)) : Prop :=
  (∀ u ∈ L, 1 ≤ u.1 ∧ (∀ a ∈ u.2, a ∈ A ∧ (q : ℝ)^u.1 < a ∧ a ≤ (q : ℝ)^(2*u.1)) ∧
    c ≤ ∑ a ∈ u.2, kappa a ∧ (∑ a ∈ u.2, kappa a) ≤ 2 + 1/Real.log q) ∧
  L.Pairwise (fun u v => 2*v.1 < u.1 ∧ ∀ (a : ℝ), a ∈ u.2 → ∀ (b : ℝ), b ∈ v.2 →
    ∀ s t : ℕ, 0 < t → a*t = b*s → (10 : ℝ)^b < t/b)

def blockUnion (L : List (ℕ × Finset ℝ)) : Finset ℝ := L.toFinset.biUnion Prod.snd

private lemma head_disjoint {A : Set ℝ} {q : ℕ} (hq : 1 < q) {c : ℝ}
    {u : ℕ × Finset ℝ} {L : List (ℕ × Finset ℝ)} (h : AdmissibleBlocks A q c (u::L)) :
    Disjoint u.2 (blockUnion L) := by
  have hpair := (List.pairwise_cons.mp h.2).1
  have hu := h.1 u List.mem_cons_self
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp hb
  have hscale := (hpair v (List.mem_toFinset.mp hv)).1
  have hv' := (h.1 v (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv))).2.1 a hav
  exact (not_lt_of_ge (hv'.2.2.trans (pow_le_pow_right₀
    (by exact_mod_cast hq.le : (1 : ℝ) ≤ q) hscale.le))) (hu.2.1 a ha).2.1

theorem union_mass {A : Set ℝ} {q : ℕ} (hq : 1 < q) {c : ℝ} {L : List (ℕ × Finset ℝ)}
    (h : AdmissibleBlocks A q c L) :
    (↑(blockUnion L) : Set ℝ) ⊆ A ∧ L.length*c ≤ ∑ a ∈ blockUnion L, kappa a := by
  classical
  have hm {u : ℕ × Finset ℝ} (hu : u ∈ L) := (h.1 u hu).2.1
  constructor
  · intro a ha
    obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp ha
    exact (hm (List.mem_toFinset.mp hu) a hau).1
  · clear hm
    induction L with
    | nil => simp [blockUnion]
    | cons u L ih =>
      obtain ⟨_, htail⟩ := List.pairwise_cons.mp h.2
      have hL : AdmissibleBlocks A q c L :=
        ⟨fun v hv => h.1 v (List.mem_cons_of_mem _ hv), htail⟩
      have hu := h.1 u List.mem_cons_self
      have hd := head_disjoint hq h
      have he : blockUnion (u::L) = u.2 ∪ blockUnion L := by simp [blockUnion]
      rw [he, Finset.sum_union hd, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
      linarith only [ih hL, hu.2.2.1]

private lemma comparable_blocks {X : Type*} {r : X → X → Prop} {L : List X} (hl : L.Pairwise r)
    {u v : X} (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) : r u v ∨ r v u := by
  induction L with
  | nil => simp at hu
  | cons w L ih =>
    obtain ⟨hw, hp⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hu with rfl | h
    · exact Or.inl (hw v ((List.mem_cons.mp hv).resolve_left (Ne.symm hne)))
    · rcases List.mem_cons.mp hv with rfl | h'
      · exact Or.inr (hw u h)
      · exact ih hp h h'

def smallBracket (a b : ℝ) : Prop := ∃ s t : ℕ, 0 < t ∧ a*t = b*s ∧ (t : ℝ)/b ≤ (10 : ℝ)^b

private noncomputable instance (a b : ℝ) : Decidable (smallBracket a b) := Classical.propDecidable _

/-- In a selected family, a small-bracket pair belongs to the same block. -/
theorem same_block {A : Set ℝ} {q : ℕ} (hq : 1 < q) {c : ℝ} {L : List (ℕ × Finset ℝ)}
    (h : AdmissibleBlocks A q c L) {u v : ℕ × Finset ℝ} (hu : u ∈ L) (hv : v ∈ L)
    {a b : ℝ} (ha : a ∈ u.2) (hb : b ∈ v.2) (hab : b < a) (hsmall : smallBracket a b) :
    u = v := by
  by_contra hne
  rcases comparable_blocks h.2 hu hv hne with hcross | hreverse
  · obtain ⟨s, t, ht, he, hle⟩ := hsmall
    exact (not_lt_of_ge hle) (hcross.2 a ha b hb s t ht he)
  · have h1 := ((h.1 u hu).2.1 a ha).2.2
    have h2 := ((h.1 v hv).2.1 b hb).2.1
    exact (not_lt_of_ge ((h1.trans (pow_le_pow_right₀ (by exact_mod_cast hq.le : (1 : ℝ) ≤ q)
      hreverse.1.le)).trans h2.le)) hab

/-- E₂ in §2.6 is bounded by a constant times the total first-moment mass. -/
theorem same_block_pair_weight {A : Set ℝ} (hA : WellSeparatedSet A) {q : ℕ}
    (hq : 1 < q) {c : ℝ} {L : List (ℕ × Finset ℝ)} (h : AdmissibleBlocks A q c L) :
    (∑ a ∈ blockUnion L, ∑ b ∈ blockUnion L,
      if b < a ∧ smallBracket a b then kappa a * kappa b else 0) ≤
    (2+1/Real.log q) * ∑ a ∈ blockUnion L, kappa a := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp ha
  have hu' := List.mem_toFinset.mp hu
  let F := blockUnion L
  have hin : F.filter (fun b => b < a ∧ smallBracket a b) ⊆ u.2 := by
    intro b hb
    obtain ⟨hbf, hba, hs⟩ := Finset.mem_filter.mp hb
    obtain ⟨v, hv, hbv⟩ := Finset.mem_biUnion.mp hbf
    exact (same_block hq h hu' (List.mem_toFinset.mp hv) hau hbv hba hs).symm ▸ hbv
  have hpos (x : ℝ) (hx : x ∈ A) : 0 ≤ kappa x :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (zero_lt_one.trans (hA.1 hx)).le)
  rw [← Finset.sum_filter, ← Finset.mul_sum, mul_comm (2+1/Real.log q)]
  apply mul_le_mul_of_nonneg_left _ (hpos a (((h.1 u hu').2.1 a hau).1))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hin (fun b hb _ =>
    hpos b (((h.1 u hu').2.1 b hb).1))).trans (h.1 u hu').2.2.2

private lemma union_sum_le {A : Set ℝ} {q : ℕ} (hq : 1 < q) {c Γ : ℝ}
    {L : List (ℕ × Finset ℝ)} (h : AdmissibleBlocks A q c L) (f : ℝ → ℝ)
    (hf : ∀ u ∈ L, ∑ a ∈ u.2, f a ≤ Γ) :
    (∑ a ∈ blockUnion L, f a) ≤ L.length*Γ := by
  classical
  induction L with
  | nil => simp [blockUnion]
  | cons u L ih =>
    have hL : AdmissibleBlocks A q c L :=
      ⟨fun v hv => h.1 v (List.mem_cons_of_mem _ hv), (List.pairwise_cons.mp h.2).2⟩
    have hd := head_disjoint hq h
    have he : blockUnion (u::L) = u.2 ∪ blockUnion L := by simp [blockUnion]
    rw [he, Finset.sum_union hd, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
    linarith only [ih hL (fun v hv => hf v (List.mem_cons_of_mem _ hv)), hf u List.mem_cons_self]

def regularError (F : Finset ℝ) : ℝ :=
  ∑ a ∈ F, ∑ b ∈ F with b < a, logWeight a * logWeight b *
    (1/b + Real.log b / (a/b))

def bracketError (F : Finset ℝ) : ℝ :=
  ∑ a ∈ F, ∑ b ∈ F, if b < a ∧ smallBracket a b then kappa a * kappa b else 0

private def errorConstant (q : ℕ) : ℝ :=
  (1 + (∑' n : ℕ, 1/(n:ℝ)^2)/Real.log 2)*(2+1/Real.log q) + (2+1/Real.log q)^2

theorem elementary_errors_le {A : Set ℝ} (hA : WellSeparatedSet A) {q : ℕ} (hq : 1 < q)
    {c : ℝ} {L : List (ℕ × Finset ℝ)} (h : AdmissibleBlocks A q c L) :
    regularError (blockUnion L) + bracketError (blockUnion L) ≤ L.length * errorConstant q := by
  let U := 2+1/Real.log q
  let Z := 1+(∑' n : ℕ, 1/(n:ℝ)^2)/Real.log 2
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hU : 0 ≤ U := by dsimp [U]; positivity [Real.log_pos hq']
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hk := union_sum_le hq h kappa (fun u hu => (h.1 u hu).2.2.2)
  have hl := union_sum_le hq h logWeight (fun u hu =>
    block_logWeight_upper hq hA (h.1 u hu).1 (h.1 u hu).2.1)
  have h2 (a : ℝ) (ha : a ∈ blockUnion L) : 2 ≤ a := by
    obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨h1, hmem, _⟩ := h.1 u (List.mem_toFinset.mp hu)
    have hx := pow_le_pow_right₀ hq'.le h1
    rw [pow_one] at hx
    exact (show (2 : ℝ) ≤ q by exact_mod_cast hq).trans (hx.trans (hmem a hau).2.1.le)
  have h₁ := diagonal_error_le hA (union_mass hq h).1 h2
  have h₂ := same_block_pair_weight hA hq h
  change regularError (blockUnion L) ≤ Z*(∑ a ∈ blockUnion L, logWeight a) at h₁
  change bracketError (blockUnion L) ≤ U*(∑ a ∈ blockUnion L, kappa a) at h₂
  change _ ≤ L.length*(Z*U+U^2)
  calc
    _ ≤ Z*(L.length*U) + U*(L.length*U) := add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left hl hZ)) (h₂.trans (mul_le_mul_of_nonneg_left hk hU))
    _ = _ := by ring

/-- The remaining correlation bound on already constructed blocks. The constant
is independent of the number and location of the blocks. -/
def BlockCorrelation : Prop :=
  ∀ (A : Set ℝ), WellSeparatedSet A → ∀ (q : ℕ), 1 < q → ∀ c : ℝ, 0 < c →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : List (ℕ × Finset ℝ), AdmissibleBlocks A q c L →
      ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
        offDiagonal (blockUnion L) T ≤
          (1+η)*(∑ a ∈ blockUnion L, kappa a)^2 + C*(∑ a ∈ blockUnion L, kappa a)

/-- L(s/t;z) for s/t positive in lowest terms. -/
def primeTail (s t : ℕ) (z : ℝ) : ℝ := 
  ∑ p ∈ (s*t).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), 1/(p : ℝ)

/-- The ordered pairs counted in the dyadic specialization of KLL Proposition 2.15. -/
def exceptionalPair (x : ℝ) (i r : ℕ) (a b : ℝ) : Prop :=
  ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s.Coprime t ∧ a*t = b*s ∧
    (max s t : ℝ) ≤ x^3 ∧ (2:ℝ)^r < t/b ∧ (t : ℝ)/b ≤ 2*(2:ℝ)^r ∧
    1 < primeTail s t ((2:ℝ)^i)

def exceptionalMass (S : Finset ℝ) (x : ℝ) (i r : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ S, ∑ b ∈ S, if exceptionalPair x i r a b then 1/(a*b) else 0

/-- The part of Proposition 2.15 used in §2.6. -/
def ExceptionalPairEstimate : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Set ℝ), WellSeparatedSet A → ∀ x : ℝ, 3 ≤ x →
    ∀ S : Finset ℝ, (↑S ⊆ A ∩ Icc 1 x) → ∀ i r : ℕ, r ≤ i →
    exceptionalMass S x i r ≤ D * ((2:ℝ)^r * Real.exp (-(2:ℝ)^i)) * (Real.log x)^2

def dyadicError (S : Finset ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ r ∈ Finset.range (i+1),
    ((i+1 : ℝ)/(r+1)) * (exceptionalMass S x i r / (Real.log x)^2)

/-- The dyadic errors from Proposition 2.15 have a bounded sum, independent
of both the block size and the number of dyadic bands. -/
theorem dyadicError_le {S : Finset ℝ} {x D : ℝ} (hx : 1 < x) (hD : 0 ≤ D)
    (h : ∀ i r : ℕ, r ≤ i → exceptionalMass S x i r ≤
      D*((2:ℝ)^r * Real.exp (-(2:ℝ)^i))*(Real.log x)^2) (n : ℕ) :
    dyadicError S x n ≤ 48*D := by
  have hlog := sq_pos_of_pos (Real.log_pos hx)
  have row (i : ℕ) : (∑ r ∈ Finset.range (i+1), ((i+1 : ℝ)/(r+1)) *
      (exceptionalMass S x i r / (Real.log x)^2)) ≤ 24*D*(1/2:ℝ)^i := by
    let z : ℝ := 2^i
    have hz : 0 < z := pow_pos (by norm_num) _
    have hiz : (i : ℝ)+1 ≤ z := by
      dsimp [z]
      exact_mod_cast (show i+1 ≤ 2^i from i.lt_two_pow_self)
    have hterm (r : ℕ) (hr : r ∈ Finset.range (i+1)) :
        ((i+1 : ℝ)/(r+1))*(exceptionalMass S x i r/(Real.log x)^2) ≤
          ((i : ℝ)+1)*(D*(z*Real.exp (-z))) := by
      have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hrat : ((i : ℝ)+1)/(r+1) ≤ i+1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
      apply le_trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog).mpr (h i r hri)) (by positivity))
      apply mul_le_mul hrat _ (by positivity) (by positivity)
      gcongr
      exact pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hri
    have hpow := Real.pow_div_factorial_le_exp z hz.le 4
    norm_num at hpow
    have hdec : z^4 * Real.exp (-z) ≤ 24 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hinv : (1/2 : ℝ)^i = 1/z := by simp [z]
    calc
      _ ≤ ∑ _r ∈ Finset.range (i+1), ((i : ℝ)+1)*(D*(z*Real.exp (-z))) :=
        Finset.sum_le_sum hterm
      _ = D * (((i:ℝ)+1)^2 * z * Real.exp (-z)) := by simp; ring
      _ ≤ D*(z^3*Real.exp (-z)) := by
        apply mul_le_mul_of_nonneg_left _ hD
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        calc
          _ ≤ z^2*z := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [hinv, mul_one_div, le_div_iff₀ hz]
        nlinarith only [mul_le_mul_of_nonneg_left hdec hD]
  calc
    _ ≤ ∑ i ∈ Finset.range n, 24*D*(1/2:ℝ)^i := Finset.sum_le_sum (fun i _ => row i)
    _ ≤ 24*D* (∑' i : ℕ, (1/2 : ℝ)^i) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)).sum_le_tsum _
          (fun _ _ => by positivity)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)]; ring

/-- The bilinear overlap inequality of §2.6 with its three error terms. Each finite
family needs only finitely many nonempty exceptional dyadic bands. -/
def BilinearOverlapEstimate : Prop :=
  ∀ (A : Set ℝ), WellSeparatedSet A → ∀ (q : ℕ), 1 < q → ∀ c : ℝ, 0 < c →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : List (ℕ × Finset ℝ), AdmissibleBlocks A q c L →
      ∃ n : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
        offDiagonal (blockUnion L) T ≤ (1+η)*(∑ a ∈ blockUnion L, kappa a)^2 +
        C*(regularError (blockUnion L) + bracketError (blockUnion L) + (L.map (fun u => dyadicError u.2 ((q : ℝ)^(2*u.1)) n)).sum)

theorem blockCorrelation_of_estimates (hp : ExceptionalPairEstimate) (hb : BilinearOverlapEstimate) :
    BlockCorrelation := by
  obtain ⟨D, hD, estimate⟩ := hp
  intro A hA q hq c hc
  obtain ⟨C, hC, hL⟩ := hb A hA q hq c hc
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hE : 0 ≤ errorConstant q := by unfold errorConstant; positivity [Real.log_pos hq']
  refine ⟨C*(errorConstant q+48*D)/c, by positivity, ?_⟩
  intro L h η hη
  obtain ⟨n, hn⟩ := hL L h
  have hblock (u : ℕ × Finset ℝ) (hu : u ∈ L) :
      dyadicError u.2 ((q : ℝ)^(2*u.1)) n ≤ 48*D := by
    obtain ⟨hk, hmem, _⟩ := h.1 u hu
    have hx : 3 ≤ (q : ℝ)^(2*u.1) := by
      have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
      calc
        3 ≤ (2:ℝ)^2 := by norm_num
        _ ≤ (q:ℝ)^2 := by gcongr
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    exact dyadicError_le (by linarith) hD (estimate A hA _ hx _ (fun a ha =>
      ⟨(hmem a ha).1, (hA.1 (hmem a ha).1).le, (hmem a ha).2.2⟩)) n
  have hsum : (L.map (fun u => dyadicError u.2 ((q : ℝ)^(2*u.1)) n)).sum ≤ L.length*(48*D) := by
    clear hn h
    induction L with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
      linarith only [hblock u List.mem_cons_self, ih (fun v hv => hblock v (List.mem_cons_of_mem _ hv))]
  have hmass := (union_mass hq h).2
  have herr : C*(regularError (blockUnion L) + bracketError (blockUnion L) + (L.map (fun u => dyadicError u.2 ((q : ℝ)^(2*u.1)) n)).sum) ≤
      C*(errorConstant q+48*D)/c * (∑ a ∈ blockUnion L, kappa a) := by
    calc
      _ ≤ C*(errorConstant q+48*D)*L.length := by nlinarith only [mul_le_mul_of_nonneg_left hsum hC, mul_le_mul_of_nonneg_left (elementary_errors_le hA hq h) hC]
      _ = C*(errorConstant q+48*D)/c * (L.length*c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  filter_upwards [hn η hη] with T ht
  exact ht.trans (add_le_add_right herr _)

theorem zz1y (h : BlockCorrelation) : PairSelection := by
  intro A hA d hd hl
  obtain ⟨q, hq⟩ := exists_nat_gt (max 2 (2/d))
  have hq' : 1 < q := by exact_mod_cast (show (1 : ℝ) < q by linarith [le_max_left 2 (2/d)])
  have hqd : 2 ≤ d*q := by
    have hx := (div_lt_iff₀ hd).mp ((le_max_right 2 (2/d)).trans_lt hq)
    linarith
  obtain ⟨c, hc, pick⟩ := weighted_blocks hA hd hl hq' hqd (fun b => (10 : ℝ)^b)
  obtain ⟨C, hC, corr⟩ := h A hA q hq' c hc
  refine ⟨C, hC, fun K => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (K/c)
  obtain ⟨L, hlen, hb, hp⟩ := pick J
  have hblocks : AdmissibleBlocks A q c L := ⟨hb, hp⟩
  obtain ⟨hsub, hmass⟩ := union_mass hq' hblocks
  rw [hlen] at hmass
  exact ⟨blockUnion L, hsub, ((div_lt_iff₀ hc).mp hJ).trans_le hmass, corr L hblocks⟩

theorem largeMoment_of_pairSelection (h : PairSelection) : LargeMoment := by
  intro A hA d hd hl ε hε
  obtain ⟨C, hC, pick⟩ := h A hA d hd hl
  obtain ⟨F, hF, hK, hpair⟩ := pick (2*(C+1)/ε)
  let w := ∑ a ∈ F, kappa a
  have hw : 0 < w := (div_pos (by linarith) hε).trans hK
  let B := (1+ε/2)*w^2 + C*w
  have hB : 0 < B := by dsimp [B]; positivity
  have hlim := tendsto_firstMoment (F := F) fun a ha => (hA.1 (hF ha)).le
  have hratio : Tendsto (fun T => (firstMoment F T)^2 / (firstMoment F T + B)) atTop
      (𝓝 (w^2/(w+B))) := (hlim.pow 2).div (hlim.add_const B) (by positivity)
  have hstrict : 1-ε < w^2/(w+B) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have hk' := (div_lt_iff₀ hε).mp hK
    change 2*(C+1) < w*ε at hk'
    have hx : (1+C)*w < ε/2*w^2 := by nlinarith only [mul_lt_mul_of_pos_right hk' hw]
    have hy : (1+C)*w + (1+ε/2)*w^2 ≤ (1+ε)*w^2 := by nlinarith only [hx]
    have hz : w+B ≤ (1+ε)*w^2 := by dsimp [B]; nlinarith only [hy]
    by_cases he : 1 ≤ ε
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
          (show 0 ≤ w+B by positivity), sq_pos_of_pos hw]
    · have hz' := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 1-ε)
      nlinarith only [hz', mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hw)]
  refine ⟨F, hF, ?_⟩
  filter_upwards [hratio.eventually_const_lt hstrict, hpair (ε/2) (half_pos hε),
    hlim.eventually_const_lt hw, eventually_gt_atTop (0 : ℝ)] with T hr ho hm ht
  let μ := volume.restrict (Icc 0 T)
  let M := firstMoment F T
  let O := offDiagonal F T
  have hO : 0 ≤ O := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg measureReal_nonneg ht.le
  have hQ : 0 < M+O := add_pos_of_pos_of_nonneg hm hO
  have hmono : M^2 / (M+B) ≤ M^2/(M+O) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hQ (add_le_add_right ho M)
  have hmu (s : Set ℝ) (hs : MeasurableSet s) : μ.real s = windowMass T s * T := by
    rw [windowMass, div_mul_cancel₀ _ ht.ne', inter_comm, measureReal_restrict_apply hs]
  have hfirst : (∑ a ∈ F, μ.real (roughMultiples a)) = M*T := by
    simp only [hmu _ (zz0g _), M, firstMoment, Finset.sum_mul]
  have hsecond : (∑ a ∈ F, ∑ b ∈ F, μ.real (roughMultiples a ∩ roughMultiples b)) =
      (M+O)*T := by
    rw [add_mul]
    simp only [M, O, firstMoment, offDiagonal, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.add_sum_erase F _ ha]
    simp only [inter_self, hmu _ (zz0g _), hmu _ ((zz0g _).inter (zz0g _))]
  change (1-ε)*T ≤ _ / _
  rw [hfirst, hsecond]
  calc
    _ ≤ (M^2/(M+O))*T := mul_le_mul_of_nonneg_right (hr.le.trans hmono) ht.le
    _ = _ := by field_simp

theorem largeCover_of_remaining (h : LargeMoment) {A : Set ℝ} (hA : WellSeparatedSet A)
    {d : ℝ} (hd : 0 < d) (hlow : ∀ᶠ x : ℝ in atTop, d ≤ density A x) : LargeCover A := by
  intro ε hε
  obtain ⟨F, hF, hT⟩ := h A hA d hd hlow ε hε
  refine ⟨F, hF, ?_⟩
  filter_upwards [hT] with T ht
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hbound := secondMoment μ F roughMultiples fun a _ => zz0g a
  have hsub : (⋃ a ∈ F, roughMultiples a) ⊆ cover F := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨a, ha, rough_subset a hxa⟩
  have hle := (ht.trans hbound).trans (measureReal_mono (μ := μ) hsub)
  simpa only [μ, Measure.real, Measure.restrict_apply (measurable_cover F), inter_comm] using hle

end
end OMA.KLL

open Filter Set OMA.KLL in
theorem OMA.solution_of_largeMoment (h : LargeMoment) : type_of% @Erdos143.erdos_143.parts.i := by
  intro A hA
  change liminf (density A) atTop = 0
  have hn : ∀ᶠ x : ℝ in atTop, 0 ≤ density A x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) hx
  have hu : ∀ᶠ x : ℝ in atTop, density A x ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply (div_le_one hx).mpr
    exact (Nat.cast_le.mpr (zz09 hA x).2).trans (Nat.floor_le hx.le)
  apply le_antisymm
  · apply Filter.liminf_le_of_le (show atTop.IsBoundedUnder (· ≥ ·) (density A) from ⟨0, hn⟩)
    intro d hd
    by_contra! hdpos
    have hlim := tendsto_density_of_largeCover hA (largeCover_of_remaining h hA hdpos hd)
    obtain ⟨x, hx, hx'⟩ := (hd.and (hlim.eventually_lt_const hdpos)).exists
    exact (not_lt_of_ge hx) hx'
  · apply Filter.le_liminf_of_le _ hn
    refine ⟨1, fun b hb => ?_⟩
    obtain ⟨x, hx, hx'⟩ := (hu.and hb).exists
    exact hx'.trans hx

open OMA.KLL in
theorem OMA.solution_of_pairSelection (h : PairSelection) : type_of% @Erdos143.erdos_143.parts.i :=
  OMA.solution_of_largeMoment (largeMoment_of_pairSelection h)

open OMA.KLL in
theorem OMA.solution_of_blockCorrelation (h : BlockCorrelation) : type_of% @Erdos143.erdos_143.parts.i :=
  OMA.solution_of_pairSelection (zz1y h)

open OMA.KLL in
theorem OMA.solution_of_remaining (hp : ExceptionalPairEstimate) (hb : BilinearOverlapEstimate) :
    type_of% @Erdos143.erdos_143.parts.i :=
  OMA.solution_of_blockCorrelation (blockCorrelation_of_estimates hp hb)

/- The extension proves `OMA.KLL.zz20` unconditionally.
`OMA.zz1b` requires only the exceptional-pair estimate.
`OMA.zz0x` reduces that input to the finite rational
graph proposition in KLL §6. KLL deduce the proposition in §8 using the
structural results stated in §7. -/

namespace OMA.KLL
open Erdos143 Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section

private lemma rough_shift {a x : ℝ} (ha : 1 ≤ a) (hx : 1/2 ≤ x) {N : ℕ}
    (hN : periodIndex a ∣ N) :
    x + N*a ∈ roughMultiples a ↔ x ∈ roughMultiples a := by
  obtain ⟨k, rfl⟩ := hN
  let N := periodIndex a*k
  have shift (m : ℕ) (hm : 1 ≤ m) : Rough a (m+N) ↔ Rough a m := by
    rw [zz0b ha (by omega), zz0b ha hm]
    exact Nat.coprime_add_mul_left_right _ _ _
  change x + (N:ℝ)*a ∈ roughMultiples a ↔ _
  constructor
  · intro h
    obtain ⟨n, hn, hz⟩ := mem_iUnion₂.mp h
    have hgt : N < n := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith : 0 ≤ a)
      linarith [hz.2]
    let m := n-N
    have hm : 1 ≤ m := by dsimp [m]; omega
    have he : m+N = n := Nat.sub_add_cancel hgt.le
    rw [← he] at hn hz
    refine mem_iUnion₂.mpr ⟨m, (shift m hm).mp hn, ?_⟩
    change _ < _ ∧ _ < _ at hz ⊢
    push_cast at hz
    constructor <;> linarith [hz.1, hz.2]
  · intro h
    obtain ⟨m, hm, hz⟩ := mem_iUnion₂.mp h
    refine mem_iUnion₂.mpr ⟨m+N, (shift m hm.1).mpr hm, ?_⟩
    change _ < _ ∧ _ < _
    push_cast
    constructor <;> linarith [hz.1, hz.2]

private lemma rough_above_half {a x : ℝ} (ha : 1 ≤ a) (hx : x ∈ roughMultiples a) :
    1/2 < x := by
  obtain ⟨m, hm, hz⟩ := mem_iUnion₂.mp hx
  have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by exact_mod_cast hm.1)
    (by linarith : 0 ≤ a)
  linarith [hz.1]

private theorem periodic_window_density {E : Set ℝ} (hE : MeasurableSet E)
    (hstart : ∀ x ∈ E, 1/2 < x) {P : ℝ} (hp : 0 < P)
    (hshift : ∀ x : ℝ, 1/2 < x → (x+P ∈ E ↔ x ∈ E)) :
    Tendsto (fun T => windowMass T E) atTop
      (𝓝 (volume.real (Icc 0 (P+1/2) ∩ E) / P)) := by
  let V (T : ℝ) := volume.real (Icc 0 T ∩ E)
  let f := V (P+1/2)
  have hf : 0 ≤ f := measureReal_nonneg
  have monoV : Monotone V := fun _ _ huv =>
    measureReal_mono (inter_subset_inter_left _ (Icc_subset_Icc_right huv))
      (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Icc]))
  have base : Icc 0 (1/2:ℝ) ∩ E = ∅ := eq_empty_iff_forall_notMem.mpr
    fun x h => (hstart x h.2).not_ge h.1.2
  have translate (k : ℕ) (x : ℝ) (hx : 1/2 < x) : x+k*P ∈ E ↔ x ∈ E := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hshift, ih]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp.le]
  have blocks (k : ℕ) : V (k*P+1/2) = k*f := by
    induction k with
    | zero => simp only [V,Nat.cast_zero,zero_mul,zero_add,base,measureReal_empty]
    | succ k ih =>
      let l := (k:ℝ)*P+1/2
      let u := l+P
      have hl : 0 ≤ l := by dsimp [l]; positivity
      have he : Icc 0 u ∩ E = (Icc 0 l ∩ E) ∪ (Ioc l u ∩ E) := by
        ext x
        simp only [mem_inter_iff, mem_Icc, mem_union, mem_Ioc]
        dsimp [u]; grind
      have hd : Disjoint (Icc 0 l ∩ E) (Ioc l u ∩ E) :=
        Set.disjoint_left.mpr fun _ h g => g.1.1.not_ge h.1.2
      have ht : (fun x : ℝ => x+(k:ℝ)*P) ⁻¹' (Ioc l u ∩ E) = Icc 0 (P+1/2) ∩ E := by
        ext x
        change ((_ < _ ∧ _ ≤ _) ∧ _ ∈ E) ↔ ((_ ≤ _ ∧ _ ≤ _) ∧ _ ∈ E)
        dsimp [l,u]
        constructor
        · rintro ⟨⟨h1,h2⟩,h3⟩
          exact ⟨⟨by linarith, by linarith⟩, (translate k x (by linarith)).mp h3⟩
        · rintro ⟨⟨_,h2⟩,h3⟩
          have hx := hstart x h3
          exact ⟨⟨by linarith, by linarith⟩, (translate k x hx).mpr h3⟩
      have hv : volume.real (Ioc l u ∩ E) = f := by
        change _ = volume.real (Icc 0 (P+1/2) ∩ E)
        simp only [← ht, Measure.real, measure_preimage_add_right]
      have hu : ((k+1:ℕ):ℝ)*P+1/2 = u := by dsimp [u,l]; push_cast; ring
      rw [hu]
      change volume.real (Icc 0 u ∩ E) = _
      rw [he, measureReal_union hd (measurableSet_Ioc.inter hE)
        (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Icc]))
        (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Ioc])), hv]
      change V ((k:ℝ)*P+1/2) + f = _
      rw [ih, Nat.cast_succ, add_mul, one_mul]
  change Tendsto (fun T : ℝ => V T / T) atTop (𝓝 (f/P))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_gt_atTop ((f + f/P + 1)/ε)] with T hT hbig
  let k := ⌊(T-1/2)/P⌋₊
  have hleft : (k : ℝ)*P ≤ T-1/2 :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith) hp.le))
  have hright : T-1/2 < ((k : ℝ)+1)*P :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have vlo := monoV (show (k : ℝ)*P+1/2 ≤ T by linarith)
  have vhi := monoV (show T ≤ ((k+1 : ℕ) : ℝ)*P+1/2 by push_cast; linarith)
  rw [blocks] at vlo vhi
  push_cast at vhi
  have hratio : (f/P)*P = f := div_mul_cancel₀ _ hp.ne'
  have hfP : 0 ≤ f/P := div_nonneg hf hp.le
  have lo := mul_le_mul_of_nonneg_right hleft hfP
  have hi := mul_le_mul_of_nonneg_right hright.le hfP
  have heps := (div_lt_iff₀ hε).mp hbig
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ (by linarith : 0 < T)).mpr
    nlinarith only [hi, vlo, heps, hfP, hratio, congrArg (fun u : ℝ => (k : ℝ)*u) hratio]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ (by linarith : 0 < T)).mpr
    nlinarith only [lo, vhi, heps, hfP, hratio, congrArg (fun u : ℝ => (k : ℝ)*u) hratio]
/-- An aligned window contains exactly the first N cells with rough indices. -/
private lemma rough_window_cells {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    Icc 0 ((N:ℝ)*a+1/2) ∩ roughMultiples a =
      ⋃ m ∈ (Finset.Icc 1 N).filter ((periodIndex a).Coprime ·), cell (m*a) := by
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    obtain ⟨m,hm,hz⟩ := mem_iUnion₂.mp hr
    have hmN : m ≤ N := by
      by_contra! h
      have hgap : (N:ℝ)+1 ≤ m := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ a)
      linarith [hz.1,hx.2]
    exact mem_iUnion₂.mpr ⟨m,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm.1,hmN⟩,(zz0b ha hm.1).mp hm⟩,hz⟩
  · intro h
    obtain ⟨m, hm, hz⟩ := mem_iUnion₂.mp h
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    have hr : x ∈ roughMultiples a := mem_iUnion₂.mpr ⟨m,(zz0b ha h1).mpr hc,hz⟩
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (by linarith : 0 ≤ a)
    exact ⟨⟨by linarith [rough_above_half ha hr],by linarith [hz.2]⟩,hr⟩

private lemma grid_cells_disjoint {a : ℝ} (ha : 1 ≤ a) {m n : ℕ} (h : m ≠ n) :
    Disjoint (cell (m*a)) (cell (n*a)) := by
  suffices sep : ∀ i j : ℕ, i < j → Disjoint (cell (i*a)) (cell (j*a)) by
    rcases lt_or_gt_of_ne h with h'|h'
    · exact sep _ _ h'
    · exact (sep _ _ h').symm
  intro i j hij
  have hg : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have hh := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ a)
  apply zz1j
  linarith [neg_le_abs ((i:ℝ)*a-j*a)]

lemma cell_inter_volume (x y : ℝ) :
    volume.real (cell x ∩ cell y) = max (1-|x-y|) 0 := by
  rw [cell,cell,Ioo_inter_Ioo,Real.volume_real_Ioo]
  rcases le_total x y with h|h
  · rw [min_eq_left (add_le_add_left h _),max_eq_right (show x-1/2 ≤ y-1/2 by linarith),
      abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1; ring
  · rw [min_eq_right (add_le_add_left h _),max_eq_left (show y-1/2 ≤ x-1/2 by linarith),
      abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1; ring

/-- Sum of the triangular overlap weights at the coprime residues in an aligned window. -/
def roughTentSum (a b : ℝ) (M N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 M).filter ((periodIndex a).Coprime ·),
    ∑ n ∈ (Finset.Icc 1 N).filter ((periodIndex b).Coprime ·),
      max (1-|m*a-n*b|) 0

theorem rough_pair_volume_aligned {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {M N : ℕ} (h : (M:ℝ)*a = N*b) :
    volume.real (Icc 0 (M*a+1/2) ∩ (roughMultiples a ∩ roughMultiples b)) =
      roughTentSum a b M N := by
  classical
  let U := (Finset.Icc 1 M).filter ((periodIndex a).Coprime ·)
  let V := (Finset.Icc 1 N).filter ((periodIndex b).Coprime ·)
  let E (p : ℕ × ℕ) := cell (p.1*a) ∩ cell (p.2*b)
  have he : Icc 0 (M*a+1/2) ∩ (roughMultiples a ∩ roughMultiples b) =
      ⋃ p ∈ U ×ˢ V, E p := by
    ext x
    have h₁ := Set.ext_iff.mp (rough_window_cells ha M) x
    have h₂ := Set.ext_iff.mp (rough_window_cells hb N) x
    rw [← h] at h₂
    simp only [mem_inter_iff,mem_iUnion] at *
    constructor
    · rintro ⟨hx,ha',hb'⟩
      obtain ⟨m,hm,hxm⟩ := h₁.mp ⟨hx,ha'⟩
      obtain ⟨n,hn,hxn⟩ := h₂.mp ⟨hx,hb'⟩
      exact ⟨(m,n),Finset.mem_product.mpr ⟨hm,hn⟩,hxm,hxn⟩
    · rintro ⟨⟨m,n⟩,hp,hxm,hxn⟩
      obtain ⟨hm,hn⟩ := Finset.mem_product.mp hp
      exact ⟨(h₁.mpr ⟨m,hm,hxm⟩).1,(h₁.mpr ⟨m,hm,hxm⟩).2,(h₂.mpr ⟨n,hn,hxn⟩).2⟩
  have hd : PairwiseDisjoint (↑(U ×ˢ V)) E := by
    rintro ⟨m,n⟩ _ ⟨m',n'⟩ _ hne
    by_cases hm : m=m'
    · have hn : n ≠ n' := fun e => hne (Prod.ext hm e)
      exact (grid_cells_disjoint hb hn).mono inter_subset_right inter_subset_right
    · exact (grid_cells_disjoint ha hm).mono inter_subset_left inter_subset_left
  rw [he,measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo.inter measurableSet_Ioo)
    (fun _ _ => measure_ne_top_of_subset inter_subset_left (by simp [cell, Real.volume_Ioo])),
    Finset.sum_product]
  simp only [roughTentSum,U,V,E,cell_inter_volume]

/-- For commensurable spacings the limiting correlation is an explicit finite sum.
M and N count cells of the two grids in any common period. -/
theorem zz1t {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {M N : ℕ} (hM : 0 < M) (hm : periodIndex a ∣ M) (hn : periodIndex b ∣ N)
    (h : (M:ℝ)*a = N*b) :
    Tendsto (fun T => windowMass T (roughMultiples a ∩ roughMultiples b)) atTop
      (𝓝 (roughTentSum a b M N / (M*a))) := by
  have hp : 0 < (M:ℝ)*a := mul_pos (by exact_mod_cast hM) (by linarith)
  rw [← rough_pair_volume_aligned ha hb h]
  apply periodic_window_density ((zz0g _).inter (zz0g _))
    (fun _ hx => rough_above_half ha hx.1) hp
  intro x hx
  change (_ ∈ roughMultiples a ∧ _ ∈ roughMultiples b) ↔ _
  rw [rough_shift ha hx.le hm,h,rough_shift hb hx.le hn]
  rfl

/-- KLL §3.1(a), keeping the exact endpoint correction in the triangular sum. -/
theorem fejer_sum_exact {t : ℝ} (ht : 0 < t) :
    2*(∑ j ∈ Finset.range ⌊t⌋₊, (1-((j:ℝ)+1)/t)) =
      t-1 + (t-⌊t⌋₊)*(1-(t-⌊t⌋₊))/t := by
  have sum (n : ℕ) : 2*(∑ j ∈ Finset.range n, ((j:ℝ)+1)) = (n:ℝ)*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith only [ih,show ((n:ℝ)+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  field_simp
  nlinarith only [sum ⌊t⌋₊]

/-- Every rational ratio of positive spacings admits a common period of both sieves. -/
def CommonPeriod (a b : ℝ) (p : ℕ × ℕ) : Prop := 0 < p.1 ∧
  periodIndex a ∣ p.1 ∧ periodIndex b ∣ p.2 ∧ (p.1:ℝ)*a = p.2*b

theorem commonPeriod_of_ratio {a b : ℝ} {s t : ℕ} (ht : 0 < t)
    (h : a*t = b*s) : ∃ p, CommonPeriod a b p := by
  refine ⟨(periodIndex a*(periodIndex b*t),periodIndex b*(periodIndex a*s)),?_,dvd_mul_right _ _,
    dvd_mul_right _ _,?_⟩
  · exact Nat.mul_pos (primorial_pos _) (Nat.mul_pos (primorial_pos _) ht)
  · dsimp; push_cast
    linear_combination (periodIndex a:ℝ)*(periodIndex b:ℝ)*h

/-- For rational pairs this is the finite average over a common period. -/
def pairMainTerm (a b : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, CommonPeriod a b p then
    roughTentSum a b h.choose.1 h.choose.2 / ((h.choose.1:ℝ)*a) else kappa a*kappa b

def IrrationalOverlapEstimate : Prop :=
  ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → (¬ ∃ s t : ℕ, 0 < t ∧ a*t = b*s) →
    Tendsto (fun T => windowMass T (roughMultiples a ∩ roughMultiples b)) atTop (𝓝 (kappa a*kappa b))

private theorem zz0p (hi : IrrationalOverlapEstimate) {a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Tendsto (fun T => windowMass T (roughMultiples a ∩ roughMultiples b)) atTop (𝓝 (pairMainTerm a b)) := by
  classical
  unfold pairMainTerm
  split_ifs with h
  · obtain ⟨hM,hm,hn,he⟩ := h.choose_spec
    exact zz1t ha hb hM hm hn he
  · exact hi a b ha hb (fun ⟨_,_,ht,he⟩ => h (commonPeriod_of_ratio ht he))

def finitePairSum (F : Finset ℝ) : ℝ :=
  ∑ a ∈ F, ∑ b ∈ F.erase a, pairMainTerm a b

theorem tendsto_finitePairSum (hi : IrrationalOverlapEstimate) {F : Finset ℝ}
    (hF : ∀ a ∈ F, 1 ≤ a) :
    Tendsto (offDiagonal F) atTop (𝓝 (finitePairSum F)) := by
  classical
  unfold offDiagonal finitePairSum
  exact
    tendsto_finsetSum F fun a ha => tendsto_finsetSum (F.erase a) fun b hb =>
      zz0p hi (hF a ha) (hF b (Finset.mem_of_mem_erase hb))

/-- The remaining finite sieve inequality, after evaluating the rational correlations. -/
def FiniteOverlapEstimate : Prop :=
  ∀ (A : Set ℝ), WellSeparatedSet A → ∀ (q : ℕ), 1 < q → ∀ c : ℝ, 0 < c →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : List (ℕ × Finset ℝ), AdmissibleBlocks A q c L →
      ∃ n : ℕ, finitePairSum (blockUnion L) ≤ (∑ a ∈ blockUnion L, kappa a)^2 +
        C*(regularError (blockUnion L) + bracketError (blockUnion L) +
          (L.map (fun u => dyadicError u.2 ((q : ℝ)^(2*u.1)) n)).sum)

theorem bilinearOverlap_of_finite (hi : IrrationalOverlapEstimate) (hs : FiniteOverlapEstimate) :
    BilinearOverlapEstimate := by
  intro A hA q hq c hc
  obtain ⟨C,hC,h⟩ := hs A hA q hq c hc
  refine ⟨C,hC,fun L hL => ?_⟩
  obtain ⟨n,hn⟩ := h L hL
  refine ⟨n,fun η hη => ?_⟩
  rcases L with _ | ⟨u,l⟩
  · simp [blockUnion,offDiagonal,regularError,bracketError]
  · have hmass := union_mass hq hL
    have hl : 0 < ((u::l).length:ℝ)*c := mul_pos (by simp; positivity) hc
    have hp := lt_of_lt_of_le hl hmass.2
    let F := blockUnion (u::l)
    let w := ∑ a ∈ F, kappa a
    let E := C*(regularError F + bracketError F + ((u::l).map
      (fun v => dyadicError v.2 ((q:ℝ)^(2*v.1)) n)).sum)
    change finitePairSum F ≤ w^2+E at hn
    change 0 < w at hp
    have hstrict : finitePairSum F < (1+η)*w^2+E :=
      hn.trans_lt (by nlinarith only [mul_pos hη (sq_pos_of_pos hp)])
    exact ((tendsto_finitePairSum hi (fun a ha => (hA.1 (hmass.1 ha)).le)).eventually_lt_const
      hstrict).mono fun _ ht => ht.le

end
end OMA.KLL

namespace OMA.KLL
open Erdos143 Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section

/-- Vertex weight of an exceptional graph with the reciprocal weight of §6. -/
def reciprocalMass (S : Finset ℝ) : ℝ := ∑ a ∈ S, 1/a

theorem reciprocalMass_le_log {A : Set ℝ} (hA : WellSeparatedSet A) {x : ℝ}
    (hx : 3 ≤ x) {S : Finset ℝ} (hS : (↑S : Set ℝ) ⊆ A ∩ Icc 1 x) :
    reciprocalMass S ≤ 2*Real.log x := by
  classical
  have hf (a : ℝ) (ha : a ∈ S) : 0 < ⌊a⌋₊ := Nat.floor_pos.mpr (hS ha).2.1
  calc
    _ ≤ ∑ a ∈ S, (⌊a⌋₊:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hf a ha)
        (Nat.floor_le (by linarith [(hS ha).2.1]))
    _ = ∑ n ∈ S.image Nat.floor, (n:ℝ)⁻¹ := (Finset.sum_image
        (f := fun n : ℕ => (n:ℝ)⁻¹) (fun _ hu _ hv he => zz0l hA x
          (hS hu) (hS hv) he)).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n:ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro n hn
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨hf a ha,Nat.floor_mono (hS ha).2.2⟩
    _ ≤ 1+Real.log ⌊x⌋₊ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log ⌊x⌋₊
    _ ≤ 2*Real.log x := by
      have hh : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
      have h₁ := Real.log_le_log (Nat.cast_pos.mpr hh) (Nat.floor_le (by linarith : 0 ≤ x))
      have h₂ := (Real.lt_log_iff_exp_lt (by linarith : 0 < x)).mpr (Real.exp_one_lt_three.trans_le hx)
      linarith

/-- The fourth-weight inequality in §6, with denominators cleared. -/
def ExceptionalFourthWeightEstimate : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Set ℝ), WellSeparatedSet A → ∀ x : ℝ, 3 ≤ x →
    ∀ S : Finset ℝ, (↑S ⊆ A ∩ Icc 1 x) → ∀ i r : ℕ, r ≤ i →
      (exceptionalMass S x i r)^4 ≤
        D * ((2:ℝ)^r * Real.log x)^2 * Real.exp (-4*(2:ℝ)^i) * (reciprocalMass S)^6

theorem zz28 (hw : ExceptionalFourthWeightEstimate) :
    ExceptionalPairEstimate := by
  obtain ⟨D,hD,hw⟩ := hw
  refine ⟨4*(1+D),by positivity,?_⟩
  intro A hA x hx S hS i r hri
  let l := Real.log x
  let y : ℝ := 2^r
  let e := Real.exp (-(2:ℝ)^i)
  have hl : 0 < l := Real.log_pos (by linarith)
  have he : 0 < e := Real.exp_pos _
  have hy : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hmass : 0 ≤ reciprocalMass S := Finset.sum_nonneg fun a ha =>
    one_div_nonneg.mpr (by linarith [(hS ha).2.1])
  have hm := pow_le_pow_left₀ hmass (reciprocalMass_le_log hA hx hS) 6
  have hE : Real.exp (-4*(2:ℝ)^i) = e^4 := by
    dsimp [e]
    rw [← Real.exp_nat_mul]; congr 1; ring
  have H := hw A hA x hx S hS i r hri
  rw [hE] at H
  change _ ≤ D*(y*l)^2*e^4*(reciprocalMass S)^6 at H
  change exceptionalMass S x i r ≤ 4*(1+D)*(y*e)*l^2
  by_contra! hbad
  have hpos : 0 ≤ 4*(1+D)*(y*e)*l^2 := by positivity
  have hh := pow_lt_pow_left₀ hbad hpos (by decide : 4 ≠ 0)
  have hD4 : D ≤ (1+D)^4 :=
    (by linarith : D ≤ 1+D).trans (by simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ 1+D) (by decide : 1 ≤ 4)))
  have hy4 : y^2 ≤ y^4 := pow_le_pow_right₀ hy (by decide)
  have hfinal : (exceptionalMass S x i r)^4 ≤ (4*(1+D)*(y*e)*l^2)^4 := calc
    _ ≤ D*(y*l)^2*e^4*(2*l)^6 :=
      H.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = 64 * (D*y^2) * (l^8*e^4) := by ring
    _ ≤ 256 * ((1+D)^4*y^4) * (l^8*e^4) := by
      gcongr; norm_num
    _ = _ := by ring
  exact hh.not_ge hfinal

end
end OMA.KLL

namespace OMA.KLL
open Erdos143 Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section

private lemma mobius_coprime_indicator (P m : ℕ) (hP : P ≠ 0) :
    (if P.Coprime m then (1:ℝ) else 0) =
      ∑ d ∈ P.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  classical
  have he : P.divisors.filter (· ∣ m) = (P.gcd m).divisors := by
    ext d
    simp [Nat.mem_divisors,hP,Nat.gcd_ne_zero_left hP,Nat.dvd_gcd_iff]
  rw [← Finset.sum_filter,he,← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  change (if P.gcd m = 1 then _ else _) = _
  split_ifs <;> simp_all

private lemma grid_index_unique {a z : ℝ} (ha : 1 ≤ a) {m n : ℕ}
    (hm : z ∈ cell (m*a)) (hn : z ∈ cell (n*a)) : m = n := by
  suffices h : ∀ i j : ℕ, i < j → z ∈ cell (i*a) → z ∉ cell (j*a) by
    rcases lt_trichotomy m n with h'|h'|h'
    · exact False.elim (h _ _ h' hm hn)
    · exact h'
    · exact False.elim (h _ _ h' hn hm)
  intro i j hij hi hj
  have hh := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ j by exact_mod_cast hij)
    (by linarith : 0 ≤ a)
  linarith [hi.2,hj.1]

private lemma multiple_scale_subset {a : ℝ} {d : ℕ} (hd : 0 < d) :
    multiples (d*a) ⊆ multiples a := by
  intro z hz
  obtain ⟨m,hm,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨m*d,Nat.mul_pos hm hd,by simpa [mul_assoc] using hz⟩

/-- Möbius inversion holds at every real point since the individual cells
of a grid are disjoint even when two cells share an endpoint. -/
theorem rough_indicator_moebius {a : ℝ} (ha : 1 ≤ a) (z : ℝ) :
    (roughMultiples a).indicator (fun _ => (1:ℝ)) z =
      ∑ d ∈ (periodIndex a).divisors, (ArithmeticFunction.moebius d : ℝ) *
        (multiples (d*a)).indicator (fun _ => (1:ℝ)) z := by
  classical
  by_cases hz : z ∈ multiples a
  · obtain ⟨m,hm,hcell⟩ := mem_iUnion₂.mp hz
    have hr : z ∈ roughMultiples a ↔ (periodIndex a).Coprime m := by
      constructor
      · intro h
        obtain ⟨n,hn,hnz⟩ := mem_iUnion₂.mp h
        rw [← grid_index_unique ha hnz hcell]
        exact (zz0b ha hn.1).mp hn
      · intro h
        exact mem_iUnion₂.mpr ⟨m,(zz0b ha hm).mpr h,hcell⟩
    have hd (d : ℕ) (hd : 0 < d) : z ∈ multiples (d*a) ↔ d ∣ m := by
      constructor
      · intro h
        obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp h
        have he : n*d=m := grid_index_unique ha (by simpa [mul_assoc] using hn) hcell
        exact he ▸ dvd_mul_left _ _
      · rintro ⟨k,hk⟩
        have hpos : 1 ≤ k := by by_contra! hn; interval_cases k; simp_all
        refine mem_iUnion₂.mpr ⟨k,hpos,?_⟩
        convert hcell using 2; rw [hk]; push_cast; ring
    simp only [Set.indicator_apply,hr]
    rw [mobius_coprime_indicator (periodIndex a) m (primorial_ne_zero _)]
    apply Finset.sum_congr rfl
    intro d h
    rw [hd d (Nat.pos_of_mem_divisors h)]
    split_ifs <;> simp
  · rw [Set.indicator_of_notMem (fun h => hz (rough_subset a h))]
    symm
    exact Finset.sum_eq_zero fun d hd => by
      rw [Set.indicator_of_notMem (fun h => hz (multiple_scale_subset (Nat.pos_of_mem_divisors hd) h)),mul_zero]

private lemma zz11 (a : ℝ) : MeasurableSet (multiples a) := by
  unfold multiples cell
  measurability

/-- One-sided inclusion–exclusion in a finite window, with any measurable test event. -/
theorem zz12 {a : ℝ} (ha : 1 ≤ a) (T : ℝ) {B : Set ℝ}
    (_hB : MeasurableSet B) :
    windowMass T (roughMultiples a ∩ B) =
      ∑ d ∈ (periodIndex a).divisors, (ArithmeticFunction.moebius d : ℝ) *
        windowMass T (multiples (d*a) ∩ B) := by
  classical
  let μ := volume.restrict (Icc 0 T ∩ B)
  let : IsFiniteMeasure μ := ⟨by
    dsimp [μ]; rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) (by simp [Real.volume_Icc])⟩
  have eval (E : Set ℝ) (hE : MeasurableSet E) : windowMass T (E ∩ B) =
      (∫ z, E.indicator (fun _ => (1:ℝ)) z ∂μ)/T := by
    rw [windowMass,show (fun _ : ℝ => (1:ℝ)) = (1 : ℝ → ℝ) by rfl,
      integral_indicator_one hE,measureReal_restrict_apply hE]
    congr 2
    ext z
    simp [and_assoc,and_left_comm,and_comm]
  rw [eval _ (zz0g _)]
  simp_rw [rough_indicator_moebius ha]
  rw [integral_finsetSum,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [integral_const_mul,eval _ (zz11 _)]
    ring
  · intro d hd
    exact ((integrable_const (μ := μ) (1:ℝ)).indicator (zz11 _)).const_mul _

/-- Independence for unrestricted grids with incommensurable spacings
(Haight's intersection formula in §2.4). -/
def OrdinaryGridIndependence : Prop :=
  ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → (¬ ∃ s t : ℕ, 0 < t ∧ a*t = b*s) →
    Tendsto (fun T => windowMass T (multiples a ∩ multiples b) -
      windowMass T (multiples a)*windowMass T (multiples b)) atTop (𝓝 0)

private lemma zz1u {a : ℝ} (ha : 1 ≤ a) (T : ℝ) :
    windowMass T (roughMultiples a) = ∑ d ∈ (periodIndex a).divisors,
      (ArithmeticFunction.moebius d:ℝ)*windowMass T (multiples (d*a)) := by
  simpa only [inter_univ] using zz12 ha T MeasurableSet.univ

theorem zz0e (h : OrdinaryGridIndependence) : IrrationalOverlapEstimate := by
  intro a b ha hb hirr
  let U := (periodIndex a).divisors
  let V := (periodIndex b).divisors
  let w (d : ℕ) : ℝ := ArithmeticFunction.moebius d
  let err (d e : ℕ) (T : ℝ) := windowMass T (multiples (d*a) ∩ multiples (e*b)) -
    windowMass T (multiples (d*a))*windowMass T (multiples (e*b))
  have H (d : ℕ) (hd : d ∈ U) (e : ℕ) (he : e ∈ V) :
      Tendsto (fun T => w d*(w e*err d e T)) atTop (𝓝 (w d*(w e*0))) := by
    have hd' := Nat.pos_of_mem_divisors hd
    have he' := Nat.pos_of_mem_divisors he
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    apply h
    · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd') ha
    · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast he') hb
    · rintro ⟨s,t,ht,hst⟩
      apply hirr
      refine ⟨e*s,d*t,Nat.mul_pos hd' ht,?_⟩
      push_cast
      linear_combination hst
  have sumH := tendsto_finsetSum U (fun d hd => tendsto_finsetSum V (H d hd))
  have hac (T : ℝ) : windowMass T (roughMultiples a ∩ roughMultiples b) =
      ∑ d ∈ U, w d * ∑ e ∈ V, w e * windowMass T (multiples (d*a) ∩ multiples (e*b)) := by
    rw [zz12 ha _ (zz0g b)]
    apply Finset.sum_congr rfl
    intro d hd
    congr 1
    rw [inter_comm,zz12 hb _ (zz11 _)]
    simp only [V,w,inter_comm]
  have eexp (T : ℝ) : windowMass T (roughMultiples a ∩ roughMultiples b) -
      windowMass T (roughMultiples a)*windowMass T (roughMultiples b) =
        ∑ d ∈ U, ∑ e ∈ V, w d*(w e*err d e T) := by
    rw [hac,zz1u ha,zz1u hb]
    unfold U V w err
    simp only [Finset.sum_mul, Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    ring
  have h0 : Tendsto (fun T => windowMass T (roughMultiples a ∩ roughMultiples b) -
      windowMass T (roughMultiples a)*windowMass T (roughMultiples b)) atTop (𝓝 0) := by
    simpa only [eexp,Finset.sum_apply,mul_zero,Finset.sum_const_zero] using sumH
  have hprod := (zz1c ha).mul (zz1c hb)
  change Tendsto (fun T => windowMass T (roughMultiples a)*windowMass T (roughMultiples b)) _ _ at hprod
  simpa only [sub_add_cancel,zero_add] using h0.add hprod

end
end OMA.KLL

namespace OMA.KLL
open Filter MeasureTheory Set AddCircle
open scoped BigOperators Topology
noncomputable section

private lemma circle_geom_mean {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, z^j)/(n:ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (g := fun n : ℕ => (2/‖z-1‖)/(n:ℝ))
  · intro n
    rw [norm_div,Complex.norm_natCast,geom_sum_eq hne,norm_div]
    gcongr
    have H := norm_sub_le (z^n) (1:ℂ)
    norm_num [norm_pow,hz] at H ⊢
    exact H
  · exact tendsto_const_div_atTop_nhds_zero_nat _

/-- One-dimensional Weyl equidistribution on a circle of arbitrary positive
period. The nonresonance assumption says no nonzero integral multiple of the
rotation step is zero on the circle. -/
theorem weyl_circle_average {P : ℝ} [Fact (0 < P)] (x : AddCircle P)
    (hx : ∀ k : ℤ, k ≠ 0 → k • x ≠ 0) (f : C(AddCircle P, ℂ)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (j • x))/(n:ℂ)) atTop
      (𝓝 (∫ u, f u ∂haarAddCircle)) := by
  let A (n : ℕ) (g : C(AddCircle P, ℂ)) := (∑ j ∈ Finset.range n, g (j • x))/(n:ℂ)
  let I (g : C(AddCircle P, ℂ)) := ∫ u, g u ∂haarAddCircle
  have monomial (k : ℤ) : Tendsto (fun n => A n (fourier k)) atTop (𝓝 (I (fourier k))) := by
    by_cases hk : k=0
    · subst k
      have he : I (fourier 0) = 1 := by simp [I]
      rw [he]
      apply (tendsto_const_nhds (x := (1:ℂ))).congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [A,Nat.ne_of_gt hn]
    · have hi : I (fourier k) = 0 :=
        integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
          (fourier_add_half_inv_index hk (Fact.out : 0 < P))
      rw [hi]
      have he (j : ℕ) : fourier k (j • x) = (fourier k x)^j := by
        simp only [fourier_apply, smul_comm k j, toCircle_nsmul,Circle.coe_pow]
      have hn : fourier k x ≠ 1 := by
        intro h
        apply hx k hk
        apply injective_toCircle (Fact.out : 0 < P).ne'
        apply Subtype.ext
        rw [toCircle_zero]; exact h
      simpa only [A,he] using circle_geom_mean (z := fourier k x) (Circle.norm_coe _) hn
  have intg (g : C(AddCircle P, ℂ)) : Integrable g haarAddCircle :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have span (g : C(AddCircle P, ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range fourier)) :
      Tendsto (fun n => A n g) atTop (𝓝 (I g)) := by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨k,rfl⟩ := hg; exact monomial k
    | zero => simp [A,I]
    | add g h _ _ hg hh =>
      simpa only [A,I,ContinuousMap.add_apply,Finset.sum_add_distrib,add_div,
        integral_add (intg g) (intg h)] using hg.add hh
    | smul c g _ hg =>
      simpa only [A,I,ContinuousMap.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc,
        integral_const_mul] using hg.const_mul c
  have Anorm (n : ℕ) (g : C(AddCircle P, ℂ)) : ‖A n g‖ ≤ ‖g‖ := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [A]
    dsimp only [A]
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖g (j • x)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, ‖g‖ := Finset.sum_le_sum fun _ _ => g.norm_coe_le_norm _
      _ = _ := by simp [mul_comm]
  have Inorm (g : C(AddCircle P, ℂ)) : ‖I g‖ ≤ ‖g‖ := by
    simpa using (norm_integral_le_of_norm_le_const (μ := haarAddCircle)
      (ae_of_all _ (fun u => g.norm_coe_le_norm u)))
  change Tendsto (fun n => A n f) atTop (𝓝 (I f))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : f ∈ (Submodule.span ℂ (Set.range fourier) : Submodule ℂ C(AddCircle P,ℂ)).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hd (ε/3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (span g hg)) (ε/3) (by positivity)] with n hn
  have h₁ := Anorm n (f-g)
  have h₂ := Inorm (f-g)
  simp only [A,ContinuousMap.sub_apply,Finset.sum_sub_distrib,sub_div] at h₁
  simp only [I,ContinuousMap.sub_apply,integral_sub (intg f) (intg g)] at h₂
  change ‖A n f-A n g‖ ≤ ‖f-g‖ at h₁
  change ‖I f-I g‖ ≤ ‖f-g‖ at h₂
  rw [dist_eq_norm] at hfg
  calc
    dist (A n f) (I f) ≤ dist (A n f) (A n g) + dist (A n g) (I g) + dist (I g) (I f) :=
      (dist_triangle _ (I g) _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ < ε := by rw [dist_comm (I g),dist_eq_norm (I f),dist_eq_norm (A n f)]; linarith

/-- Averaging integrals over translates of a fixed interval samples exactly its
length times the period mean. Subtracting the linear drift makes the primitive
periodic, so its two endpoint averages cancel. -/
theorem weyl_interval_average {P h r s : ℝ} (hP : 0 < P)
    (hh : ∀ k : ℤ, k ≠ 0 → k • (h : AddCircle P) ≠ 0)
    {g : ℝ → ℝ} (hg : Function.Periodic g P)
    (hint : ∀ x y, IntervalIntegrable g volume x y) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      ∫ t in (j:ℝ)*h+r..(j:ℝ)*h+s, g t)/(n:ℝ)) atTop
      (𝓝 ((s-r)*((∫ t in 0..P, g t)/P))) := by
  let : Fact (0 < P) := ⟨hP⟩
  let c := (∫ t in 0..P, g t)/P
  let G (t : ℝ) := (∫ u in 0..t, g u) - t*c
  have hc : P*c = ∫ t in 0..P, g t := by dsimp [c]; field_simp
  have hG : Function.Periodic G P := by
    intro x
    unfold G
    rw [hg.intervalIntegral_add_eq_add 0 x hint,zero_add,add_mul,hc]
    ring
  have hcont : Continuous G := (intervalIntegral.continuous_primitive hint 0).sub
    (continuous_id.mul continuous_const)
  let F : C(AddCircle P,ℝ) := ⟨hG.lift,
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hcont⟩
  let J := ∫ x, ((F x:ℝ):ℂ) ∂haarAddCircle
  have avg (v : ℝ) : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, G (j*h+v))/(n:ℝ))
      atTop (𝓝 J.re) := by
    let f : C(AddCircle P,ℂ) := ⟨fun z => (F (z+(v:AddCircle P)):ℂ),
      Complex.continuous_ofReal.comp (F.continuous.comp (continuous_id.add continuous_const))⟩
    have he (j : ℕ) : f (j • (h:AddCircle P)) = ((G (j*h+v):ℝ):ℂ) := by
      change ((hG.lift (j • (h:AddCircle P)+(v:AddCircle P)):ℝ):ℂ) = _
      rw [← QuotientAddGroup.mk_nsmul,← QuotientAddGroup.mk_add,hG.lift_coe,nsmul_eq_mul]
    have hf : (∫ x, f x ∂haarAddCircle) = J :=
      integral_add_right_eq_self (fun z => ((F z:ℝ):ℂ)) _
    have H := weyl_circle_average (h:AddCircle P) hh f
    rw [hf] at H
    simp_rw [he,← Complex.ofReal_sum] at H
    have HH := Complex.continuous_re.continuousAt.tendsto.comp H
    simpa [Function.comp_def,← Complex.ofReal_natCast,← Complex.ofReal_div] using HH
  have diff (j : ℕ) :
      (∫ t in (j:ℝ)*h+r..(j:ℝ)*h+s, g t) =
      G (j*h+s)-G (j*h+r)+(s-r)*c := by
    have H := intervalIntegral.integral_add_adjacent_intervals (hint 0 (j*h+r)) (hint (j*h+r) (j*h+s))
    dsimp [G]
    linarith
  have lim := ((avg s).sub (avg r)).add_const ((s-r)*c)
  simp only [sub_self,zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [diff,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  field_simp
  simp only [mul_comm h]
end
end OMA.KLL

namespace OMA.KLL
open Erdos143 Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section

private lemma aligned_limit {V : ℝ → ℝ} (hm : Monotone V) {a c : ℝ} (ha : 0 < a)
    (hl : Tendsto (fun n : ℕ => V (n*a+1/2)/n) atTop (𝓝 c)) :
    Tendsto (fun T => V T / T) atTop (𝓝 (c/a)) := by
  let x (T : ℝ) := (T-1/2)/a
  let k (T : ℝ) := ⌊x T⌋₊
  have hx : Tendsto x atTop atTop := (tendsto_atTop_add_const_right _ (-(1/2:ℝ))
    tendsto_id).atTop_div_const ha
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hxT : Tendsto (fun T => x T / T) atTop (𝓝 (1/a)) := by
    have h0 : Tendsto (fun T : ℝ => (1/2)/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have H := ((tendsto_const_nhds (x := (1:ℝ))).sub h0).div_const a
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    dsimp [x]; field_simp
  have hkT : Tendsto (fun T => (k T:ℝ)/T) atTop (𝓝 (1/a)) := by
    have H := (tendsto_nat_floor_div_atTop.comp hx).mul hxT
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with T hT
    change (k T:ℝ)/x T*(x T/T) = _
    field_simp
  have hsT : Tendsto (fun T => ((k T+1:ℕ):ℝ)/T) atTop (𝓝 (1/a)) := by
    have H := hkT.add (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun T : ℝ => 1/T) atTop (𝓝 0))
    simpa only [Nat.cast_succ,add_div,add_zero] using H
  have hs : Tendsto (fun T => k T+1) atTop atTop := (tendsto_add_atTop_iff_nat 1).mpr tendsto_id |>.comp hk
  have liftLimit (j : ℝ → ℕ) (hj : Tendsto j atTop atTop)
      (hjT : Tendsto (fun T => (j T:ℝ)/T) atTop (𝓝 (1/a))) :
      Tendsto (fun T => V (j T*a+1/2)/T) atTop (𝓝 (c/a)) := by
    have H := (hl.comp hj).mul hjT
    rw [mul_one_div] at H
    apply H.congr'
    filter_upwards [hj.eventually_gt_atTop 0] with T hT
    change V (j T*a+1/2)/(j T:ℝ)*((j T:ℝ)/T) = _
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (liftLimit k hk hkT) (liftLimit _ hs hsT)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    apply div_le_div_of_nonneg_right (hm _) (by linarith)
    have H := (le_div_iff₀ ha).mp (Nat.floor_le (a := x T) (by dsimp [x]; exact div_nonneg (by linarith) ha.le))
    linarith
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    apply div_le_div_of_nonneg_right (hm _) (by linarith)
    have H := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (x T))
    change T ≤ ((k T+1:ℕ):ℝ)*a+1/2
    push_cast; change T-1/2 < ((k T:ℝ)+1)*a at H; linarith

private lemma ordinary_cells {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    Icc 0 (N*a+1/2) ∩ multiples a = ⋃ j ∈ Finset.range N, cell (((j:ℝ)+1)*a) := by
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp hz'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ?_,by simpa using hc⟩
    by_contra! h
    have H := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith : 0 ≤ a)
    have H' := hc.1; push_cast at H'; linarith [hz.2]
  · intro hz
    obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hz
    have H := mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ N by exact_mod_cast Finset.mem_range.mp hj)
      (by linarith : 0 ≤ a)
    have H' := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (by linarith : 0 ≤ a)
    exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩,mem_iUnion₂.mpr
      ⟨j+1,by omega,by simpa using hc⟩⟩

private lemma ordinary_aligned_volume {a : ℝ} (ha : 1 ≤ a) (N : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    volume.real (Icc 0 (N*a+1/2) ∩ (multiples a ∩ B)) =
      ∑ j ∈ Finset.range N, volume.real (cell (((j:ℝ)+1)*a) ∩ B) := by
  rw [← inter_assoc,ordinary_cells ha, iUnion_inter]
  simp_rw [iUnion_inter]
  apply measureReal_biUnion_finset _ (fun _ _ => measurableSet_Ioo.inter hB)
    (fun _ _ => measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Ioo]))
  intro i _ j _ hne
  apply Disjoint.mono inter_subset_left inter_subset_left
  apply zz1j
  have sep (i j : ℕ) (h : i < j) : 1 ≤ ((j:ℝ)+1)*a-((i:ℝ)+1)*a := by
    have H := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ j by exact_mod_cast h)
      (by linarith : 0 ≤ a)
    linarith
  rcases lt_or_gt_of_ne hne with h|h
  · linarith [neg_le_abs (((i:ℝ)+1)*a-((j:ℝ)+1)*a),sep i j h]
  · exact (sep j i h).trans (le_abs_self _)

private lemma grid_window_limit {a c : ℝ} (ha : 1 ≤ a) {B : Set ℝ} (hB : MeasurableSet B)
    (hlim : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, volume.real (cell (((j:ℝ)+1)*a) ∩ B))/N)
      atTop (𝓝 c)) :
    Tendsto (fun T => windowMass T (multiples a ∩ B)) atTop (𝓝 (c/a)) := by
  apply aligned_limit (fun _ _ huv => measureReal_mono (inter_subset_inter_left _ (Icc_subset_Icc_right huv))
    (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Icc]))) (by linarith)
  simpa only [ordinary_aligned_volume ha _ hB] using hlim

private theorem tendsto_grid_mass {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun T => windowMass T (multiples a)) atTop (𝓝 (1/a)) := by
  have hvol (z : ℝ) : volume.real (cell z) = 1 := by simp [cell,Real.volume_real_Ioo]; ring_nf
  have H := grid_window_limit (B := univ) (c := 1) ha MeasurableSet.univ (by
    apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hvol,Nat.ne_of_gt hn])
  simpa using H

private def integerGrid (b : ℝ) : Set ℝ := ⋃ n : ℤ, cell (n*b)

private lemma zz1r {b x : ℝ} (hb : 1 ≤ b) (hx : 1/2 ≤ x) :
    x ∈ integerGrid b ↔ x ∈ multiples b := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    have hp : 0 < n := by
      by_contra! hn'
      have H := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hn' : (n:ℝ) ≤ 0)
        (by linarith : 0 ≤ b)
      linarith [hn.2]
    lift n to ℕ using hp.le
    exact mem_iUnion₂.mpr ⟨n,by exact_mod_cast hp,by simpa using hn⟩
  · intro h
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨(n:ℤ),by simpa using hn⟩

private lemma integerGrid_shift (b x : ℝ) : x+b ∈ integerGrid b ↔ x ∈ integerGrid b := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨n-1,?_⟩
    change _ < _ ∧ _ < _
    push_cast; constructor <;> linarith [hn.1,hn.2]
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    change _ < _ ∧ _ < _
    push_cast; constructor <;> linarith [hn.1,hn.2]

private lemma zz27 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hirr : ¬ ∃ s t : ℕ, 0 < t ∧ a*t = b*s) :
    ∀ k : ℤ, k ≠ 0 → k • (a:AddCircle b) ≠ 0 := by
  intro k hk he
  rw [← QuotientAddGroup.mk_zsmul, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨n,hn⟩ := he
  apply hirr
  refine ⟨n.natAbs,k.natAbs,Int.natAbs_pos.mpr hk,?_⟩
  have H := congrArg abs hn
  simp only [zsmul_eq_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ a),
    abs_of_nonneg (by linarith : 0 ≤ b)] at H
  simpa [Nat.cast_natAbs,Int.cast_abs,mul_comm] using H.symm

/-- Haight's intersection formula for the positive grids of open unit cells. -/
theorem zz0m : OrdinaryGridIndependence := by
  classical
  intro a b ha hb hirr
  let B := integerGrid b
  let g := B.indicator (fun _ => (1:ℝ))
  have hB : MeasurableSet B := MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hp : Function.Periodic g b := by
    intro x
    simp only [g,B,Set.indicator_apply,integerGrid_shift]
  have hint (x y : ℝ) : IntervalIntegrable g volume x y :=
    ⟨(intervalIntegrable_const (c := (1:ℝ))).1.indicator hB,
     (intervalIntegrable_const (c := (1:ℝ))).2.indicator hB⟩
  have mass (l u : ℝ) (hlu : l ≤ u) :
      (∫ t in l..u, g t) = volume.real (Ioo l u ∩ B) := by
    rw [intervalIntegral.integral_of_le hlu,integral_Ioc_eq_integral_Ioo]
    change (∫ t in Ioo l u, B.indicator 1 t) = _
    rw [integral_indicator_one hB,measureReal_restrict_apply hB,inter_comm]
  have mean : (∫ t in 0..b, g t) = 1 := by
    have he : Ioo (1/2) (1/2+b) ∩ B = cell b := by
      have H := ordinary_cells hb 1
      simp only [Nat.cast_one,one_mul,Finset.range_one,Finset.mem_singleton,
        iUnion_iUnion_eq_left,Nat.cast_zero,zero_add] at H
      ext t
      constructor
      · rintro ⟨ht,hB'⟩
        have ht' : t ∈ Icc 0 (b+1/2) ∩ multiples b :=
          ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,(zz1r hb ht.1.le).mp hB'⟩
        rwa [H] at ht'
      · intro ht
        have H' : t ∈ Icc 0 (b+1/2) ∩ multiples b := H ▸ ht
        exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
          (zz1r hb (by linarith [ht.1])).mpr H'.2⟩
    have H := hp.intervalIntegral_add_eq 0 (1/2)
    rw [zero_add,mass (1/2) (1/2+b) (by linarith),he] at H
    rw [H]
    simp [cell,Real.volume_real_Ioo]; ring_nf
  have term (j : ℕ) : (∫ t in (j:ℝ)*a+(a-1/2)..(j:ℝ)*a+(a+1/2), g t) =
      volume.real (cell (((j:ℝ)+1)*a) ∩ multiples b) := by
    rw [mass _ _ (by linarith)]
    congr 1
    have h1 : (j:ℝ)*a+(a-1/2) = ((j:ℝ)+1)*a-1/2 := by ring
    have h2 : (j:ℝ)*a+(a+1/2) = ((j:ℝ)+1)*a+1/2 := by ring
    rw [h1,h2]
    ext x
    change (x ∈ cell _ ∧ x ∈ B) ↔ (x ∈ cell _ ∧ x ∈ multiples b)
    refine and_congr_right fun hx => zz1r hb ?_
    have H := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (by linarith : 0 ≤ a)
    linarith [hx.1]
  have H := weyl_interval_average (r := a-1/2) (s := a+1/2) (by linarith : 0 < b)
    (zz27 ha hb hirr) hp hint
  simp only [term,mean,show a+1/2-(a-1/2)=1 by ring,one_mul] at H
  have H' := grid_window_limit ha (zz11 b) H
  have H'' := H'.sub ((tendsto_grid_mass ha).mul (tendsto_grid_mass hb))
  convert H'' using 2; ring


end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators
noncomputable section

/-- An induced bipartite subgraph with lower bounds for all its weighted degrees.
The lower bounds can be chosen independently on the two sides. The displayed
surplus bound controls how much edge weight survives the selection. -/
theorem exists_weighted_degree_core {α β : Type*} (V : Finset α) (W : Finset β)
    (e : α → β → ℝ) (v : α → ℝ) (w : β → ℝ) (s t : ℝ) :
    ∃ U ⊆ V, ∃ Z ⊆ W,
      (∑ a ∈ V, ∑ b ∈ W, e a b) - s*(∑ a ∈ V, v a) - t*(∑ b ∈ W, w b) ≤
        (∑ a ∈ U, ∑ b ∈ Z, e a b) - s*(∑ a ∈ U, v a) - t*(∑ b ∈ Z, w b) ∧
      (∀ a ∈ U, s*v a ≤ ∑ b ∈ Z, e a b) ∧
      (∀ b ∈ Z, t*w b ≤ ∑ a ∈ U, e a b) := by
  classical
  let Q (p : Finset α × Finset β) :=
    (∑ a ∈ p.1, ∑ b ∈ p.2, e a b) - s*(∑ a ∈ p.1, v a) - t*(∑ b ∈ p.2, w b)
  let P := V.powerset ×ˢ W.powerset
  have hfull : (V,W) ∈ P := Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  obtain ⟨⟨U,Z⟩,hp,hmax⟩ := P.exists_max_image Q ⟨_,hfull⟩
  obtain ⟨hu,hz⟩ := Finset.mem_product.mp hp
  refine ⟨U,Finset.mem_powerset.mp hu,Z,Finset.mem_powerset.mp hz,hmax _ hfull,?_,?_⟩
  · intro a ha
    have h := hmax (U.erase a,Z) (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hu)),hz⟩)
    dsimp only [Q] at h
    have h1 := Finset.add_sum_erase U (fun x => ∑ b ∈ Z, e x b) ha
    have h2 := Finset.add_sum_erase U v ha
    linarith only [h,h1,congrArg (fun z : ℝ => s*z) h2]
  · intro b hb
    have h := hmax (U,Z.erase b) (Finset.mem_product.mpr
      ⟨hu,Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hz))⟩)
    dsimp only [Q] at h
    rw [Finset.sum_comm (s := U) (t := Z.erase b),Finset.sum_comm (s := U) (t := Z)] at h
    have h1 := Finset.add_sum_erase Z (fun y => ∑ a ∈ U, e a y) hb
    have h2 := Finset.add_sum_erase Z w hb
    linarith only [h,h1,congrArg (fun z : ℝ => t*z) h2]

/-- The common-neighbor selection used with the degree core. Vertices with
no incident edge are removed from the right side. The two degree assumptions
are precisely what is supplied by the core construction above. -/
theorem common_neighbor_subgraph {α β : Type*} (U : Finset α) (Z : Finset β)
    (R : α → β → Prop) [DecidableRel R] (v : α → ℝ) (w : β → ℝ)
    {s t : ℝ} {b₀ : β}
    (hrow : ∀ a ∈ U, s * v a ≤ ∑ b ∈ Z, if R a b then v a*w b else 0)
    (hcol : t ≤ ∑ a ∈ U, if R a b₀ then v a else 0) :
    ∃ N ⊆ U, ∃ W ⊆ Z,
      (∀ a ∈ N, R a b₀) ∧ (∀ b ∈ W, ∃ a ∈ N, R a b) ∧
      t ≤ ∑ a ∈ N, v a ∧
      s*(∑ a ∈ N, v a) ≤ ∑ a ∈ N, ∑ b ∈ W, if R a b then v a*w b else 0 := by
  classical
  let N := U.filter (fun a => R a b₀)
  let W := Z.filter (fun b => ∃ a ∈ N, R a b)
  refine ⟨N,Finset.filter_subset ..,W,Finset.filter_subset ..,
    fun _ ha => (Finset.mem_filter.mp ha).2,fun _ hb => (Finset.mem_filter.mp hb).2,?_,?_⟩
  · simpa only [N,Finset.sum_filter] using hcol
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    apply (hrow a (Finset.mem_filter.mp ha).1).trans_eq
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro b hb hbw
    exact if_neg fun h => hbw (Finset.mem_filter.mpr ⟨hb,a,ha,h⟩)

/-- The exponent-four to exponent-three comparison in §6. N is the mass
of the neighbors of the root, W is the retained opposite vertex mass and
E' is the retained edge mass. All factors are kept explicit. -/
theorem fourthWeight_le_commonNeighbor {E E' M N W : ℝ} (hE : 0 ≤ E) (hM : 0 < M)
    (hN : 0 < N) (hW : 0 < W) (hWM : W ≤ M) (hroot : E/(4*M) ≤ N)
    (hrow : E/(4*M)*N ≤ E') :
    E^4 / M^6 ≤ 256 * (E'^3 / (N*W)^2) := by
  let s := E/(4*M)
  have hs : 0 ≤ s := div_nonneg hE (by positivity)
  have h : s^4 * W^2 ≤ s^3 * N * M^2 := by
    calc
      _ = s^3*s*W^2 := by ring
      _ ≤ s^3*N*M^2 := by gcongr
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg N)
  have h'' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs hN.le) hrow 3)
    (sq_nonneg M)
  have he : s*(4*M) = E := div_mul_cancel₀ E (by positivity)
  calc
    E^4 / M^6 = (s*(4*M))^4 / M^6 := by rw [he]
    _ ≤ (256*E'^3)/(N*W)^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ 256*M^4 by positivity),
    mul_le_mul_of_nonneg_right h'' (show 0 ≤ 256*M^4 by positivity)]
    _ = _ := by ring

end
end OMA.KLL


namespace OMA.KLL
open Filter Erdos143
open scoped BigOperators Topology
noncomputable section

/-- Excess of the joint density over the product density. Incommensurable
pairs have zero excess by definition of the main term and Weyl's theorem. -/
def rationalExcess (a b : ℝ) : ℝ := pairMainTerm a b - kappa a*kappa b

theorem zz1f {a b : ℝ}
    (h : ¬ ∃ s t : ℕ, 0 < t ∧ a*t = b*s) : rationalExcess a b = 0 := by
  have H : ¬ ∃ p, CommonPeriod a b p := by
    rintro ⟨p,hp,_,_,he⟩
    exact h ⟨p.2,p.1,hp,by simpa [mul_comm] using he⟩
  simp [rationalExcess,pairMainTerm,H]

theorem rationalExcess_eq_tent {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p : ℕ × ℕ} (h : CommonPeriod a b p) :
    rationalExcess a b = roughTentSum a b p.1 p.2 / (p.1*a) - kappa a*kappa b := by
  unfold rationalExcess
  congr 1
  exact tendsto_nhds_unique
    (zz0p (zz0e zz0m) ha hb)
    (zz1t ha hb h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem finitePairSum_eq_excess (F : Finset ℝ) :
    finitePairSum F = (∑ a ∈ F, kappa a)^2 - (∑ a ∈ F, (kappa a)^2) +
      ∑ a ∈ F, ∑ b ∈ F.erase a, rationalExcess a b := by
  classical
  have row (a : ℝ) (ha : a ∈ F) : ∑ b ∈ F.erase a, pairMainTerm a b =
      (∑ b ∈ F, kappa a*kappa b) - (kappa a)^2 +
        ∑ b ∈ F.erase a, rationalExcess a b := by
    rw [← Finset.add_sum_erase F (fun b => kappa a*kappa b) ha]
    simp only [rationalExcess,Finset.sum_sub_distrib,pow_two]
    ring
  unfold finitePairSum
  simp_rw [Finset.sum_congr rfl row,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]

end
end OMA.KLL


namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

end
end OMA.KLL


namespace OMA.KLL
open Filter Erdos143
open scoped BigOperators Classical Topology
noncomputable section

/-- The contribution of one ordered pair to the exceptional bands of a block. -/
def pairDyadic (a b x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ r ∈ Finset.range (i+1),
    ((i+1 : ℝ)/(r+1))*((if exceptionalPair x i r a b then 1/(a*b) else 0)/(Real.log x)^2)

theorem dyadicError_eq_pair_sum (S : Finset ℝ) (x : ℝ) (n : ℕ) :
    dyadicError S x n = ∑ a ∈ S, ∑ b ∈ S, pairDyadic a b x n := by
  classical
  unfold dyadicError exceptionalMass pairDyadic
  simp only [Finset.sum_div,Finset.mul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma zz29 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) (n : ℕ) :
    0 ≤ pairDyadic a b x n := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro r hr
  split_ifs <;> positivity

def regularPair (a b : ℝ) : ℝ :=
  logWeight a*logWeight b*(1/b+Real.log b/(a/b))

private def blockPairCharge (a b : ℝ) (q n : ℕ) (u : ℕ × Finset ℝ) : ℝ :=
  if a ∈ u.2 ∧ b ∈ u.2 then pairDyadic a b ((q:ℝ)^(2*u.1)) n else 0

private lemma charge_sum {F : Finset ℝ} {L : List (ℕ × Finset ℝ)}
    (hsub : ∀ u ∈ L, u.2 ⊆ F) (q n : ℕ) :
    (∑ a ∈ F, ∑ b ∈ F, (L.map (blockPairCharge a b q n)).sum) =
      (L.map (fun u => dyadicError u.2 ((q:ℝ)^(2*u.1)) n)).sum := by
  induction L with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [ih (fun v hv => hsub v (List.mem_cons_of_mem _ hv)),
      dyadicError_eq_pair_sum]
    congr 1
    have hu := hsub u List.mem_cons_self
    have he : F.filter (· ∈ u.2) = u.2 := by ext; simp; grind
    simp_rw [blockPairCharge,ite_and]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,← Finset.sum_filter,he]

private lemma ordered_sum {F : Finset ℝ} {f : ℝ → ℝ → ℝ}
    (hs : ∀ a ∈ F, ∀ b ∈ F, f a b = f b a) :
    (∑ a ∈ F, ∑ b ∈ F.erase a, f a b) = 2 * ∑ a ∈ F, ∑ b ∈ F with b<a, f a b := by
  classical
  let H := ∑ a ∈ F, ∑ b ∈ F, if b<a then f a b else 0
  have hrev : (∑ a ∈ F, ∑ b ∈ F, if a<b then f a b else 0) = H := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hs b hb a ha]
  have row (a : ℝ) (ha : a ∈ F) : (∑ b ∈ F.erase a, f a b) =
      (∑ b ∈ F, if b<a then f a b else 0) + ∑ b ∈ F, if a<b then f a b else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase F _ ha]
    simp only [lt_irrefl,if_false,add_zero,zero_add]
    apply Finset.sum_congr rfl
    intro b hb
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with h|h
    · simp [h,h.asymm]
    · simp [h,h.asymm]
  rw [Finset.sum_congr rfl row,Finset.sum_add_distrib,hrev]
  simp only [Finset.sum_filter,H,two_mul]

/-- The large-bracket bound and the small-bracket bound of §3 in the form
needed by §2.6. Each inequality is for a single pair, and n only has to
exceed a cutoff depending on the upper endpoint of its block. -/
def LocalRationalOverlapEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℝ → ℕ, ∀ a b : ℝ, 2 ≤ b → b < a →
    (¬ ∃ m : ℕ, a = m*b) →
    (¬smallBracket a b → rationalExcess a b ≤ C*regularPair a b) ∧
    (smallBracket a b → ∀ x : ℝ, a ≤ x → x ≤ b^2 → ∀ n ≥ N x,
      rationalExcess a b ≤ C*(regularPair a b+kappa a*kappa b+pairDyadic a b x n))

theorem finiteOverlap_of_local (hlocal : LocalRationalOverlapEstimate) : FiniteOverlapEstimate := by
  obtain ⟨C,hC,N,hlocal⟩ := hlocal
  intro A hA q hq c _hc
  refine ⟨2*C,by positivity,?_⟩
  intro L hL
  let F := blockUnion L
  let x (u : ℕ × Finset ℝ) := (q:ℝ)^(2*u.1)
  let n := L.toFinset.sup (fun u => N (x u))
  refine ⟨n,?_⟩
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have sub (u : ℕ × Finset ℝ) (hu : u ∈ L) : u.2 ⊆ F := fun _ ha =>
    Finset.mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr hu,ha⟩
  have inside (a : ℝ) (ha : a ∈ F) : a ∈ A ∧ 2 ≤ a := by
    obtain ⟨u,hu,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hk,hm,_⟩ := hL.1 u (List.mem_toFinset.mp hu)
    have hl := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ q) hk
    rw [pow_one] at hl
    exact ⟨(hm a ha).1,hq'.trans (hl.trans (hm a ha).2.1.le)⟩
  let Q (a b : ℝ) := (L.map (blockPairCharge a b q n)).sum
  have chpos {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) :
      ∀ z ∈ L.map (blockPairCharge a b q n), (0:ℝ) ≤ z := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    unfold blockPairCharge
    split_ifs
    · exact zz29 (by linarith [(inside a ha).2]) (by linarith [(inside b hb).2]) _ _
    · rfl
  have maj (a : ℝ) (ha : a ∈ F) (b : ℝ) (hb : b ∈ F) :
      (if b<a then rationalExcess a b else 0) ≤ C*((if b<a then regularPair a b else 0) +
        (if b<a ∧ smallBracket a b then kappa a*kappa b else 0) + Q a b) := by
    have hQ : 0 ≤ Q a b := List.sum_nonneg (chpos ha hb)
    by_cases hab : b<a
    · simp only [hab,if_true,true_and]
      obtain ⟨haA,_⟩ := inside a ha
      obtain ⟨hbA,hb2⟩ := inside b hb
      have hnon : ¬∃ m : ℕ, a=m*b := by
        rintro ⟨m,he⟩
        have hm : 1 ≤ m := by
          by_contra! hn
          have hm0 : m = 0 := by omega
          rw [hm0,Nat.cast_zero,zero_mul] at he
          linarith
        have H := hA.2.2.2 b hbA a haA hab.ne m hm
        rw [← he,sub_self,abs_zero] at H
        norm_num at H
      obtain ⟨hbig,hsmall⟩ := hlocal a b hb2 hab hnon
      split_ifs with hs
      · obtain ⟨u,hu,ha'⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨v,hv,hb'⟩ := Finset.mem_biUnion.mp hb
        have hu' := List.mem_toFinset.mp hu
        have huv := same_block hq hL hu' (List.mem_toFinset.mp hv) ha' hb' hab hs
        subst v
        have H := (hL.1 u hu').2.1
        have hx : x u ≤ b^2 := by
          dsimp [x]
          rw [Nat.mul_comm, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (H b hb').2.1.le _
        have hN : N (x u) ≤ n := Finset.le_sup (f := fun w => N (x w)) hu
        apply (hsmall hs _ (H a ha').2.2 hx n hN).trans
        apply mul_le_mul_of_nonneg_left (add_le_add_right _ _) hC
        have H' := List.single_le_sum (chpos ha hb) _ (List.mem_map.mpr ⟨u,hu',rfl⟩)
        simpa only [blockPairCharge,if_pos (And.intro ha' hb')] using H'
      · simpa only [add_zero] using (hbig hs).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ) hC)
    · simpa only [hab,if_false,false_and,zero_add] using (mul_nonneg hC hQ)
  have bound := Finset.sum_le_sum (s := F) (fun a ha => Finset.sum_le_sum (s := F) (maj a ha))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at bound
  have HQ : (∑ a ∈ F, ∑ b ∈ F, Q a b) = _ := charge_sum sub q n
  rw [HQ] at bound
  have hreg : (∑ a ∈ F, ∑ b ∈ F, if b<a then regularPair a b else 0) = regularError F := by
    simp only [regularError,regularPair,Finset.sum_filter]
  rw [hreg] at bound
  change (∑ a ∈ F, ∑ b ∈ F, if b<a then rationalExcess a b else 0) ≤
    C*(regularError F + bracketError F + _) at bound
  have symm (a : ℝ) (ha : a ∈ F) (b : ℝ) (hb : b ∈ F) :
      rationalExcess a b = rationalExcess b a := by
    have hi := zz0e zz0m
    have h1 := zz0p hi (show 1 ≤ a by linarith [(inside a ha).2])
      (show 1 ≤ b by linarith [(inside b hb).2])
    have h2 := zz0p hi (show 1 ≤ b by linarith [(inside b hb).2])
      (show 1 ≤ a by linarith [(inside a ha).2])
    rw [Set.inter_comm] at h2
    simp only [rationalExcess,tendsto_nhds_unique h1 h2,mul_comm (kappa a)]
  change finitePairSum F ≤ _
  rw [finitePairSum_eq_excess,ordered_sum symm]
  simp only [Finset.sum_filter]
  have hsq : 0 ≤ ∑ a ∈ F, (kappa a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ (∑ a ∈ F, kappa a)^2 + 2*C*(regularError F+bracketError F+_)
  linarith only [bound,hsq]

theorem bilinearOverlap_of_local (h : LocalRationalOverlapEstimate) : BilinearOverlapEstimate :=
  bilinearOverlap_of_finite (zz0e zz0m)
    (finiteOverlap_of_local h)

end
end OMA.KLL

namespace OMA.KLL
open Set Erdos143
open scoped BigOperators Classical
noncomputable section

theorem primeTail_antitone (s t : ℕ) : Antitone (primeTail s t) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hxy.trans_lt (Finset.mem_filter.mp hp).2⟩
  · intro _ _ _; positivity

theorem primeTail_zero {s t : ℕ} {z : ℝ} (hz : (s*t:ℕ) ≤ z) : primeTail s t z = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hp
  exact False.elim ((hlt.trans_le (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp))).not_ge hz)

/-- The maximal dyadic threshold with large prime tail and the unique
half-open band containing R, including the boundary case R a power of two. -/
theorem exists_exceptional_bands {s t : ℕ} {R : ℝ} (hR : 1 < R)
    (hL : 1 < primeTail s t R) :
    ∃ i r : ℕ, r ≤ i ∧ i < s*t ∧ (2:ℝ)^r < R ∧ R ≤ 2*(2:ℝ)^r ∧
      1 < primeTail s t ((2:ℝ)^i) ∧ primeTail s t ((2:ℝ)^(i+1)) ≤ 1 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ)<2)
  have hex : ∃ k : ℕ, R ≤ (2:ℝ)^k := ⟨m,hm.le⟩
  let k := Nat.find hex
  have hk : R ≤ (2:ℝ)^k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by intro h; rw [h,pow_zero] at hk; linarith
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlow : (2:ℝ)^r < R := lt_of_not_ge (Nat.find_min hex (show r < k by omega))
  have hh : 1 < primeTail s t ((2:ℝ)^r) := hL.trans_le (primeTail_antitone s t hlow.le)
  have bound (j : ℕ) (hj : 1 < primeTail s t ((2:ℝ)^j)) : j < s*t := by
    by_contra! hn
    have hpow : (j:ℝ) < (2:ℝ)^j := by exact_mod_cast j.lt_two_pow_self
    rw [primeTail_zero ((Nat.cast_le.mpr hn).trans hpow.le)] at hj
    norm_num at hj
  let B := (Finset.range (s*t)).filter fun j => 1 < primeTail s t ((2:ℝ)^j)
  have hrB : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bound r hh),hh⟩
  let i := B.max' ⟨r,hrB⟩
  have hi := Finset.mem_filter.mp (B.max'_mem ⟨r,hrB⟩)
  refine ⟨i,r,B.le_max' _ hrB,Finset.mem_range.mp hi.1,hlow,?_,hi.2,?_⟩
  · simpa only [hr,pow_succ,mul_comm] using hk
  · by_contra! h
    have hx : i+1 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bound _ h),h⟩
    have hle : i+1 ≤ i := B.le_max' _ hx
    omega

end
end OMA.KLL


namespace OMA.KLL
open Filter Set Erdos143 MeasureTheory
open scoped BigOperators Classical Topology
noncomputable section

private theorem reduced_ratio {a b : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (h : ∃ u v : ℕ, 0 < v ∧ a*v = b*u)
    (hn : ¬∃ m : ℕ, a=m*b) :
    ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ a*t=b*s := by
  obtain ⟨u,v,hv,he⟩ := h
  have hu : 0 < u := by
    by_contra! H
    have hzero : u=0 := by omega
    rw [hzero,Nat.cast_zero,mul_zero] at he
    exact (mul_pos ha (Nat.cast_pos.mpr hv)).ne' he
  let d := u.gcd v
  have hd : 0 < d := (Nat.gcd_ne_zero_right hv.ne').bot_lt
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hu' : u/d*d = u := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hv' : v/d*d = v := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have pos {w : ℕ} (hw : 0 < w) (he : w/d*d=w) : 0 < w/d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
    omega
  have he' : a*(v/d:ℕ) = b*(u/d:ℕ) := by
    apply mul_right_cancel₀ hd'
    rw [mul_assoc,mul_assoc,← Nat.cast_mul,← Nat.cast_mul,hu',hv',he]
  refine ⟨u/d,v/d,pos hu hu',?_,Nat.coprime_div_gcd_div_gcd hd,he'⟩
  by_contra! ht
  have ht' := pos hv hv'
  have eq : v/d = 1 := by omega
  exact hn ⟨u/d,by simpa [eq,mul_comm] using he'⟩

private lemma zz0k {a : ℝ} (ha : 0 ≤ a) : 0 ≤ kappa a := by
  unfold kappa; positivity

private lemma zz1a {a b : ℝ} (hb : 2 ≤ b) (ha : b < a) :
    0 ≤ regularPair a b := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hbl := Real.log_pos (by linarith : 1 < b)
  have hal := Real.log_pos (by linarith : 1 < a)
  unfold regularPair logWeight
  positivity

private lemma kappa_product_in_block {a b x : ℝ} (hb : 2 ≤ b) (hab : b < a)
    (hax : a ≤ x) (hxb : x ≤ b^2) :
    kappa a*kappa b ≤ 4*((1/(a*b))/(Real.log x)^2) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hla := Real.log_pos (by linarith : 1 < a)
  have hlb := Real.log_pos (by linarith : 1 < b)
  have hlx := Real.log_pos (by linarith : 1 < x)
  have H := Real.log_le_log hx0 hxb
  rw [Real.log_pow] at H
  norm_num only [Nat.cast_ofNat] at H
  have H' := Real.log_le_log hb0 hab.le
  have hsq : (Real.log x)^2 ≤ (2*Real.log a)*(2*Real.log b) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) H hlx.le (by positivity)
  apply (mul_le_mul (zz0j (by linarith : 1 < a))
    (zz0j (by linarith : 1 < b)) (zz0k hb0.le)
    (by unfold logWeight; positivity)).trans
  unfold logWeight
  field_simp
  nlinarith only [hsq]

/-- The two pointwise rational estimates of KLL §3.3, with the typical and
exceptional alternatives of the second estimate written separately. All
ratios in this statement are reduced and their bracket exceeds one. -/
def RationalSieveBoundsFor (excess : ℝ → ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ) (s t : ℕ), 2 ≤ b → b < a → 0 < s → 1 < t →
    s.Coprime t → a*t = b*s → 1 < t/b →
      (min (a^2) ((10:ℝ)^b) ≤ t/b → excess a b s t ≤ C*regularPair a b) ∧
      (primeTail s t (t/b) ≤ 1 → excess a b s t ≤ C*(regularPair a b+kappa a*kappa b)) ∧
      (1 < primeTail s t (t/b) → ∀ i r : ℕ, (2:ℝ)^r < t/b → (t:ℝ)/b ≤ 2*(2:ℝ)^r →
        1 < primeTail s t ((2:ℝ)^i) → primeTail s t ((2:ℝ)^(i+1)) ≤ 1 →
        excess a b s t ≤ C*(regularPair a b+((i+1:ℝ)/(r+1))*(kappa a*kappa b)))

abbrev RationalSieveBounds := RationalSieveBoundsFor (fun a b _ _ => rationalExcess a b)

private lemma band_le_pairDyadic {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {i r n : ℕ} (hi : i < n) (hr : r ≤ i) (he : exceptionalPair x i r a b) :
    ((i+1:ℝ)/(r+1))*((1/(a*b))/(Real.log x)^2) ≤ pairDyadic a b x n := by
  let f (i r : ℕ) := ((i+1:ℝ)/(r+1))*((if exceptionalPair x i r a b then 1/(a*b) else 0)/(Real.log x)^2)
  have hf (i r : ℕ) : 0 ≤ f i r := by dsimp [f]; split_ifs <;> positivity
  have H : f i r ≤ ∑ j ∈ Finset.range (i+1), f i j :=
    Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_range.mpr (by omega))
  have H' : (∑ j ∈ Finset.range (i+1), f i j) ≤ pairDyadic a b x n :=
    Finset.single_le_sum (f := fun k => ∑ j ∈ Finset.range (k+1), f k j) (fun k _ => Finset.sum_nonneg (fun j _ => hf k j)) (Finset.mem_range.mpr hi)
  simpa only [f,if_pos he] using H.trans H'

theorem localOverlap_of_rationalSieve (hsieve : RationalSieveBounds) : LocalRationalOverlapEstimate := by
  obtain ⟨C,hC,hsieve⟩ := hsieve
  refine ⟨4*C,by positivity,fun x => ⌈x^6⌉₊,?_⟩
  intro a b hb hab hnon
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hk : 0 ≤ kappa a*kappa b := mul_nonneg (zz0k ha0.le) (zz0k hb0.le)
  have hreg := zz1a hb hab
  have easy (he : rationalExcess a b ≤ C*regularPair a b) :
      (¬smallBracket a b → rationalExcess a b ≤ 4*C*regularPair a b) ∧
      (smallBracket a b → ∀ x : ℝ, a ≤ x → x ≤ b^2 → ∀ n ≥ ⌈x^6⌉₊,
        rationalExcess a b ≤ 4*C*(regularPair a b+kappa a*kappa b+pairDyadic a b x n)) := by
    constructor
    · intro _; nlinarith only [he,mul_nonneg hC hreg]
    · intro _ x _ _ n _
      nlinarith only [he,mul_nonneg hC hreg,mul_nonneg hC hk,
        mul_nonneg hC (zz29 ha0.le hb0.le x n)]
  by_cases hrat : ∃ u v : ℕ, 0 < v ∧ a*v=b*u
  · obtain ⟨s,t,hs,ht,hst,he⟩ := reduced_ratio ha0 hb0 hrat hnon
    let R := (t:ℝ)/b
    by_cases hR : 1 < R
    · obtain ⟨hbig,htyp,hbad⟩ := hsieve a b s t hb hab hs ht hst he hR
      by_cases hlarge : min (a^2) ((10:ℝ)^b) ≤ R
      · exact easy (hbig hlarge)
      have hlt := lt_of_not_ge hlarge
      have hsmall : smallBracket a b := ⟨s,t,by omega,he,(hlt.trans_le (min_le_right ..)).le⟩
      refine ⟨fun hn => (hn hsmall).elim,?_⟩
      intro _ x hax hxb n hn
      have hd := zz29 ha0.le hb0.le x n
      by_cases hL : primeTail s t R ≤ 1
      · nlinarith only [htyp hL,mul_nonneg hC hreg,mul_nonneg hC hk,mul_nonneg hC hd]
      obtain ⟨i,r,hri,hi,hr1,hr2,hi1,hi2⟩ := exists_exceptional_bands hR (lt_of_not_ge hL)
      have htR : R*b=t := div_mul_cancel₀ _ hb0.ne'
      have hsR : R*a=s := by apply mul_right_cancel₀ hb0.ne'; linear_combination a*htR+he
      have hx0 := ha0.trans_le hax
      have height (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ a) : R*u ≤ x^3 := calc
        _ ≤ a^2*a := mul_le_mul (hlt.trans_le (min_le_left ..)).le hu' hu (sq_nonneg _)
        _ ≤ x^3 := by rw [← pow_succ]; gcongr
      have hsh : (s:ℝ) ≤ x^3 := hsR ▸ height a ha0.le le_rfl
      have hth : (t:ℝ) ≤ x^3 := htR ▸ height b hb0.le hab.le
      have hexc : exceptionalPair x i r a b :=
        ⟨s,t,hs,by omega,hst,he,max_le hsh hth,hr1,hr2,hi1⟩
      have hii : i < n := by
        have hp : ((s*t:ℕ):ℝ) ≤ x^6 := calc
          _ = (s:ℝ)*t := Nat.cast_mul .. 
          _ ≤ x^3*x^3 := mul_le_mul hsh hth (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
        exact hi.trans_le ((Nat.le_ceil _ |>.trans' hp |> Nat.cast_le.mp).trans hn)
      have hband := band_le_pairDyadic ha0.le hb0.le hii hri hexc
      have hat := mul_le_mul_of_nonneg_left (kappa_product_in_block hb hab hax hxb)
        (show 0 ≤ ((i+1:ℝ)/(r+1)) by positivity)
      nlinarith only [hbad (lt_of_not_ge hL) i r hr1 hr2 hi1 hi2,mul_le_mul_of_nonneg_left hat hC,
        mul_le_mul_of_nonneg_left hband hC,mul_nonneg hC hreg,mul_nonneg hC hk]
    · have htb := (div_le_one hb0).mp (le_of_not_gt hR)
      have hempty := Set.disjoint_iff_inter_eq_empty.mp (zz1n hab.le he hst ht htb)
      have H := zz0p (zz0e zz0m)
        (show 1 ≤ a by linarith) (show 1 ≤ b by linarith)
      simp only [hempty,windowMass,inter_empty,measureReal_empty,zero_div] at H
      have hm : pairMainTerm a b = 0 := tendsto_nhds_unique H tendsto_const_nhds
      apply easy
      unfold rationalExcess
      rw [hm]; linarith [mul_nonneg hC hreg]
  · apply easy
    rw [zz1f hrat]
    exact mul_nonneg hC hreg

/-- After §2.6 summation, only the pointwise rational sieve inequalities remain. -/
theorem zz23 (h : RationalSieveBounds) : BilinearOverlapEstimate :=
  bilinearOverlap_of_local (localOverlap_of_rationalSieve h)

end
end OMA.KLL

namespace OMA.KLL
open Set Erdos143
open scoped Classical BigOperators
noncomputable section

def inducedEdgeMass (R : ℝ → ℝ → Prop) (U W : Finset ℝ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ W, if R a b then (1/a)*(1/b) else 0

/-- The third-weight inequality is only needed in graphs whose left vertices
all meet their smallest vertex and whose right vertices meet the left side.
Consequently every vertex lies at most two rational-ratio edges from the root. -/
def RootedThirdWeightEstimate : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Set ℝ), WellSeparatedSet A → ∀ x : ℝ, 3 ≤ x →
    ∀ i r : ℕ, r ≤ i → ∀ U W : Finset ℝ,
    (↑U ⊆ A ∩ Icc 1 x) → (↑W ⊆ A ∩ Icc 1 x) →
    ∀ γ ∈ W, (∀ a ∈ U, γ ≤ a ∧ exceptionalPair x i r a γ) →
    (∀ b ∈ W, γ ≤ b ∧ ∃ a ∈ U, exceptionalPair x i r a b) →
      (inducedEdgeMass (exceptionalPair x i r) U W)^3 ≤
        D*((2:ℝ)^r*Real.log x)^2*Real.exp (-4*(2:ℝ)^i)*(reciprocalMass U*reciprocalMass W)^2

private lemma exceptionalPair_symm {x a b : ℝ} {i r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : exceptionalPair x i r a b) : exceptionalPair x i r b a := by
  obtain ⟨s,t,hs,ht,hst,he,hh,hl,hu,hp⟩ := h
  have hR : (s:ℝ)/a=t/b := by
    apply (div_eq_div_iff ha.ne' hb.ne').mpr
    linarith only [he]
  exact ⟨t,s,ht,hs,hst.symm,he.symm,by simpa only [max_comm] using hh,
    hR ▸ hl,hR ▸ hu,by simpa only [primeTail,Nat.mul_comm t s] using hp⟩

theorem fourthWeight_of_rooted (hr : RootedThirdWeightEstimate) : ExceptionalFourthWeightEstimate := by
  obtain ⟨D,hD,hr⟩ := hr
  refine ⟨256*D,by positivity,?_⟩
  intro A hA x hx S hS i r hri
  let R := exceptionalPair x i r
  let w (a : ℝ) := 1/a
  let e (a b : ℝ) := if R a b then w a*w b else 0
  let E := exceptionalMass S x i r
  let M := reciprocalMass S
  let K := D*((2:ℝ)^r*Real.log x)^2*Real.exp (-4*(2:ℝ)^i)
  have heq : E = ∑ a ∈ S, ∑ b ∈ S, e a b := by simp [E,exceptionalMass,e,R,w,one_div,mul_inv_rev,mul_comm]
  have hpos {a : ℝ} (ha : a ∈ S) : 0 < w a := one_div_pos.mpr (by linarith [(hS ha).2.1])
  have em (a : ℝ) (ha : a ∈ S) (b : ℝ) (hb : b ∈ S) : 0 ≤ e a b := by
    dsimp [e]; split_ifs <;> positivity [hpos ha,hpos hb]
  have hE : 0 ≤ E := heq ▸ Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (em a ha))
  have hm {V : Finset ℝ} (hV : V ⊆ S) : 0 ≤ reciprocalMass V :=
    Finset.sum_nonneg fun _ hv => (hpos (hV hv)).le
  have hmp {V : Finset ℝ} (hV : V ⊆ S) (hV' : V.Nonempty) : 0 < reciprocalMass V :=
    Finset.sum_pos (fun _ hv => hpos (hV hv)) hV'
  change E^4 ≤ _
  suffices H : E^4 ≤ 256*K*M^6 by dsimp only [K,M] at H; linarith only [H]
  by_cases h0 : E=0
  · simp only [h0,zero_pow (by decide : 4 ≠ 0)]
    dsimp [K]; positivity
  have hepos := lt_of_le_of_ne hE (Ne.symm h0)
  have hS' : S.Nonempty := by
    by_contra! hn
    rw [heq,hn,Finset.sum_empty] at h0
    exact h0 rfl
  have hM := hmp (Finset.Subset.refl S) hS'
  let d := E/(4*M)
  have hd : 0 < d := div_pos hepos (by change 0 < 4*reciprocalMass S; positivity)
  obtain ⟨U,hU,Z,hZ,hprofit,hrow,hcol⟩ := exists_weighted_degree_core S S e w w d d
  change _ - d*M-d*M ≤ (∑ a ∈ U, ∑ b ∈ Z, e a b) - d*reciprocalMass U - d*reciprocalMass Z at hprofit
  rw [← heq] at hprofit
  have hcost : d*M=E/4 := by dsimp [d,M]; field_simp
  have hcore : 0 < ∑ a ∈ U, ∑ b ∈ Z, e a b := by
    rw [hcost] at hprofit
    linarith only [hepos,hprofit,mul_nonneg hd.le (hm hU),mul_nonneg hd.le (hm hZ)]
  have hUne : U.Nonempty := by by_contra! hn; simp [hn] at hcore
  have hZne : Z.Nonempty := by by_contra! hn; simp [hn] at hcore
  have hsym {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : e a b = e b a := by
    have ha0 : 0<a := by linarith [(hS ha).2.1]
    have hb0 : 0<b := by linarith [(hS hb).2.1]
    have H : R a b ↔ R b a := ⟨exceptionalPair_symm ha0 hb0,exceptionalPair_symm hb0 ha0⟩
    simp only [e,H,mul_comm (w a)]
  have chooseSide (V W : Finset ℝ) (hV : V ⊆ S) (hW : W ⊆ S) (γ : ℝ) (hγ : γ ∈ W)
      (hminV : ∀ a ∈ V, γ ≤ a) (hminW : ∀ b ∈ W, γ ≤ b)
      (hrow : ∀ a ∈ V, d*w a ≤ ∑ b ∈ W, e a b)
      (hcol : d*w γ ≤ ∑ a ∈ V, e a γ) : E^4 ≤ 256*K*M^6 := by
    let N := V.filter (fun a => R a γ)
    let Z' := W.filter (fun b => ∃ a ∈ N, R a b)
    have hNV : N ⊆ V := Finset.filter_subset ..
    have hZW : Z' ⊆ W := Finset.filter_subset ..
    have hN : d ≤ reciprocalMass N := by
      apply le_of_mul_le_mul_right _ (hpos (hW hγ))
      apply hcol.trans_eq
      simp only [reciprocalMass,N,Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul,e,w]
    have hNpos := hd.trans_le hN
    have hNne : N.Nonempty := by by_contra! hn; simp [hn,reciprocalMass] at hNpos
    have hγ' : γ ∈ Z' := by
      obtain ⟨a,ha⟩ := hNne
      exact Finset.mem_filter.mpr ⟨hγ,a,ha,(Finset.mem_filter.mp ha).2⟩
    have hZpos := hmp (hZW.trans hW) ⟨γ,hγ'⟩
    have hZle : reciprocalMass Z' ≤ M := Finset.sum_le_sum_of_subset_of_nonneg
      (hZW.trans hW) (fun _ hb _ => (hpos hb).le)
    have hrows : d*reciprocalMass N ≤ inducedEdgeMass R N Z' := by
      unfold reciprocalMass inducedEdgeMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      apply (hrow a (hNV ha)).trans_eq
      symm
      apply Finset.sum_subset hZW
      intro b hb hn
      exact if_neg fun h => hn (Finset.mem_filter.mpr ⟨hb,a,ha,h⟩)
    have H' := hr A hA x hx i r hri N Z' (fun _ h => hS (hV (hNV h)))
      (fun _ h => hS (hW (hZW h))) γ hγ'
      (fun a ha => ⟨hminV a (hNV ha),(Finset.mem_filter.mp ha).2⟩)
      (fun b hb => ⟨hminW b (hZW hb),(Finset.mem_filter.mp hb).2⟩)
    have H3 : (inducedEdgeMass R N Z')^3/(reciprocalMass N*reciprocalMass Z')^2 ≤ K :=
      (div_le_iff₀ (by positivity)).mpr H'
    have H4 := fourthWeight_le_commonNeighbor hE hM hNpos hZpos hZle hN hrows
    exact (div_le_iff₀ (by change 0 < (reciprocalMass S)^6; positivity)).mp
      (H4.trans (mul_le_mul_of_nonneg_left H3 (by norm_num)))
  let V := U ∪ Z
  have hV : V.Nonempty := hUne.mono Finset.subset_union_left
  let γ := V.min' hV
  have hminU (a : ℝ) (ha : a ∈ U) : γ ≤ a := V.min'_le _ (Finset.mem_union_left _ ha)
  have hminZ (b : ℝ) (hb : b ∈ Z) : γ ≤ b := V.min'_le _ (Finset.mem_union_right _ hb)
  rcases Finset.mem_union.mp (V.min'_mem hV) with hγ|hγ
  · apply chooseSide Z U hZ hU γ hγ hminZ hminU
    · intro a ha
      apply (hcol a ha).trans_eq
      exact Finset.sum_congr rfl fun b hb => hsym (hU hb) (hZ ha)
    · apply (hrow γ hγ).trans_eq
      exact Finset.sum_congr rfl fun b hb => hsym (hU hγ) (hZ hb)
  · exact chooseSide U Z hU hZ γ hγ hminU hminZ hrow (hcol γ hγ)

end
end OMA.KLL


namespace OMA.KLL
open Set Erdos143
open scoped BigOperators Classical
noncomputable section

/-- Positive rationals of bounded height, represented in the real vertex space.
Any representation with bounded numerator and denominator suffices. -/
def rationalVertex (X ρ : ℝ) : Prop := 1 ≤ ρ ∧
  ∃ u v : ℕ, 0 < v ∧ ρ*v=u ∧ max (u:ℝ) v ≤ X

/-- For each denominator, the numerators in lowest terms form a primitive set. -/
def primitiveNumerators (U : Finset ℝ) : Prop :=
  ∀ m n q : ℕ, 0 < q → m.Coprime q → n.Coprime q → (m:ℝ)/q ∈ U →
    (n:ℝ)/q ∈ U → m ∣ n → m=n

/-- Section 6's rational graph proposition, in cleared-denominator form.
The edge set can be any subset of the allowed pairs. -/
def RationalThirdWeightEstimate : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ X y z : ℝ, 3 ≤ X → 1 ≤ y → 1 ≤ z →
    ∀ U W : Finset ℝ, (∀ a ∈ U, rationalVertex X a) → (∀ b ∈ W, rationalVertex X b) →
    primitiveNumerators U → primitiveNumerators W → ∀ R : ℝ → ℝ → Prop,
    (∀ a ∈ U, ∀ b ∈ W, R a b → ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s.Coprime t ∧
      a*t=b*s ∧ y < t/b ∧ (t:ℝ)/b ≤ 2*y ∧ 1 < primeTail s t z) →
    (inducedEdgeMass R U W)^3 ≤ D*(y*Real.log X)^2*Real.exp (-4*z)*
      (reciprocalMass U*reciprocalMass W)^2

private def normalizeVertices (γ : ℝ) (S : Finset ℝ) := S.image (· / γ)

private lemma normalized_sum (S : Finset ℝ) {γ : ℝ} (hγ : γ ≠ 0) (f : ℝ → ℝ) :
    (∑ b ∈ normalizeVertices γ S, f b) = ∑ a ∈ S, f (a/γ) :=
  Finset.sum_image (fun _ _ _ _ h => (div_left_inj' hγ).mp h)

private lemma normalized_mass (S : Finset ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    reciprocalMass (normalizeVertices γ S) = γ*reciprocalMass S := by
  unfold reciprocalMass
  rw [normalized_sum S hγ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp [div_eq_mul_inv]

private lemma normalized_edgeMass (U W : Finset ℝ) {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ → ℝ → Prop) :
    inducedEdgeMass (fun a b => R (a*γ) (b*γ)) (normalizeVertices γ U) (normalizeVertices γ W) =
      γ^2*inducedEdgeMass R U W := by
  unfold inducedEdgeMass
  rw [normalized_sum U hγ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [normalized_sum W hγ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [div_mul_cancel₀ _ hγ]
  split_ifs <;> simp [div_eq_mul_inv]
  ring

private lemma normalized_primitive {A : Set ℝ} (hA : WellSeparatedSet A) {S : Finset ℝ}
    (hS : (↑S : Set ℝ) ⊆ A) {γ : ℝ} (hγ : 0 < γ) :
    primitiveNumerators (normalizeVertices γ S) := by
  intro m n q hq _ _ hm hn hd
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hm
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hn
  obtain ⟨k,hk⟩ := hd
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have e₁ := (div_eq_div_iff hγ.ne' hq').mp ea
  have e₂ := (div_eq_div_iff hγ.ne' hq').mp eb
  rw [hk,Nat.cast_mul] at e₂
  have he : b=k*a := by
    apply mul_right_cancel₀ hq'
    linear_combination e₂ - (k:ℝ)*e₁
  by_contra! hmn
  have hab : a ≠ b := by
    intro h
    rw [← h] at eb
    exact hmn (Nat.cast_injective ((div_left_inj' hq').mp (ea.symm.trans eb)))
  have hpos : 1 ≤ k := by
    by_contra! H
    have h0 : k=0 := by omega
    rw [h0,Nat.cast_zero,zero_mul] at he
    linarith [show 1 < b from hA.1 (hS hb)]
  have H := hA.2.2.2 a (hS ha) b (hS hb) hab k hpos
  rw [← he,sub_self,abs_zero] at H
  norm_num at H

theorem rooted_of_rationalThirdWeight (h : RationalThirdWeightEstimate) : RootedThirdWeightEstimate := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨36*D,by positivity,?_⟩
  intro A hA x hx i r hri U W hU hW γ hγ hV hZ
  have hγ1 := (hW hγ).2.1
  have hγ0 : 0 < γ := by linarith
  let R := exceptionalPair x i r
  let R' (a b : ℝ) := R (a*γ) (b*γ)
  have hv (a : ℝ) (ha : a ∈ U) : rationalVertex (x^3) (a/γ) := by
    obtain ⟨hmin,s,t,_,ht,_,he,hm,_⟩ := hV a ha
    refine ⟨(one_le_div hγ0).mpr hmin,s,t,ht,?_,hm⟩
    field_simp
    linarith only [he]
  have hpow : x^3 ≤ x^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hw (b : ℝ) (hb : b ∈ W) : rationalVertex (x^6) (b/γ) := by
    obtain ⟨hmin,a,ha,s,t,hs,ht,_,he,hm,_⟩ := hZ b hb
    obtain ⟨_,u,v,hv',hur,hmu⟩ := hv a ha
    refine ⟨(one_le_div hγ0).mpr hmin,u*t,v*s,Nat.mul_pos hv' hs,?_,?_⟩
    · have he' : a*v=(u:ℝ)*γ := by field_simp at hur; linarith only [hur]
      push_cast; field_simp
      linear_combination (t:ℝ)*he' - (v:ℝ)*he
    · push_cast
      have mulB {d e : ℝ} (hd : d ≤ x^3) (he : e ≤ x^3) (he0 : 0 ≤ e) : d*e ≤ x^6 := calc
        _ ≤ x^3*x^3 := mul_le_mul hd he he0 (by positivity)
        _ = _ := by ring
      exact max_le (mulB ((le_max_left ..).trans hmu) ((le_max_right ..).trans hm) (Nat.cast_nonneg _))
        (mulB ((le_max_right ..).trans hmu) ((le_max_left ..).trans hm) (Nat.cast_nonneg _))
  have hX : 3 ≤ x^6 := hx.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 1 ≤ 6))
  have H := h (x^6) (γ*(2:ℝ)^r) ((2:ℝ)^i) hX
    (one_le_mul_of_one_le_of_one_le hγ1 (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))
    (normalizeVertices γ U) (normalizeVertices γ W)
    (fun a ha => by
      obtain ⟨a,haU,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨h1,u,v,hv1,he,hm⟩ := hv a haU
      exact ⟨h1,u,v,hv1,he,hm.trans hpow⟩)
    (fun b hb => by obtain ⟨b,hbW,rfl⟩ := Finset.mem_image.mp hb; exact hw b hbW)
    (normalized_primitive hA (fun _ ha => (hU ha).1) hγ0)
    (normalized_primitive hA (fun _ hb => (hW hb).1) hγ0) R' (by
      intro a ha b hb hab
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb
      dsimp [R'] at hab
      rw [div_mul_cancel₀ _ hγ0.ne',div_mul_cancel₀ _ hγ0.ne'] at hab
      obtain ⟨s,t,hs,ht,hst,he,_,hl,hu,hp⟩ := hab
      have hscale : (t:ℝ)/(b/γ) = γ*(t/b) := by simp [div_eq_mul_inv,mul_comm,mul_assoc]
      refine ⟨s,t,hs,ht,hst,?_,?_,?_,hp⟩
      · field_simp; linarith only [he]
      · rw [hscale]; exact mul_lt_mul_of_pos_left hl hγ0
      · rw [hscale]; linarith only [mul_le_mul_of_nonneg_left hu hγ0.le])
  change (inducedEdgeMass (fun a b => R (a*γ) (b*γ)) _ _)^3 ≤ _ at H
  rw [normalized_edgeMass U W hγ0.ne',normalized_mass U hγ0.ne',
    normalized_mass W hγ0.ne',Real.log_pow] at H
  norm_num only [Nat.cast_ofNat] at H
  apply le_of_mul_le_mul_right (a := γ^6) _ (by positivity)
  linarith only [H]

end
end OMA.KLL

namespace OMA.KLL
open Set
open scoped BigOperators
noncomputable section

private lemma central_width (m : ℕ) :
    (2*m+1)*m.centralBinom^2 ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he := Nat.succ_mul_centralBinom_succ m
    have h : (2*m+3)*(2*m+1) ≤ 4*(m+1)^2 := by nlinarith
    apply Nat.le_of_mul_le_mul_left (c := (m+1)^2) _ (by positivity)
    calc
      _ = (2*m+3)*((m+1)*(m+1).centralBinom)^2 := by ring
      _ = (2*m+3)*(2*m+1) * (4*((2*m+1)*m.centralBinom^2)) := by rw [he]; ring
      _ ≤ (4*(m+1)^2)*(4*(16^m)) := by gcongr
      _ = _ := by rw [pow_succ]; ring

theorem middle_layer_width (m : ℕ) :
    (m+1)*(m.choose (m/2))^2 ≤ 4^m := by
  let k := m/2
  rcases (show m=2*k ∨ m=2*k+1 by dsimp [k]; omega) with he | he
  · change (m+1)*(m.choose k)^2 ≤ 4^m
    rw [he]
    simpa only [← Nat.centralBinom_eq_two_mul_choose,pow_mul,show (4:ℕ)^2=16 by decide] using central_width k
  · have H := central_width (k+1)
    have he' : (k+1).centralBinom = 2*(2*k+1).choose k := by
      rw [Nat.centralBinom_eq_two_mul_choose,show 2*(k+1)=2*k+1+1 by omega,Nat.choose_succ_succ]
      have hsym := Nat.choose_symm (show k ≤ 2*k+1 by omega)
      rw [show 2*k+1-k=k+1 by omega] at hsym
      rw [hsym, two_mul ((2*k+1).choose k)]
    rw [he',pow_succ 16] at H
    change (m+1)*(m.choose k)^2 ≤ 4^m
    rw [he,pow_succ 4,pow_mul,show (4:ℕ)^2=16 by decide]
    nlinarith only [H]

/-- Sperner's bound in §4 for the squarefree quotients of divisors from a
primitive family. P may be restricted to the small prime divisors of n. -/
theorem zz1x (S P : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hprim : ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a=b)
    (hd : ∀ a ∈ S, a ∣ n ∧ Squarefree (n/a) ∧ (n/a).primeFactors ⊆ P) :
    (P.card+1)*S.card^2 ≤ 4^P.card := by
  classical
  let code (a : ℕ) := P.attach.filter (fun p => p.val ∈ (n/a).primeFactors)
  have reflect (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (hsub : code a ⊆ code b) : a=b := by
    have h₁ := hd a ha
    have h₂ := hd b hb
    have sub : (n/a).primeFactors ⊆ (n/b).primeFactors := by
      intro p hp
      let p' : ↑P := ⟨p,h₁.2.2 hp⟩
      exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_attach _ p',hp⟩))).2
    have hdiv : n/a ∣ n/b := by
      rw [← Nat.prod_primeFactors_of_squarefree h₁.2.1,← Nat.prod_primeFactors_of_squarefree h₂.2.1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ sub
    obtain ⟨k,hk⟩ := hdiv
    have eq₁ := Nat.div_mul_cancel h₁.1
    have eq₂ := Nat.div_mul_cancel h₂.1
    have hpos : 0 < n/a := Nat.div_pos (Nat.le_of_dvd hn h₁.1) (Nat.pos_of_dvd_of_pos h₁.1 hn)
    have he : a=k*b := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← mul_assoc,← hk,eq₁,eq₂]
    exact (hprim b hb a ha ⟨k,by simpa [mul_comm] using he⟩).symm
  have ant : IsAntichain (fun u v : Finset (↑P) => u ⊆ v) (↑(S.image code) : Set (Finset (↑P))) := by
    intro A hA B hB hne hsub
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
    exact hne (congrArg code (reflect _ ha _ hb hsub))
  have H := ant.sperner
  rw [Finset.card_image_of_injOn (fun _ ha _ hb he => reflect _ ha _ hb he.subset),Fintype.card_coe] at H
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H 2)).trans (middle_layer_width P.card)

end
end OMA.KLL


namespace OMA.KLL
open Filter Set MeasureTheory
open scoped BigOperators Classical Topology
noncomputable section

def siftedPairs (a b : ℝ) (s t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (t*periodIndex a)).filter ((periodIndex a).Coprime ·)) ×ˢ
  ((Finset.Icc 1 (s*periodIndex a)).filter ((periodIndex b).Coprime ·))

def displacement (s t : ℕ) (p : ℕ × ℕ) : ℤ := (p.1:ℤ)*s - (p.2:ℤ)*t

def lineCount (a b : ℝ) (s t : ℕ) (j : ℤ) : ℕ :=
  ((siftedPairs a b s t).filter (fun p => displacement s t p=j)).card

def periodLength (a : ℝ) (t : ℕ) : ℝ := (t:ℝ)*periodIndex a*a

/-- The nonzero displacement contribution, with the zero-weight exterior
removed. The normalized window length is exactly one common sieve period. -/
def nonzeroLineMean (a b : ℝ) (s t : ℕ) : ℝ :=
  (∑ j ∈ ((siftedPairs a b s t).image (displacement s t)).filter
      (fun j : ℤ => j ≠ 0 ∧ |(j:ℝ)| < (t:ℝ)/b),
    (lineCount a b s t j:ℝ)*(1-|(j:ℝ)|/((t:ℝ)/b))) / periodLength a t

theorem pairMainTerm_eq_lines {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) {s t : ℕ}
    (ht : 0 < t) (he : a*t=b*s) :
    pairMainTerm a b = (lineCount a b s t 0 : ℝ)/periodLength a t + nonzeroLineMean a b s t := by
  let P := periodIndex a
  let U := siftedPairs a b s t
  let J := U.image (displacement s t)
  let R := (t:ℝ)/b
  have hR : 0 < R := div_pos (by exact_mod_cast ht) (by linarith)
  have hp : CommonPeriod a b (t*P,s*P) := by
    refine ⟨Nat.mul_pos ht (primorial_pos _),dvd_mul_left ..,
      (primorial_dvd_primorial (Nat.floor_mono hab)).trans (dvd_mul_left ..),?_⟩
    dsimp; push_cast; linear_combination (P:ℝ)*he
  have hm := rationalExcess_eq_tent (hb.trans hab) hb hp
  unfold rationalExcess at hm
  dsimp only at hm
  have main := sub_left_inj.mp hm
  have term (p : ℕ × ℕ) : |(p.1:ℝ)*a-p.2*b| = |(displacement s t p:ℝ)|/R := by
    rw [← abs_of_pos hR,← abs_div]
    congr 1
    apply (eq_div_iff hR.ne').mpr
    dsimp [R,displacement]
    push_cast
    field_simp
    linear_combination (p.1:ℝ)*he
  let f (j : ℤ) : ℝ := max (1-|(j:ℝ)|/R) 0
  have hs : roughTentSum a b (t*P) (s*P) = ∑ j ∈ J, (lineCount a b s t j:ℝ)*f j := by
    have H := Finset.sum_fiberwise_of_maps_to' (s := U) (t := J)
      (fun p hp => Finset.mem_image_of_mem (displacement s t) hp) f
    calc
      _ = ∑ p ∈ U, max (1-|(p.1:ℝ)*a-p.2*b|) 0 := (Finset.sum_product ..).symm
      _ = _ := by
        simp_rw [term]
        simpa only [Finset.sum_const,nsmul_eq_mul,lineCount,U] using H.symm
  have h0 : (∑ j ∈ J, if j=0 then (lineCount a b s t j:ℝ)*f j else 0) =
      lineCount a b s t 0 := by
    by_cases h : (0:ℤ) ∈ J
    · simp [Finset.sum_ite_eq',h,f]
    · have hg : lineCount a b s t 0 = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
        exact h (Finset.mem_image.mpr ⟨p,hp,hp'⟩)
      simp [Finset.sum_ite_eq',h,hg]
  have hsplit : (∑ j ∈ J, (lineCount a b s t j:ℝ)*f j) = lineCount a b s t 0 +
      ∑ j ∈ J.filter (fun j : ℤ => j≠0 ∧ |(j:ℝ)|<R),
        (lineCount a b s t j:ℝ)*(1-|(j:ℝ)|/R) := by
    rw [← h0,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j=0
    · simp [h]
    · by_cases h' : |(j:ℝ)| < R
      · simp [h,h',f,max_eq_left (sub_nonneg.mpr ((div_le_one hR).mpr h'.le))]
      · simp [h,h',f,max_eq_right (sub_nonpos.mpr ((one_le_div hR).mpr (le_of_not_gt h')))]
  rw [main,hs,hsplit,add_div]
  simp only [nonzeroLineMean,periodLength,J,U,P,R,Nat.cast_mul]

private theorem lineCount_zero_le_totient {a b : ℝ} {s t : ℕ}
    (hst : s.Coprime t) (ht : 0 < t) :
    lineCount a b s t 0 ≤ (periodIndex a).totient := by
  let P := periodIndex a
  let Z := (siftedPairs a b s t).filter (fun p => displacement s t p=0)
  let K := (Finset.Ico 1 (1+P)).filter (P.Coprime ·)
  have rep (p : ℕ × ℕ) (hp : p ∈ Z) :
      p.1/t ∈ K ∧ p.1=(p.1/t)*t ∧ p.2=(p.1/t)*s := by
    obtain ⟨hU,hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,_⟩ := Finset.mem_product.mp hU
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmin,hmax⟩ := Finset.mem_Icc.mp hm
    have hj' : p.1*s=p.2*t := by
      change _-_ = (0:ℤ) at hj
      exact_mod_cast sub_eq_zero.mp hj
    have hdiv : t ∣ p.1 := hst.symm.dvd_of_dvd_mul_right (hj' ▸ dvd_mul_left ..)
    have he := Nat.div_mul_cancel hdiv
    have hmax' : p.1/t ≤ P := Nat.le_of_mul_le_mul_right
      (by rw [he,mul_comm P]; exact hmax) ht
    have hmin' : 1 ≤ p.1/t := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero (by omega : p.1/t≤0),zero_mul] at he
      omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmin',by omega⟩,
      hc.of_dvd_right ⟨t,he.symm⟩⟩,he.symm,?_⟩
    apply Nat.eq_of_mul_eq_mul_right ht
    calc
      _ = p.1*s := hj'.symm
      _ = _ := by rw [mul_right_comm,he]
  have hcard := Finset.card_le_card_of_injOn (s := Z) (t := K) (fun p => p.1/t)
    (fun p hp => (rep p hp).1) (by
      intro p hp q hq he
      apply Prod.ext
      · exact (rep p hp).2.1.trans ((congrArg (· * t) he).trans (rep q hq).2.1.symm)
      · exact (rep p hp).2.2.trans ((congrArg (· * s) he).trans (rep q hq).2.2.symm))
  exact hcard.trans_eq (Nat.filter_coprime_Ico_eq_totient P 1)

/-- The entire zero displacement term of KLL §3.2 is paid for by the regular
error, with constant one. This also covers periods for which it vanishes. -/
theorem diagonal_line_le_regularPair {a b : ℝ} (hb : 2 ≤ b) (hab : b < a)
    {s t : ℕ} (ht : 1 < t) (hc : s.Coprime t) :
    (lineCount a b s t 0:ℝ)/periodLength a t ≤ regularPair a b := by
  have hreg := zz1a hb hab
  have ha0 : 0<a := by linarith
  have hbl := Real.log_pos (by linarith : 1<b)
  have hal := Real.log_pos (by linarith : 1<a)
  have ht0 : (0:ℝ)<t := Nat.cast_pos.mpr (by omega)
  have hp : (0:ℝ)<periodIndex a := Nat.cast_pos.mpr (primorial_pos _)
  by_cases hsmall : (t:ℝ) ≤ a
  · have H : lineCount a b s t 0 = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
      obtain ⟨hm,_⟩ := Finset.mem_product.mp hm
      obtain ⟨hm,hcop⟩ := Finset.mem_filter.mp hm
      have hr := (zz0b (by linarith : 1≤a) (Finset.mem_Icc.mp hm).1).mpr hcop
      have H := rough_ne_diagonal hc ht hsmall hr (n := p.2)
      apply H
      exact_mod_cast sub_eq_zero.mp he
    simpa only [H,Nat.cast_zero,zero_div] using hreg
  · calc
      _ ≤ ((periodIndex a).totient:ℝ)/periodLength a t :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (lineCount_zero_le_totient hc (by omega : 0 < t)))
          (by unfold periodLength; positivity)
      _ = kappa a/t := by unfold kappa periodLength; ring
      _ ≤ logWeight a/a := div_le_div₀ (by unfold logWeight; positivity)
        (zz0j (by linarith)) ha0 (le_of_not_ge hsmall)
      _ = logWeight a*logWeight b*(Real.log b/(a/b)) := by
        unfold logWeight
        field_simp
      _ ≤ _ := by
        unfold regularPair
        apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (one_div_nonneg.mpr (by linarith)))
        unfold logWeight
        positivity

/-- The remaining analytic inequalities involve only the nonzero integer
displacements. The counts and the sums defining them are finite. -/
abbrev NonzeroLineSieveBounds := RationalSieveBoundsFor
  (fun a b s t => nonzeroLineMean a b s t - kappa a*kappa b)

theorem rationalSieve_of_nonzeroLines (h : NonzeroLineSieveBounds) : RationalSieveBounds := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+1,by positivity,?_⟩
  intro a b s t hb hab hs ht hst he hR
  obtain ⟨hl,hw,hbnd⟩ := h a b s t hb hab hs ht hst he hR
  have hj := diagonal_line_le_regularPair hb hab ht hst
  have hmain := pairMainTerm_eq_lines (by linarith : 1≤b) hab.le (by omega : 0<t) he
  have hK : 0 ≤ kappa a*kappa b := mul_nonneg (zz0k (by linarith)) (zz0k (by linarith))
  unfold rationalExcess
  refine ⟨fun H => ?_,fun H => ?_,fun H i r hr1 hr2 hi1 hi2 => ?_⟩
  · nlinarith only [hmain,hl H,hj]
  · nlinarith only [hmain,hw H,hj,hK]
  · nlinarith only [hmain,hbnd H i r hr1 hr2 hi1 hi2,hj,
      mul_nonneg (show 0 ≤ ((i+1:ℝ)/(r+1)) by positivity) hK]

end
end OMA.KLL

namespace OMA.KLL
open Set
open scoped BigOperators Classical
noncomputable section

/-- Allowed residues for the two linear forms on displacement j. For primes
above b only the first form is sieved. -/
def lineResidues (a b : ℝ) (s t : ℕ) (u v j : ℤ) (p : ↑(Nat.primesLE ⌊a⌋₊)) :
    Finset (ZMod p.val) := by
  let : NeZero p.val := ⟨(Nat.prime_of_mem_primesLE p.property).ne_zero⟩
  exact Finset.univ.filter fun k =>
    (u:ZMod p.val)*j+t*k ≠ 0 ∧ ((p.val:ℝ) ≤ b → -(v:ZMod p.val)*j+s*k ≠ 0)

/-- A full-period sieve bound on every displacement. Reduction modulo all
primes in the period is injective on the simultaneous solutions, so the
product of local counts is an upper bound without a truncation error. -/
theorem lineCount_le_local_product {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a)
    {s t : ℕ} (ht : 0 < t) {u v : ℤ} (hbez : u*s + v*t = 1) (j : ℤ) :
    lineCount a b s t j ≤ ∏ p : ↑(Nat.primesLE ⌊a⌋₊), (lineResidues a b s t u v j p).card := by
  let P := periodIndex a
  let Z := (siftedPairs a b s t).filter (fun z => displacement s t z=j)
  let k (z : ℕ × ℕ) : ℤ := v*z.1+u*z.2
  have data (z : ↑Z) :
      (z.val.1:ℤ) = u*j+t*k z.val ∧ (z.val.2:ℤ) = -v*j+s*k z.val := by
    have he := (Finset.mem_filter.mp z.property).2
    change (z.val.1:ℤ)*s-z.val.2*t=j at he
    dsimp [k]
    constructor
    · linear_combination -(z.val.1:ℤ)*hbez+u*he
    · linear_combination -(z.val.2:ℤ)*hbez-v*he
  have grid (z : ↑Z) : 1 ≤ z.val.1 ∧ z.val.1 ≤ t*P ∧ Rough a z.val.1 ∧ Rough b z.val.2 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp z.property).1
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hn,hd⟩ := Finset.mem_filter.mp h₂
    obtain ⟨hmin,hmax⟩ := Finset.mem_Icc.mp hm
    exact ⟨hmin,hmax,(zz0b (hb.trans hab) hmin).mpr hc,
      (zz0b hb (Finset.mem_Icc.mp hn).1).mpr hd⟩
  let f (z : ↑Z) (p : ↑(Nat.primesLE ⌊a⌋₊)) : ↑(lineResidues a b s t u v j p) := by
    let : NeZero p.val := ⟨(Nat.prime_of_mem_primesLE p.property).ne_zero⟩
    refine ⟨((k z.val:ℤ):ZMod p.val),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · have he := congrArg (Int.cast : ℤ → ZMod p.val) (data z).1
      push_cast at he
      rw [← he]
      change ((z.val.1:ℕ):ZMod p.val) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (not_lt_of_ge ((Nat.cast_le.mpr (Nat.mem_primesLE.mp p.property).1).trans
        (Nat.floor_le (by linarith : 0 ≤ a)))) ((grid z).2.2.1.2 _ (Nat.prime_of_mem_primesLE p.property) h)
    · intro hp
      have he := congrArg (Int.cast : ℤ → ZMod p.val) (data z).2
      push_cast at he
      rw [← he]
      change ((z.val.2:ℕ):ZMod p.val) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => hp.not_gt ((grid z).2.2.2.2 _ (Nat.prime_of_mem_primesLE p.property) h)
  have inj : Function.Injective f := by
    intro z w he
    have H : (P:ℤ) ∣ k w.val-k z.val := by
      change (primorial ⌊a⌋₊:ℤ) ∣ _
      rw [primorial_eq_prod_primesLE,Nat.cast_prod]
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq hne
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne).isCoprime
      · intro p hp
        have he' := congrArg Subtype.val (congrFun he (⟨p,hp⟩ : ↑(Nat.primesLE ⌊a⌋₊)))
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he'
    obtain ⟨l,hl⟩ := H
    have htP : (0:ℤ) < (t:ℤ)*P := by exact_mod_cast Nat.mul_pos ht (primorial_pos _)
    have low (z : ↑Z) : (0:ℤ) < z.val.1 := by exact_mod_cast (grid z).1
    have high (z : ↑Z) : (z.val.1:ℤ) ≤ (t:ℤ)*P := by exact_mod_cast (grid z).2.1
    have he₁ : (w.val.1:ℤ)-z.val.1 = (t:ℤ)*P*l := by
      linear_combination (data w).1 - (data z).1 + (t:ℤ)*hl
    have hl0 : l=0 := by
      rcases lt_trichotomy l 0 with h|h|h
      · have hle : l ≤ -1 := by omega
        nlinarith only [mul_le_mul_of_nonneg_left hle htP.le,he₁,low w,high z]
      · exact h
      · have hle : 1 ≤ l := by omega
        nlinarith only [mul_le_mul_of_nonneg_left hle htP.le,he₁,low z,high w]
    have hk : k z.val=k w.val := by rw [hl0,mul_zero] at hl; omega
    apply Subtype.ext
    apply Prod.ext
    · exact_mod_cast ((data z).1.trans ((congrArg (fun v : ℤ => u*j+t*v) hk).trans (data w).1.symm))
    · exact_mod_cast ((data z).2.trans ((congrArg (fun k' : ℤ => -v*j+s*k') hk).trans (data w).2.symm))
  change Z.card ≤ _
  simpa only [Fintype.card_pi,Fintype.card_coe] using Fintype.card_le_of_injective f inj

end
end OMA.KLL


namespace OMA.KLL
open Set
open scoped BigOperators Classical
noncomputable section

private theorem linearForms_card {K : Type*} [Field K] [Fintype K] (S T U V J : K)
    (det : U*S+V*T=1) (both : Prop) :
    (Finset.univ.filter (fun k : K => U*J+T*k≠0 ∧ (both → -V*J+S*k≠0))).card =
    if T=0 then (if J=0 then 0 else if both then Fintype.card K-1 else Fintype.card K)
    else if ¬both then Fintype.card K-1
    else if S=0 then (if J=0 then 0 else Fintype.card K-1)
    else if J=0 then Fintype.card K-1 else Fintype.card K-2 := by
  classical
  let A := -(U*J)/T
  let B := (V*J)/S
  have left (hT : T ≠ 0) (k : K) : U*J+T*k ≠ 0 ↔ k ≠ A := by
    apply not_congr
    rw [eq_div_iff hT]
    constructor <;> intro H <;> linear_combination H
  have right (hS : S ≠ 0) (k : K) : -V*J+S*k ≠ 0 ↔ k ≠ B := by
    apply not_congr
    rw [eq_div_iff hS]
    constructor <;> intro H <;> linear_combination H
  have one (c : K) : (Finset.univ.filter (fun k : K => k≠c)).card=Fintype.card K-1 := by
    rw [show Finset.univ.filter (fun k : K => k≠c) = Finset.univ.erase c by ext; simp,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  by_cases hT : T=0
  · subst T
    simp only [mul_zero,add_zero] at det
    have hu : U ≠ 0 := left_ne_zero_of_mul_eq_one det
    have hs : S ≠ 0 := right_ne_zero_of_mul_eq_one det
    by_cases hj : J=0
    · simp [hj]
    by_cases hB : both
    · simpa [hu,hj,hB,← neg_mul,right hs] using one B
    · simp [hu,hj,hB]
  · by_cases hB : both
    · by_cases hS : S=0
      · subst S
        simp only [mul_zero,zero_add] at det
        have hv := left_ne_zero_of_mul_eq_one det
        by_cases hJ : J=0
        · simp [hB,hT,hJ]
        · simpa [hT,hB,hJ,hv,left hT] using one A
      · by_cases hJ : J=0
        · subst J
          simpa [hT,hB,hS] using one (0:K)
        · have hne : A ≠ B := by
            intro he
            have H := (div_eq_div_iff hT hS).mp he
            apply hJ
            linear_combination -H-J*det
          have he : Finset.univ.filter (fun k : K => k ≠ A ∧ k ≠ B) = (Finset.univ.erase A).erase B := by
            ext; simp [and_comm]
          simp only [hT,hB,hS,hJ,if_false,not_true_eq_false,true_implies,left hT,right hS,he]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
          omega
    · simpa [hB,hT,left hT] using one A

/-- Number of allowed residues at one prime, including local obstructions
that force an entire displacement line to be empty. -/
def localSieveCount (b : ℝ) (s t : ℕ) (j : ℤ) (p : ℕ) : ℕ :=
  if p ∣ t then (if (p:ℤ) ∣ j then 0 else if (p:ℝ) ≤ b then p-1 else p)
  else if ¬ (p:ℝ) ≤ b then p-1
  else if p ∣ s then (if (p:ℤ) ∣ j then 0 else p-1)
  else if (p:ℤ) ∣ j then p-1 else p-2

theorem lineResidues_card {a b : ℝ} {s t : ℕ} {u v : ℤ} (hbez : u*s+v*t=1)
    (j : ℤ) (p : ↑(Nat.primesLE ⌊a⌋₊)) :
    (lineResidues a b s t u v j p).card = localSieveCount b s t j p.val := by
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primesLE p.property⟩
  have hd := congrArg (Int.cast : ℤ → ZMod p.val) hbez
  push_cast at hd
  have H := linearForms_card (s:ZMod p.val) t u v j hd ((p.val:ℝ)≤b)
  simp only [lineResidues,localSieveCount,ZMod.natCast_eq_zero_iff,ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.card] at H ⊢
  convert H using 1
  congr 1
  ext k
  simp

theorem lineCount_le_sieve_product {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) {s t : ℕ}
    (ht : 0 < t) (hst : s.Coprime t) (j : ℤ) :
    lineCount a b s t j ≤ ∏ p ∈ Nat.primesLE ⌊a⌋₊, localSieveCount b s t j p := by
  obtain ⟨u,v,he⟩ := hst.isCoprime
  simpa only [lineResidues_card he,Finset.prod_coe_sort] using lineCount_le_local_product hb hab ht he j

/-- The explicit one-variable sum left by the local sieve. Its only index
is the displacement and all of its coefficients are elementary prime factors. -/
def sieveTentMean (a b : ℝ) (s t : ℕ) : ℝ :=
  let R := (t:ℝ)/b
  (∑ j ∈ (Finset.Icc (-⌈R⌉) ⌈R⌉).erase 0,
    (∏ p ∈ Nat.primesLE ⌊a⌋₊, (localSieveCount b s t j p:ℝ))*max (1-|(j:ℝ)|/R) 0) /
      periodLength a t

theorem nonzeroLineMean_le_sieveTent {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a)
    {s t : ℕ} (ht : 0 < t) (hst : s.Coprime t) :
    nonzeroLineMean a b s t ≤ sieveTentMean a b s t := by
  let R := (t:ℝ)/b
  have hR : 0 < R := div_pos (Nat.cast_pos.mpr ht) (by linarith)
  let J := ((siftedPairs a b s t).image (displacement s t)).filter
    (fun j : ℤ => j≠0 ∧ |(j:ℝ)|<R)
  let f (j : ℤ) := (∏ p ∈ Nat.primesLE ⌊a⌋₊, (localSieveCount b s t j p:ℝ))*max (1-|(j:ℝ)|/R) 0
  have hf (j : ℤ) : 0 ≤ f j := mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (le_max_right ..)
  have hsub : J ⊆ (Finset.Icc (-⌈R⌉) ⌈R⌉).erase 0 := by
    intro j hj
    obtain ⟨_,h0,habs⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl,hu⟩ := abs_lt.mp habs
    have hh := Int.le_ceil R
    exact Finset.mem_erase.mpr ⟨h0,Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (by linarith : -(⌈R⌉:ℝ) ≤ j), by exact_mod_cast (hu.le.trans hh)⟩⟩
  unfold nonzeroLineMean sieveTentMean
  apply div_le_div_of_nonneg_right _ (by
    unfold periodLength
    have hp := Nat.cast_nonneg (α := ℝ) (periodIndex a)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (by linarith))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun j _ _ => hf j))
  apply Finset.sum_le_sum
  intro j hj
  have ht' := (Finset.mem_filter.mp hj).2.2
  have hp : (lineCount a b s t j:ℝ) ≤ ∏ p ∈ Nat.primesLE ⌊a⌋₊, (localSieveCount b s t j p:ℝ) := by
    rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (lineCount_le_sieve_product hb hab ht hst j)
  have htri := sub_nonneg.mpr ((div_le_one hR).mpr ht'.le)
  dsimp only [f]
  rw [max_eq_left htri]
  exact mul_le_mul_of_nonneg_right hp htri

abbrev EulerSieveBounds := RationalSieveBoundsFor (fun a b s t => sieveTentMean a b s t - kappa a*kappa b)

theorem nonzeroLines_of_eulerSieve (h : EulerSieveBounds) : NonzeroLineSieveBounds := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro a b s t hb hab hs ht hst he hR
  obtain ⟨hl,hw,hbnd⟩ := h a b s t hb hab hs ht hst he hR
  have HH := sub_le_sub_right (nonzeroLineMean_le_sieveTent (by linarith : 1≤b)
    hab.le (by omega : 0<t) hst) (kappa a*kappa b)
  exact ⟨fun H => HH.trans (hl H),fun H => HH.trans (hw H),
    fun H i r h₁ h₂ h₃ h₄ => HH.trans (hbnd H i r h₁ h₂ h₃ h₄)⟩

end
end OMA.KLL

namespace OMA.KLL
open scoped Classical BigOperators
noncomputable section

/-- Twice the positive triangular sum with the primes of P excluded. -/
def siftedTent (P : Finset ℕ) (x : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if ∀ p ∈ P, ¬p ∣ n then 1-(n:ℝ)/x else 0

private lemma divisibility_reindex {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) (f : ℕ → ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (d ∣ ·), f n) =
      ∑ k ∈ Finset.Icc 1 ⌊x/(d:ℝ)⌋₊, f (d*k) := by
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hiff (n : ℕ) : d*n ≤ ⌊x⌋₊ ↔ n ≤ ⌊x/(d:ℝ)⌋₊ := by
    rw [Nat.le_floor_iff hx.le,Nat.le_floor_iff (div_pos hx hd').le,le_div_iff₀ hd',Nat.cast_mul,mul_comm]
  have hi : (Finset.Icc 1 ⌊x⌋₊).filter (d ∣ ·) =
      (Finset.Icc 1 ⌊x/(d:ℝ)⌋₊).image (fun k => d*k) := by
    ext n
    constructor
    · intro h
      obtain ⟨hm,⟨k,rfl⟩⟩ := Finset.mem_filter.mp h
      obtain ⟨hn,hx'⟩ := Finset.mem_Icc.mp hm
      have hk := Nat.pos_of_mul_pos_left hn
      exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,(hiff _).mp hx'⟩,rfl⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hpos,(hiff _).mpr hle⟩,
        dvd_mul_right ..⟩
  rw [hi,Finset.sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

private lemma siftedTent_empty {x : ℝ} (hx : 0 < x) : |siftedTent ∅ x-x| ≤ 1 := by
  have he : Finset.Icc 1 ⌊x⌋₊ = (Finset.range ⌊x⌋₊).image (·+1) := by
    ext m
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hm,hN⟩
      exact ⟨m-1,by omega,by omega⟩
    · rintro ⟨k,hk,rfl⟩; omega
  have H := fejer_sum_exact hx
  have hs : siftedTent ∅ x = x-1 + (x-⌊x⌋₊)*(1-(x-⌊x⌋₊))/x := by
    simpa [siftedTent,he,Finset.sum_image (f := fun j : ℕ => 1-(j:ℝ)/x)
      (fun _ _ _ _ h => Nat.add_right_cancel h)] using H
  rw [hs,abs_le]
  let y := x-(⌊x⌋₊:ℝ)
  have hy : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hx.le)
  have hy' : y ≤ 1 := by dsimp [y]; linarith [Nat.lt_floor_add_one x]
  have hyx : y ≤ x := sub_le_self _ (Nat.cast_nonneg _)
  have H1 : 0 ≤ y*(1-y)/x := div_nonneg (mul_nonneg hy (by linarith)) hx.le
  have H2 : y*(1-y)/x ≤ 1 := (div_le_one hx).mpr ((mul_le_of_le_one_right hy (by linarith)).trans hyx)
  dsimp [y] at H1 H2
  constructor <;> linarith

end
end OMA.KLL


namespace OMA.KLL
open scoped Classical BigOperators
noncomputable section

/-- A triangular average of prime factors having one value off the zero
residue and a possibly signed increment on it. -/
def weightedTent (P : Finset ℕ) (A B : ℕ → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (∏ p ∈ P, (A p + if p ∣ n then B p else 0))*(1-(n:ℝ)/x)

private lemma weightedTent_insert {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∉ P)
    (hP : ∀ q ∈ P, q.Prime) (A B : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    weightedTent (insert p P) A B x = A p*weightedTent P A B x+B p*weightedTent P A B (x/p) := by
  let f (n : ℕ) := (∏ q ∈ P, (A q + if q ∣ n then B q else 0))*(1-(n:ℝ)/x)
  have hsplit (n : ℕ) :
      (∏ q ∈ insert p P, (A q + if q ∣ n then B q else 0))*(1-(n:ℝ)/x) =
      A p*f n+B p*(if p ∣ n then f n else 0) := by
    rw [Finset.prod_insert hpP]
    dsimp only [f]
    split_ifs <;> ring
  have hf (k : ℕ) : f (p*k) = (∏ q ∈ P, (A q + if q ∣ k then B q else 0))*(1-(k:ℝ)/(x/p)) := by
    dsimp only [f]
    congr 1
    · apply Finset.prod_congr rfl
      intro q hq
      have hh : ¬ q ∣ p := fun h => hpP ((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp h ▸ hq)
      simp only [(hP q hq).dvd_mul,hh,false_or]
    · push_cast; field_simp
  unfold weightedTent
  simp_rw [hsplit,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,
    divisibility_reindex hp.pos hx f,hf]
  dsimp [f]; ring

/-- The sharp leading coefficient for a complete set of prime filters.
The absolute error is independent of the averaging length. -/
theorem weightedTent_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (A B : ℕ → ℝ) (x : ℝ)
    (hx : 0 < x) :
    |weightedTent P A B x - x*∏ p ∈ P, (A p+B p/p)| ≤ ∏ p ∈ P, (|A p|+|B p|) := by
  induction P using Finset.induction_on generalizing x with
  | empty => simpa [weightedTent,siftedTent] using siftedTent_empty hx
  | @insert p P hp ih =>
    have hq (q : ℕ) (hq : q ∈ P) := hP q (Finset.mem_insert_of_mem hq)
    have hpr := hP p (Finset.mem_insert_self ..)
    have h₁ := ih hq x hx
    have h₂ := ih hq (x/p) (div_pos hx (Nat.cast_pos.mpr hpr.pos))
    rw [weightedTent_insert hpr hp hq A B hx,Finset.prod_insert hp,Finset.prod_insert hp]
    let M := ∏ p ∈ P, (A p+B p/p)
    let E := ∏ p ∈ P, (|A p|+|B p|)
    change |A p*weightedTent P A B x+B p*weightedTent P A B (x/p)-x*((A p+B p/p)*M)| ≤ _
    rw [show A p*weightedTent P A B x+B p*weightedTent P A B (x/p)-x*((A p+B p/p)*M) =
      A p*(weightedTent P A B x-x*M)+B p*(weightedTent P A B (x/p)-(x/p)*M) by ring]
    apply (abs_add_le ..).trans
    simp only [abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

end
end OMA.KLL


namespace OMA.KLL
open Set
open scoped Classical BigOperators
noncomputable section

private lemma sum_symmetric_erase (N : ℕ) (f : ℤ → ℝ) (hf : ∀ n : ℕ, f (-(n:ℤ))=f n) :
    (∑ j ∈ (Finset.Icc (-(N:ℤ)) N).erase 0, f j) = 2*∑ n ∈ Finset.Icc 1 N, f n := by
  let S := Finset.Icc 1 N
  let pos := S.image ((↑) : ℕ → ℤ)
  let neg := S.image (fun n : ℕ => -(n:ℤ))
  have he : (Finset.Icc (-(N:ℤ)) N).erase 0 = pos ∪ neg := by
    ext j
    simp only [pos,neg,S,Finset.mem_union,Finset.mem_erase,Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨hj,hl,hu⟩
      rcases lt_or_gt_of_ne hj with h|h
      · right; exact ⟨(-j).toNat,by omega,by omega⟩
      · left; exact ⟨j.toNat,by omega,by omega⟩
    · rintro (⟨n,hn,rfl⟩|⟨n,hn,rfl⟩) <;> omega
  have hdis : Disjoint pos neg := by
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨m,hm,he⟩ := Finset.mem_image.mp h₂
    have h := (Finset.mem_Icc.mp hn).1
    omega
  rw [he,Finset.sum_union hdis]
  dsimp only [pos,neg]
  rw [Finset.sum_image (f := f) (g := ((↑) : ℕ → ℤ)) (fun _ _ _ _ he => by exact_mod_cast he), Finset.sum_image (f := f) (g := fun n : ℕ => -(n:ℤ)) (fun _ _ _ _ he => by exact_mod_cast neg_inj.mp he)]
  simp only [hf,two_mul,S]

def sieveBase (b : ℝ) (s t p : ℕ) : ℝ := localSieveCount b s t 1 p
def sieveIncrement (b : ℝ) (s t p : ℕ) : ℝ := (localSieveCount b s t 0 p:ℝ)-sieveBase b s t p

private lemma localSieveCount_eq {p : ℕ} (hp : p.Prime) (b : ℝ) (s t n : ℕ) :
    (localSieveCount b s t n p:ℝ) = sieveBase b s t p + if p ∣ n then sieveIncrement b s t p else 0 := by
  have hn : ¬(p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  simp only [sieveBase,sieveIncrement,localSieveCount,Int.natCast_dvd_natCast,dvd_zero,hn,
    if_false,if_true]
  split_ifs <;> ring

private theorem zz1l {a b : ℝ} (hb : 0 < b) {s t : ℕ} (ht : 0 < t) :
    sieveTentMean a b s t = weightedTent (Nat.primesLE ⌊a⌋₊) (sieveBase b s t)
      (sieveIncrement b s t) (t/b) / periodLength a t := by
  let R := (t:ℝ)/b
  have hR : 0 < R := div_pos (Nat.cast_pos.mpr ht) hb
  let F (j : ℤ) := (∏ p ∈ Nat.primesLE ⌊a⌋₊, (localSieveCount b s t j p:ℝ))*max (1-|(j:ℝ)|/R) 0
  have hsym (n : ℕ) : F (-(n:ℤ))=F n := by simp [F,localSieveCount]
  unfold sieveTentMean
  change (∑ j ∈ (Finset.Icc (-⌈R⌉) ⌈R⌉).erase 0, F j)/_ = _
  rw [← Int.natCast_ceil_eq_ceil hR.le,sum_symmetric_erase _ _ hsym]
  congr 1
  unfold weightedTent
  congr 1
  have he : ∑ n ∈ Finset.Icc 1 ⌈R⌉₊, F n = ∑ n ∈ Finset.Icc 1 ⌊R⌋₊, F n := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_le_ceil R))
    intro n hn hnot
    have hn' := (Finset.mem_Icc.mp hn).1
    have hgt : R < n := lt_of_not_ge (fun h => hnot (Finset.mem_Icc.mpr ⟨hn',Nat.le_floor h⟩))
    simp [F,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),max_eq_right (sub_nonpos.mpr ((one_le_div hR).mpr hgt.le))]
  rw [he]
  apply Finset.sum_congr rfl
  intro n hn
  have hle := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hR.le)
  dsimp only [F]
  simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),max_eq_left (sub_nonneg.mpr ((div_le_one hR).mpr hle))]
  congr 1
  exact Finset.prod_congr rfl fun p hp => localSieveCount_eq (Nat.prime_of_mem_primesLE hp) _ _ _ _

private lemma zz17 {p : ℕ} (hp : p.Prime) (b : ℝ) (s t : ℕ) :
    sieveBase b s t p+sieveIncrement b s t p/p =
      (p:ℝ)*(1-1/(p:ℝ))*(if (p:ℝ)≤b then 1-1/(p:ℝ) else 1) := by
  have hn : ¬(p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [sieveBase,sieveIncrement,localSieveCount,dvd_zero,hn,if_false,if_true]
  split_ifs <;> push_cast [Nat.cast_sub hp.two_le,Nat.cast_sub hp.one_le] <;> field_simp <;> ring

private lemma sieve_mean_product {a b : ℝ} (hab : b ≤ a) (s t : ℕ) :
    (∏ p ∈ Nat.primesLE ⌊a⌋₊, (sieveBase b s t p+sieveIncrement b s t p/p)) =
      (periodIndex a:ℝ) * (∏ p ∈ Nat.primesLE ⌊a⌋₊, (1-1/(p:ℝ))) *
        ∏ p ∈ Nat.primesLE ⌊b⌋₊, (1-1/(p:ℝ)) := by
  rw [Finset.prod_congr rfl (fun p hp => zz17 (Nat.prime_of_mem_primesLE hp) b s t),
    Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Nat.cast_prod,← primorial_eq_prod_primesLE]
  congr 1
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_,hp⟩,hx⟩
    exact ⟨Nat.le_floor hx,hp⟩
  · rintro ⟨hx,hp⟩
    have hb0 : 0≤b := by
      by_contra! hn
      rw [Nat.floor_of_nonpos hn.le] at hx
      exact hp.pos.not_ge hx
    exact ⟨⟨hx.trans (Nat.floor_mono hab),hp⟩,(Nat.cast_le.mpr hx).trans (Nat.floor_le hb0)⟩

theorem sieveTentMean_error {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {s t : ℕ} (ht : 0 < t) :
    |sieveTentMean a b s t-kappa a*kappa b| ≤
      (∏ p ∈ Nat.primesLE ⌊a⌋₊, (|sieveBase b s t p|+|sieveIncrement b s t p|))/periodLength a t := by
  have hp : 0 < periodLength a t := mul_pos (mul_pos (Nat.cast_pos.mpr ht)
    (Nat.cast_pos.mpr (primorial_pos _))) (hb.trans_le hab)
  have H := weightedTent_error (Nat.primesLE ⌊a⌋₊) (fun _ h => Nat.prime_of_mem_primesLE h)
    (sieveBase b s t) (sieveIncrement b s t) (t/b) (div_pos (Nat.cast_pos.mpr ht) hb)
  have hmain : ((t:ℝ)/b)*(∏ p ∈ Nat.primesLE ⌊a⌋₊, (sieveBase b s t p+sieveIncrement b s t p/p)) =
      (kappa a*kappa b)*periodLength a t := by
    rw [sieve_mean_product hab,zz0c,zz0c]
    simp only [one_div,periodLength]
    field_simp [(hb.trans_le hab).ne']
  rw [hmain] at H
  rw [zz1l hb ht]
  apply le_trans _ (div_le_div_of_nonneg_right H hp.le)
  rw [← abs_of_pos hp,← abs_div]
  rw [abs_of_pos hp,sub_div,mul_div_cancel_right₀ _ hp.ne']

end
end OMA.KLL


namespace OMA.KLL
open Set
open scoped Classical BigOperators
noncomputable section

private def badPrimes (a b : ℝ) (s t : ℕ) := (Nat.primesLE ⌊a⌋₊).filter
  (fun p => p ∣ t ∨ (p:ℝ)≤b ∧ p ∣ s)

private lemma sieve_local_error_factor {p : ℕ} (hp : p.Prime) (b : ℝ) (s t : ℕ) :
    |sieveBase b s t p|+|sieveIncrement b s t p| ≤
      (sieveBase b s t p+sieveIncrement b s t p/p)*
      ((if (p:ℝ)≤b then (p:ℝ)/(p-1) else 1)*
        (if p ∣ t ∨ (p:ℝ)≤b ∧ p ∣ s then 4 else 1)) := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hn : ¬(p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  have hmean : (p:ℝ)*(1-1/(p:ℝ))*(if (p:ℝ)≤b then 1-1/(p:ℝ) else 1)*
      (if (p:ℝ)≤b then (p:ℝ)/(p-1) else 1) = p-1 := by
    split_ifs <;> field_simp [(by linarith : (p:ℝ)-1 ≠ 0)]
  rw [zz17 hp,← mul_assoc,hmean]
  by_cases ht : p ∣ t <;> by_cases hb : (p:ℝ) ≤ b <;> by_cases hs : p ∣ s <;>
    simp [sieveBase,sieveIncrement,localSieveCount,ht,hb,hs,hn,Nat.cast_sub hp.one_le,
      Nat.cast_sub hp.two_le] <;> (try rw [abs_of_nonneg (by linarith)]) <;>
      (try rw [abs_of_nonneg (by linarith)]) <;> (try rw [abs_of_nonpos (by linarith)]) <;> linarith

private lemma inverse_prime_product_le {b : ℝ} (hb : 2≤b) :
    (∏ p ∈ Nat.primesLE ⌊b⌋₊, (p:ℝ)/(p-1)) ≤ b := by
  have ht (n : ℕ) : (∏ p ∈ Finset.Icc 2 (n+1), (p:ℝ)/(p-1)) = n+1 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show Finset.Icc 2 (n+1+1) = insert (n+1+1) (Finset.Icc 2 (n+1)) by ext; simp; omega,Finset.prod_insert
        (by simp : n+1+1 ∉ Finset.Icc 2 (n+1)),ih]
      push_cast; field_simp; ring
  let N := ⌊b⌋₊
  have hn : 2 ≤ N := Nat.le_floor (by simpa using hb)
  have hN : N-1+1=N := by omega
  calc
    _ ≤ ∏ p ∈ Finset.Icc 2 N, (p:ℝ)/(p-1) := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · exact fun p hp => Finset.mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primesLE hp).two_le,(Nat.mem_primesLE.mp hp).1⟩
      · intro p hp
        have hh : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp _
        have hh : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        exact (one_le_div (by linarith)).mpr (by linarith)
    _ = (N:ℝ) := by
      have H := ht (N-1)
      rw [hN,Nat.cast_sub (by omega : 1≤N)] at H
      linarith
    _ ≤ b := Nat.floor_le (by linarith)

private lemma sieve_mean_times_R {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {s t : ℕ} :
    ((t:ℝ)/b)*(∏ p ∈ Nat.primesLE ⌊a⌋₊, (sieveBase b s t p+sieveIncrement b s t p/p)) =
      (kappa a*kappa b)*periodLength a t := by
  rw [sieve_mean_product hab,zz0c,zz0c]
  simp only [one_div,periodLength]
  field_simp [(hb.trans_le hab).ne']

theorem sieveTentMean_error_relative {a b : ℝ} (hb : 2≤b) (hab : b ≤ a) {s t : ℕ} (ht : 0<t) :
    |sieveTentMean a b s t-kappa a*kappa b| ≤
      (kappa a*kappa b)*((4:ℝ)^(badPrimes a b s t).card*b/(t/b)) := by
  let P := Nat.primesLE ⌊a⌋₊
  let M (p : ℕ) := sieveBase b s t p+sieveIncrement b s t p/p
  let Y (p : ℕ) := if (p:ℝ)≤b then (p:ℝ)/(p-1) else 1
  let X (p : ℕ) : ℝ := if p ∣ t ∨ (p:ℝ)≤b ∧ p ∣ s then 4 else 1
  have hb0 : 0<b := by linarith
  have hR : 0 < (t:ℝ)/b := div_pos (Nat.cast_pos.mpr ht) hb0
  have hT : 0 < periodLength a t := mul_pos (mul_pos (Nat.cast_pos.mpr ht)
    (Nat.cast_pos.mpr (primorial_pos _))) (hb0.trans_le hab)
  have HX : (∏ p ∈ P, X p) = (4:ℝ)^(badPrimes a b s t).card := by
    simp only [X,← Finset.prod_filter,Finset.prod_const,badPrimes,P]
  have HY : (∏ p ∈ P,Y p) ≤ b := by
    have he : P.filter (fun p : ℕ => (p:ℝ)≤b) = Nat.primesLE ⌊b⌋₊ := by
      ext p
      simp only [P,Finset.mem_filter,Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨Nat.le_floor h,hp⟩
      · rintro ⟨hpx,hp⟩
        exact ⟨⟨hpx.trans (Nat.floor_mono hab),hp⟩,(Nat.cast_le.mpr hpx).trans (Nat.floor_le hb0.le)⟩
    simpa only [Y,← Finset.prod_filter,he] using inverse_prime_product_le hb
  have HM : 0 ≤ ∏ p ∈ P,M p := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hf : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    rw [show M p = _ from zz17 (Nat.prime_of_mem_primesLE hp) b s t]
    split_ifs <;> positivity
  have hfac : (∏ p ∈ P,(|sieveBase b s t p|+|sieveIncrement b s t p|)) ≤
      (∏ p ∈ P,M p) * ((∏ p ∈ P,Y p)*(∏ p ∈ P,X p)) := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => by positivity)
      (fun p hp => sieve_local_error_factor (Nat.prime_of_mem_primesLE hp) b s t)
  have H := (sieveTentMean_error hb0 hab (s := s) ht).trans
    (div_le_div_of_nonneg_right hfac hT.le)
  rw [HX] at H
  have H' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right HY (by positivity : 0 ≤ (4:ℝ)^(badPrimes a b s t).card)) HM
  apply H.trans
  apply (div_le_div_of_nonneg_right H' hT.le).trans_eq
  have He := sieve_mean_times_R hb0 hab (s := s) (t := t)
  change _*(∏ p ∈ P,M p)=_ at He
  rw [← mul_div_assoc,div_eq_div_iff hT.ne' hR.ne']
  linear_combination (b*(4:ℝ)^(badPrimes a b s t).card)*He

end
end OMA.KLL


namespace OMA.KLL
open Set
open scoped Classical BigOperators
noncomputable section

private theorem small_power_of_prime_count :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0<n → (4:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^(1/8:ℝ) := by
  let K : ℕ := 4^8
  refine ⟨(4:ℝ)^K,one_le_pow₀ (by norm_num),?_⟩
  intro n hn
  let S := n.primeFactors
  let f (p : ℕ) : ℝ := if p<K then 4 else 1
  have loc (p : ℕ) (hp : p ∈ S) : (4:ℝ) ≤ f p*(p:ℝ)^(1/8:ℝ) := by
    dsimp [f]
    split_ifs with h
    · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by exact_mod_cast
        (Nat.prime_of_mem_primeFactors hp).one_le) (by norm_num))
    · rw [one_mul]
      have hk : ((4:ℝ)^8) ≤ p := by exact_mod_cast (le_of_not_gt h)
      have H := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 4^8) hk (by norm_num : (0:ℝ)≤1/8)
      simpa only [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4),Nat.cast_ofNat,
        show (8:ℝ)*(1/8)=1 by norm_num,Real.rpow_one] using H
  have count : (S.filter (· < K)).card ≤ K := by
    have H : S.filter (· < K) ⊆ Finset.range K := fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card H
  have hprod : (∏ p ∈ S, (p:ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  calc
    _ = ∏ _ ∈ S, (4:ℝ) := by simp [S]
    _ ≤ ∏ p ∈ S, (f p*(p:ℝ)^(1/8:ℝ)) := Finset.prod_le_prod (fun _ _ => by norm_num) loc
    _ = (4:ℝ)^(S.filter (· < K)).card * (∏ p ∈ S,(p:ℝ))^(1/8:ℝ) := by
      rw [Finset.prod_mul_distrib,Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _]
      simp only [f,← Finset.prod_filter,Finset.prod_const]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) count) (Real.rpow_le_rpow
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod (by norm_num)) (by positivity) (by positivity)

private lemma large_bracket_decay :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : ℝ, 2≤b →
      b^3*(4:ℝ)^b ≤ D*(10:ℝ)^(b*(3/4:ℝ)) := by
  let δ := (3/4:ℝ)*Real.log 10-Real.log 4
  have hδ : 0<δ := by
    have H := Real.log_lt_log (by norm_num : (0:ℝ)<4^4) (by norm_num : (4:ℝ)^4<10^3)
    rw [Real.log_pow,Real.log_pow] at H
    norm_num only [Nat.cast_ofNat] at H
    dsimp [δ]; linarith
  refine ⟨6/δ^3,by positivity,fun b hb => ?_⟩
  have H := Real.pow_div_factorial_le_exp (δ*b) (mul_nonneg hδ.le (by linarith)) 3
  norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat] at H
  have H' : b^3 ≤ (6/δ^3)*Real.exp (δ*b) := by
    field_simp
    rw [mul_comm b δ]; nlinarith only [H]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10)]
  apply (mul_le_mul_of_nonneg_right H' (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp [δ]; ring

/-- The large-bracket estimate of §3.3. The constant is independent of
both spacings, including when the ratio has many prime factors. -/
theorem sieve_large_bracket :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a b : ℝ) (s t : ℕ), 2 ≤ b → b < a → 0 < s → 0 < t →
      a*t=b*s → min (a^2) ((10:ℝ)^b) ≤ t/b →
      sieveTentMean a b s t-kappa a*kappa b ≤ D*regularPair a b := by
  obtain ⟨C,hC,hpow⟩ := small_power_of_prime_count
  obtain ⟨D,hD,hdec⟩ := large_bracket_decay
  refine ⟨C*(2+D),by positivity,?_⟩
  intro a b s t hb hab hs ht he hbig
  let Q := badPrimes a b s t
  let R := (t:ℝ)/b
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := by linarith
  have hR : 0 < R := div_pos (Nat.cast_pos.mpr ht) hb0
  have hRa : R*a=s := by dsimp [R]; field_simp; linarith only [he]
  have hRb : R*b=t := div_mul_cancel₀ _ hb0.ne'
  have h1 : 1 ≤ R := by
    apply le_trans _ hbig
    exact le_min (by nlinarith [sq_nonneg (a-1)]) (Real.one_le_rpow (by norm_num) hb0.le)
  have hrel := (le_abs_self _).trans (sieveTentMean_error_relative hb hab.le (s := s) ht)
  let w := logWeight a*logWeight b
  have hla := Real.log_pos (by linarith : 1<a)
  have hlb := Real.log_pos (by linarith : 1<b)
  have hw : 0≤w := by unfold w logWeight; positivity
  have hK : kappa a*kappa b ≤ w := mul_le_mul (zz0j (by linarith))
    (zz0j (by linarith)) (zz0k hb0.le)
    (by unfold logWeight; positivity [Real.log_pos (by linarith : 1<a)])
  have base : sieveTentMean a b s t - kappa a*kappa b ≤ w*((4:ℝ)^Q.card*b/R) :=
    hrel.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  have reg1 : w/b ≤ regularPair a b := by
    unfold regularPair
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hw
    exact le_add_of_nonneg_right (by positivity [Real.log_pos (by linarith : 1<b)])
  have reg2 : w*(b/a) ≤ 2*regularPair a b := by
    have H := (Real.log_le_log (by norm_num : (0:ℝ)<2) hb).trans' Real.log_two_gt_d9.le
    have hlog : 1≤2*Real.log b := by linarith
    have H' := mul_le_mul_of_nonneg_right hlog (div_nonneg hb0.le ha0.le)
    have H'' : b/a ≤ 2*(1/b+Real.log b/(a/b)) := by
      rw [div_div_eq_mul_div]
      nlinarith only [H',show 0≤1/b by positivity,show Real.log b*b/a=Real.log b*(b/a) by ring]
    have H''' := mul_le_mul_of_nonneg_left H'' hw
    unfold regularPair; change w*(b/a) ≤ 2*(w*_); linarith
  have hregular := zz1a hb hab
  rcases min_le_iff.mp hbig with hlarge|hlarge
  · have hsub : Q ⊆ (s*t).primeFactors := by
      intro p hp
      obtain ⟨hp,hcond⟩ := Finset.mem_filter.mp hp
      apply Nat.mem_primeFactors.mpr
      refine ⟨Nat.prime_of_mem_primesLE hp,?_,(Nat.mul_pos hs ht).ne'⟩
      rcases hcond with h|⟨_,h⟩
      · exact h.trans (dvd_mul_left ..)
      · exact h.trans (dvd_mul_right ..)
    have hp := (pow_le_pow_right₀ (by norm_num : 1≤(4:ℝ)) (Finset.card_le_card hsub)).trans (hpow _ (Nat.mul_pos hs ht))
    have haR : a ≤ R := by nlinarith only [hlarge, mul_nonneg ha0.le (show 0≤a-1 by linarith)]
    have hst : ((s*t:ℕ):ℝ) ≤ R^3 := by
      push_cast; rw [← hRa,← hRb]
      calc
        _ = R^2*(a*b) := by ring
        _ ≤ R^2*R := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hab.le ha0.le).trans ((sq a).symm ▸ hlarge)) (sq_nonneg _)
        _ = _ := by ring
    have hpowR : ((s*t:ℕ):ℝ)^(1/8:ℝ) ≤ R^(1/2:ℝ) := calc
      _ ≤ (R^3)^(1/8:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hst (by norm_num)
      _ = R^((3:ℝ)*(1/8)) := (Real.rpow_natCast_mul hR.le 3 _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hroot : a ≤ R^(1/2:ℝ) := by
      have H := Real.rpow_le_rpow (sq_nonneg a) hlarge (by norm_num : (0:ℝ)≤1/2)
      simpa only [← Real.rpow_natCast_mul ha0.le,Nat.cast_ofNat,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] using H
    have hsq : R^(1/2:ℝ)*R^(1/2:ℝ)=R := by rw [← Real.rpow_add hR]; norm_num
    have hbnd : (4:ℝ)^Q.card*b/R ≤ C*(b/a) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hR ha0]
      have H := hp.trans (mul_le_mul_of_nonneg_left hpowR (by linarith))
      have HH := mul_le_mul H hroot ha0.le (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right HH hb0.le,congrArg (fun z : ℝ => C*b*z) hsq]
    have HB := base.trans (mul_le_mul_of_nonneg_left hbnd hw)
    nlinarith only [HB,mul_le_mul_of_nonneg_left reg2 (show 0≤C by linarith),mul_nonneg (mul_nonneg (by linarith : 0≤C) hD) hregular]
  · have hsub : Q ⊆ Nat.primesLE ⌊b⌋₊ ∪ t.primeFactors := by
      intro p hp
      obtain ⟨hp,hcond⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primesLE hp
      rcases hcond with h|⟨hb,_⟩
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,h,ht.ne'⟩)
      · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor hb,hpr⟩)
    have hc : (Nat.primesLE ⌊b⌋₊).card ≤ ⌊b⌋₊ := by
      have H : Nat.primesLE ⌊b⌋₊ ⊆ Finset.Icc 1 ⌊b⌋₊ := fun _ hp => Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE hp).one_le,(Nat.mem_primesLE.mp hp).1⟩
      simpa using Finset.card_le_card H
    have hq := (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right hc _))
    have h4 : (4:ℝ)^Q.card ≤ (4:ℝ)^b*(C*(t:ℝ)^(1/8:ℝ)) := calc
      _ ≤ (4:ℝ)^(⌊b⌋₊+t.primeFactors.card) := pow_le_pow_right₀ (by norm_num) hq
      _ ≤ _ := by
        rw [pow_add]
        exact mul_le_mul (by simpa only [Real.rpow_natCast] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(4:ℝ)) (Nat.floor_le hb0.le))
          (hpow _ ht) (by positivity) (by positivity)
    have hbr : b ≤ R := by
      have H := Real.add_one_le_exp (Real.log 10*b)
      have H' := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<10)).mpr (Real.exp_one_lt_three.trans (by norm_num))
      rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10)] at H
      nlinarith only [H,hlarge,mul_le_mul_of_nonneg_right H'.le hb0.le]
    have htR : (t:ℝ)^(1/8:ℝ) ≤ R^(1/4:ℝ) := by
      rw [← hRb]
      have H := Real.rpow_le_rpow (mul_nonneg hR.le hb0.le) (mul_le_mul_of_nonneg_left hbr hR.le)
        (by norm_num : (0:ℝ)≤1/8)
      rw [← sq,← Real.rpow_natCast_mul hR.le] at H
      norm_num at H
      exact H
    have hprod : b^2*(4:ℝ)^b ≤ D*R^(3/4:ℝ) := calc
      _ ≤ b^3*(4:ℝ)^b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1≤b) (by decide : 2≤3)) (by positivity)
      _ ≤ _ := (hdec b hb).trans (mul_le_mul_of_nonneg_left (by
        rw [Real.rpow_mul (by norm_num : (0:ℝ)≤10)]
        exact Real.rpow_le_rpow (by positivity) hlarge (by norm_num)) hD)
    have hsR : R^(3/4:ℝ)*R^(1/4:ℝ)=R := by rw [← Real.rpow_add hR]; norm_num
    have H₁ := mul_le_mul hprod htR (by positivity) (by positivity)
    have H₂ : (4:ℝ)^Q.card*b/R ≤ (C*D)/b := by
      rw [div_le_div_iff₀ hR hb0]
      nlinarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg b),
        mul_le_mul_of_nonneg_left H₁ (show 0≤C by linarith),congrArg (fun z => C*D*z) hsR]
    have H := base.trans (mul_le_mul_of_nonneg_left H₂ hw)
    rw [show w*(C*D/b) = C*D*(w/b) by ring] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left reg1 (mul_nonneg (by linarith : 0≤C) hD),
      mul_nonneg (show 0≤C by linarith) hregular]

end
end OMA.KLL


namespace OMA.KLL
open Filter
open scoped BigOperators Classical
noncomputable section

def primeRatio (p : ℕ) : ℝ := (p:ℝ)/(p-1)
def primeProduct (x : ℝ) : ℝ := ∏ p ∈ Nat.primesLE ⌊x⌋₊, primeRatio p

private lemma zz00 {p : ℕ} (hp : p.Prime) : 1 ≤ primeRatio p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact (one_le_div (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)

private lemma zz1o {p : ℕ} (hp : p.Prime) :
    (primeRatio p)⁻¹ = 1-(p:ℝ)⁻¹ := by
  unfold primeRatio
  field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]

theorem primeProduct_mono : Monotone primeProduct := by
  intro a b hab
  apply Finset.prod_le_prod_of_subset_of_one_le (Nat.primesLE_mono (Nat.floor_mono hab))
  · exact fun _ hp => zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE hp))
  · exact fun _ hp _ => zz00 (Nat.prime_of_mem_primesLE hp)

private lemma zz0h (x : ℝ) : 1 ≤ primeProduct x := Finset.one_le_prod
  (fun _ hp => zz00 (Nat.prime_of_mem_primesLE hp))

theorem zz0o :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, 1≤x → primeProduct x ≤ A*Real.log (2*x) := by
  obtain ⟨c,hc,h⟩ := sieve_product_lower (q := 2) (by decide)
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp h
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  let A := ((k₀:ℝ)+2)/(c*Real.log 2)
  refine ⟨max 1 A,le_max_left ..,?_⟩
  intro x hx
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  let m := k+1+k₀
  have hx' : x ≤ (2:ℝ)^m := hk'.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega))
  have hm : c ≤ m*(primeProduct ((2:ℝ)^m))⁻¹ := by
    have H := h₀ m (by dsimp [m]; omega)
    rw [primeProduct,← Finset.prod_inv_distrib]
    simp only [show (2:ℝ)^m=((2^m:ℕ):ℝ) by norm_cast, Nat.floor_natCast]
    convert H using 2
    apply Finset.prod_congr rfl
    exact fun _ hp => zz1o (Nat.prime_of_mem_primesLE hp)
  have hM : primeProduct ((2:ℝ)^m) ≤ m/c := by
    apply (le_div_iff₀ hc).mpr
    have hp := zero_lt_one.trans_le (zz0h ((2:ℝ)^m))
    rw [← div_eq_mul_inv,le_div_iff₀ hp] at hm
    linarith
  have hkl := Real.log_le_log (by positivity : (0:ℝ)<2^k) hk
  rw [Real.log_pow] at hkl
  have hlog := Real.log_nonneg hx
  have hx0 := zero_lt_one.trans_le hx
  have hmx : (m:ℝ)/c ≤ A*Real.log (2*x) := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    dsimp [A,m]; push_cast; field_simp
    nlinarith only [hkl,hlog,mul_nonneg (Nat.cast_nonneg (α := ℝ) k₀) hlog,hl.le]
  exact ((primeProduct_mono hx').trans (hM.trans hmx)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg (by linarith)))

theorem primeProduct_lower {x : ℝ} (hx : 1≤x) : Real.log (2*x) ≤ 2*primeProduct x := by
  have h1 := zz0h x
  have hx0 := zero_lt_one.trans_le hx
  rw [Real.log_mul (by norm_num) hx0.ne']
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rcases eq_or_lt_of_le hx with rfl|hx'
  · simp only [Real.log_one,add_zero]; linarith
  have H := zz0j hx'
  rw [zz0c,logWeight] at H
  have he : (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1-(p:ℝ)⁻¹)) = (primeProduct x)⁻¹ := by
    rw [primeProduct,← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ hp => (zz1o (Nat.prime_of_mem_primesLE hp)).symm
  rw [he] at H
  have hp := zero_lt_one.trans_le h1
  have hlog := Real.log_pos hx'
  field_simp at H
  linarith only [h2,h1,H]

end
end OMA.KLL


namespace OMA.KLL
open Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
noncomputable section

private def supportWeight (v : ℕ → ℝ) (Q : Finset ℕ) (n : ℕ) : ℝ :=
  if Disjoint n.primeFactors Q then ∏ p ∈ n.primeFactors, v p else 0

private lemma zz1h (v : ℕ → ℝ) (Q : Finset ℕ) (hv : ∀ p : ℕ, p.Prime → 0 ≤ v p) (n : ℕ) : 0 ≤ supportWeight v Q n := by
  unfold supportWeight
  split_ifs
  · exact Finset.prod_nonneg fun _ hp => hv _ (Nat.prime_of_mem_primeFactors hp)
  · rfl

private lemma supportWeight_mul (v : ℕ → ℝ) (Q : Finset ℕ) {m n : ℕ} (h : m.Coprime n) :
    supportWeight v Q (m*n) = supportWeight v Q m*supportWeight v Q n := by
  simp only [supportWeight,h.primeFactors_mul,Finset.prod_union h.disjoint_primeFactors,Finset.disjoint_union_left]
  split_ifs <;> simp_all

private abbrev sieveWeight := supportWeight primeRatio

private lemma sieveWeight_nonneg (Q : Finset ℕ) (n : ℕ) : 0 ≤ sieveWeight Q n :=
  zz1h _ Q (fun _ h => zero_le_one.trans (zz00 h)) n

private lemma sieveWeight_mul_primePow (Q : Finset ℕ) {m d : ℕ}
    (hm : 0 < m)
    (hd : IsPrimePow d) :
    sieveWeight Q (d*m) ≤ 2*sieveWeight Q m := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hd
  have hpos := pow_pos hp.pos k
  have hf : 0 ≤ ∏ q ∈ m.primeFactors, primeRatio q := Finset.prod_nonneg (fun _ h =>
    zero_le_one.trans (zz00 (Nat.prime_of_mem_primeFactors h)))
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hr : primeRatio p ≤ 2 := (div_le_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)
  simp only [sieveWeight,supportWeight,Nat.primeFactors_mul hpos.ne' hm.ne',Nat.primeFactors_prime_pow hk.ne' hp,
    Finset.singleton_union,Finset.disjoint_insert_left]
  split_ifs with h h' h'
  · by_cases hh : p ∈ m.primeFactors
    · rw [Finset.insert_eq_of_mem hh]; linarith
    · rw [Finset.prod_insert hh]; exact mul_le_mul_of_nonneg_right hr hf
  · exact False.elim (h' h.2)
  · positivity
  · simp

private lemma zz19 (v : ℕ → ℝ) (hv : ∀ p : ℕ, p.Prime → 0 ≤ v p) (Q : Finset ℕ) {x : ℝ} (_hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, supportWeight v Q n/n) ≤
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, if p ∈ Q then 1 else 1+v p/(p-1) := by
  let f (n : ℕ) := supportWeight v Q n/n
  have hf : f 1=1 := by simp [f,supportWeight]
  have hnon (n : ℕ) : 0≤f n := div_nonneg (zz1h v Q hv n) (Nat.cast_nonneg _)
  have hmul {m n : ℕ} (h : m.Coprime n) : f (m*n)=f m*f n := by
    dsimp only [f]
    rw [supportWeight_mul v Q h,Nat.cast_mul]; ring
  have hs (p : ℕ) (hp : p.Prime) : HasSum (fun j : ℕ => f (p^j))
      (if p ∈ Q then 1 else 1+v p/(p-1)) := by
    have hp' : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have H := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hp')
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one,Finset.sum_singleton,pow_zero,hf]
    have eq (j : ℕ) : f (p^(j+1)) = (if p ∈ Q then 0 else v p/p)*((p:ℝ)⁻¹)^j := by
      dsimp only [f,supportWeight]
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]
      simp only [Finset.disjoint_singleton_left,Finset.prod_singleton]
      split_ifs <;> push_cast <;> simp [pow_succ,div_eq_mul_inv,mul_assoc,mul_comm]
    simp_rw [eq]
    convert H.mul_left (if p ∈ Q then 0 else v p/p) using 1 <;> first | rfl | (split_ifs <;> field_simp [(by linarith : (p:ℝ)-1 ≠ 0)] <;> ring)
  have H := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf
    (fun h => hmul h) (fun {p} hp => (by
      simpa only [Real.norm_of_nonneg (hnon _)] using (hs p hp).summable)) (⌊x⌋₊+1)
  let I := Finset.Icc 1 ⌊x⌋₊
  let e : ↑I ↪ (⌊x⌋₊+1).smoothNumbers :=
    ⟨fun n => ⟨n.val,Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp n.2).1
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp n.2).2)⟩,fun _ _ h => Subtype.ext (congrArg (fun z : (⌊x⌋₊+1).smoothNumbers => z.val) h)⟩
  have HH := H.2.summable.sum_le_tsum (Finset.univ.map e) (fun n _ => hnon n.val)
  rw [H.2.tsum_eq, Finset.sum_map] at HH
  change (∑ n ∈ I, f n) ≤ _
  rw [← Finset.sum_attach]
  apply HH.trans_eq
  apply Finset.prod_congr rfl
  intro p hp
  exact (hs p (Nat.prime_of_mem_primesBelow hp)).tsum_eq

private lemma euler_harmonic_factor {p : ℕ} (hp : p.Prime) :
    1+primeRatio p/(p-1) ≤ primeRatio p * Real.exp (2/(p:ℝ)^2) := by
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have H := Real.add_one_le_exp (2/(p:ℝ)^2)
  have hs : 1+primeRatio p/(p-1) ≤ primeRatio p*(2/(p:ℝ)^2+1) := by
    have hpos : 0 < (p:ℝ)-1 := by linarith
    have eq : 1+primeRatio p/(p-1) = primeRatio p*(1/((p:ℝ)*(p-1))+1) := by
      unfold primeRatio; field_simp [hpos.ne']; ring
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (zz00 hp))
    apply add_le_add_left
    apply (div_le_div_iff₀ (mul_pos (by linarith) hpos) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤(p:ℝ) by linarith) (show 0≤(p:ℝ)-2 by linarith)]
  exact hs.trans (mul_le_mul_of_nonneg_left H (zero_le_one.trans (zz00 hp)))

private theorem harmonic_sieveWeight_le (Q : Finset ℕ) {x : ℝ} (hx : 1≤x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sieveWeight Q n/n) ≤
      Real.exp (2*(∑' n : ℕ, 1/(n:ℝ)^2)) * (∏ p ∈ Nat.primesLE ⌊x⌋₊ \ Q, primeRatio p) := by
  let P := Nat.primesLE ⌊x⌋₊
  apply (zz19 primeRatio (fun _ h => zero_le_one.trans (zz00 h)) Q hx).trans
  have eq : (∏ p ∈ P, if p∈Q then (1:ℝ) else 1+primeRatio p/(p-1)) =
      ∏ p ∈ P \ Q, (1+primeRatio p/(p-1)) := by
    rw [Finset.sdiff_eq_filter,Finset.prod_filter]; simp
  rw [eq]
  calc
    _ ≤ ∏ p ∈ P \ Q, Real.exp (2/(p:ℝ)^2)*primeRatio p := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpr := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
        have h2 : (2:ℝ)≤p := by exact_mod_cast hpr.two_le
        have hpos := zero_le_one.trans (zz00 hpr)
        exact add_nonneg zero_le_one (div_nonneg hpos (by linarith))
      · intro p hp
        simpa only [mul_comm] using euler_harmonic_factor (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun _ h =>
        zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp h).1))))
      apply Real.exp_le_exp.mpr
      have H := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).sum_le_tsum (P \ Q)
        (fun _ _ => by positivity)
      calc
        _ = 2*∑ p ∈ P \ Q, 1/(p:ℝ)^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left H (by norm_num)

end
end OMA.KLL


namespace OMA.KLL
open ArithmeticFunction
open scoped BigOperators Classical
noncomputable section

private lemma logarithmic_weight_moment (f : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hnon : ∀ n, 0 ≤ f n) (step : ∀ {m d : ℕ}, 0 < m → IsPrimePow d → f (d*m) ≤ K*f m) {x : ℝ} (hx : 1≤x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n*Real.log n) ≤
      (K*(Real.log 4+4))*x*∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n/n := by
  let I := Finset.Icc 1 ⌊x⌋₊
  have hx0 := zero_lt_one.trans_le hx
  have row (n : ℕ) (hn : n ∈ I) :
      f n*Real.log n = ∑ m ∈ I, if m ∣ n then f n*vonMangoldt (n/m) else 0 := by
    rw [← Finset.sum_filter,show I.filter (· ∣ n)=n.divisors by
      ext m
      have h1 := (Finset.mem_Icc.mp hn).1
      have h2 := (Finset.mem_Icc.mp hn).2
      simp only [I,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      · exact fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 h1,(Nat.le_of_dvd h1 h.1).trans h2⟩,h.1⟩,
      ← Finset.mul_sum,Nat.sum_div_divisors,ArithmeticFunction.vonMangoldt_sum]
  have col (m : ℕ) (hm : m ∈ I) :
      (∑ n ∈ I, if m ∣ n then f n*vonMangoldt (n/m) else 0) ≤ K*(Real.log 4+4)*x*(f m/m) := by
    have hm0 := (Finset.mem_Icc.mp hm).1
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm0
    rw [← Finset.sum_filter]
    change (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (m ∣ ·), _) ≤ _
    rw [divisibility_reindex hm0 hx0]
    simp only [Nat.mul_div_cancel_left _ hm0]
    let B := Finset.Icc 1 ⌊x/(m:ℝ)⌋₊
    have hΨ : (∑ d ∈ B, vonMangoldt d) ≤ (Real.log 4+4)*(x/m) := by
      apply le_trans _ (Chebyshev.psi_le_const_mul_self (div_nonneg hx0.le hm'.le))
      rw [Chebyshev.psi_eq_sum_Icc]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by decide))
        (fun _ _ _ => vonMangoldt_nonneg)
    calc
      (∑ d ∈ B, f (m*d)*vonMangoldt d) ≤ ∑ d ∈ B, (K*f m)*vonMangoldt d := by
        apply Finset.sum_le_sum
        intro d hd
        by_cases hpr : IsPrimePow d
        · exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm m d] using (step hm0 hpr)) vonMangoldt_nonneg
        · simp only [vonMangoldt_eq_zero_iff.mpr hpr,mul_zero,le_refl]
      _ = K*f m*(∑ d ∈ B, vonMangoldt d) := (Finset.mul_sum ..).symm
      _ ≤ K*f m*((Real.log 4+4)*(x/m)) :=
        mul_le_mul_of_nonneg_left hΨ (mul_nonneg hK (hnon m))
      _ = _ := by ring
  change (∑ n ∈ I, f n*Real.log n) ≤ _
  rw [Finset.sum_congr rfl row,Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum col

private theorem supportWeight_average (f : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hnon : ∀ n, 0 ≤ f n) (step : ∀ {m d : ℕ}, 0 < m → IsPrimePow d → f (d*m) ≤ K*f m) {x : ℝ} (hx : 1≤x) :
    Real.log (2*x)*(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) ≤
      (K*(Real.log 4+4)+2)*x*∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n/n := by
  let I := Finset.Icc 1 ⌊x⌋₊
  have H (n : ℕ) (hn : n ∈ I) : Real.log (2*x)*f n ≤ f n*Real.log n + 2*x*(f n/n) := by
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hx0 : 0<2*x := by linarith
    have HH := Real.log_le_sub_one_of_pos (div_pos hx0 hn')
    rw [Real.log_div hx0.ne' hn'.ne'] at HH
    have hh := mul_le_mul_of_nonneg_right HH (hnon n)
    nlinarith only [hh,hnon n,show (2*x/(n:ℝ))*f n=2*x*(f n/n) by ring]
  have HH := Finset.sum_le_sum H
  rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.mul_sum] at HH
  have hl := logarithmic_weight_moment f hK hnon step hx
  change (∑ n ∈ I, f n*Real.log n) ≤ _ at hl
  change _ ≤ (K*(Real.log 4+4)+2)*x*(∑ n ∈ I,f n/n)
  change _ ≤ (K*(Real.log 4+4))*x*(∑ n ∈ I,f n/n) at hl
  linarith only [HH,hl]

/-- The special multiplicative-function mean value required in §3.1(c).
The constant is absolute and Q can be any set of sieving primes. -/
theorem sieveWeight_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Finset ℕ) (x : ℝ), 1 ≤ x →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sieveWeight Q n) *
        (∏ p ∈ Nat.primesLE ⌊x⌋₊ ∩ Q, primeRatio p) ≤ C*x := by
  obtain ⟨A,hA,hA'⟩ := zz0o
  let B := Real.exp (2*(∑' n : ℕ,1/(n:ℝ)^2))
  let k := 2*(Real.log 4+4)+2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨k*B*A,by dsimp [B]; positivity,?_⟩
  intro Q x hx
  let P := Nat.primesLE ⌊x⌋₊
  let V := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sieveWeight Q n
  have H := supportWeight_average (sieveWeight Q) (by norm_num : (0:ℝ) ≤ 2)
    (sieveWeight_nonneg Q) (sieveWeight_mul_primePow Q) hx
  have HH := harmonic_sieveWeight_le Q hx
  change Real.log (2*x)*V ≤ k*x*_ at H
  change _ ≤ B*(∏ p ∈ P \ Q,primeRatio p) at HH
  have hZ : 0 ≤ ∏ p ∈ P ∩ Q, primeRatio p := Finset.prod_nonneg fun _ hp =>
    zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1))
  have he : (∏ p ∈ P \ Q, primeRatio p)*(∏ p ∈ P ∩ Q,primeRatio p)=primeProduct x := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr (by
      intro p hp hp'; exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hp').2)),
      Finset.sdiff_union_inter]
    rfl
  have H' := mul_le_mul_of_nonneg_right (H.trans (mul_le_mul_of_nonneg_left HH (by positivity))) hZ
  have hlog := Real.log_pos (show 1<2*x by linarith)
  apply le_of_mul_le_mul_left (a := Real.log (2*x)) _ hlog
  change Real.log (2*x)*(V*(∏ p ∈ P ∩ Q, primeRatio p)) ≤ Real.log (2*x)*(k*B*A*x)
  nlinarith only [H',mul_le_mul_of_nonneg_left (hA' x hx) (show 0 ≤ k*x*B by dsimp [B]; positivity),
    congrArg (fun z => k*x*B*z) he]

end
end OMA.KLL


namespace OMA.KLL
open Set
open scoped BigOperators Classical
noncomputable section

private lemma local_sieve_majorant {p : ℕ} (hp : p.Prime) (b : ℝ) (s t n : ℕ) :
    (localSieveCount b s t n p:ℝ) ≤ (sieveBase b s t p+sieveIncrement b s t p/p)*
      (if p ∣ t ∨ (p:ℝ)≤b ∧ p ∣ s then primeRatio p else 1)*
      (if p ∣ n then primeRatio p else 1) := by
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hp0 : (0:ℝ)<p := by linarith
  rw [zz17 hp]
  by_cases ht : p ∣ t <;> by_cases hb : (p:ℝ)≤b <;> by_cases hs : p ∣ s <;> by_cases hn : p ∣ n <;>
    simp [localSieveCount,Int.natCast_dvd_natCast,ht,hb,hs,hn,primeRatio,Nat.cast_sub hp.one_le,
      Nat.cast_sub hp.two_le] <;> field_simp [hpos,hp0] <;> nlinarith [sq_nonneg ((p:ℝ)-1)]

private lemma local_sieve_blocked {a b : ℝ} {s t p n : ℕ}
    (hp : p ∈ badPrimes a b s t) (hn : p ∣ n) : localSieveCount b s t n p = 0 := by
  obtain ⟨_,h⟩ := Finset.mem_filter.mp hp
  rcases h with h|⟨hb,hs⟩
  · simp [localSieveCount,h,Int.natCast_dvd_natCast,hn]
  · by_cases ht : p ∣ t <;> simp [localSieveCount,ht,hb,hs,Int.natCast_dvd_natCast,hn]

private lemma local_mean_nonneg {p : ℕ} (hp : p.Prime) (b : ℝ) (s t : ℕ) :
    0 ≤ sieveBase b s t p+sieveIncrement b s t p/p := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h := sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<p)).mpr hp'.le)
  rw [zz17 hp]
  split_ifs <;> positivity

private lemma local_product_le {a b : ℝ} {s t n : ℕ} (hn : 0 < n) :
    (∏ p ∈ Nat.primesLE ⌊a⌋₊, (localSieveCount b s t n p:ℝ)) ≤
      ((∏ p ∈ Nat.primesLE ⌊a⌋₊, (sieveBase b s t p+sieveIncrement b s t p/p))*
        ∏ p ∈ badPrimes a b s t, primeRatio p)*sieveWeight (badPrimes a b s t) n := by
  let P := Nat.primesLE ⌊a⌋₊
  let Q := badPrimes a b s t
  let M (p : ℕ) := sieveBase b s t p+sieveIncrement b s t p/p
  have hM : 0 ≤ ∏ p ∈ P, M p := Finset.prod_nonneg fun _ hp =>
    local_mean_nonneg (Nat.prime_of_mem_primesLE hp) .. 
  have hQ : 0 ≤ ∏ p ∈ Q, primeRatio p := Finset.prod_nonneg fun _ hp =>
    zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1))
  by_cases hdis : Disjoint n.primeFactors Q
  · change _ ≤ ((∏ p ∈ P,M p)*∏ p ∈ Q,primeRatio p)*_
    rw [sieveWeight,supportWeight,if_pos hdis]
    let Y (p : ℕ) := if p ∣ t ∨ (p:ℝ)≤b ∧ p ∣ s then primeRatio p else 1
    let Z (p : ℕ) := if p ∣ n then primeRatio p else 1
    have hY : ∏ p ∈ P,Y p = ∏ p ∈ Q,primeRatio p := by simp only [Y,Q,badPrimes,P,Finset.prod_filter]
    have hZ : (∏ p ∈ P,Z p) ≤ ∏ p ∈ n.primeFactors, primeRatio p := by
      dsimp only [Z]
      rw [← Finset.prod_filter]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro p hp
        obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp,hd,hn.ne'⟩
      · intro p hp
        exact zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1))
      · exact fun _ hp _ => zz00 (Nat.prime_of_mem_primeFactors hp)
    calc
      _ ≤ ∏ p ∈ P, M p*Y p*Z p := Finset.prod_le_prod (fun _ _ => by positivity)
        (fun _ hp => local_sieve_majorant (Nat.prime_of_mem_primesLE hp) ..)
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,hY]
        exact mul_le_mul_of_nonneg_left hZ (mul_nonneg hM hQ)
  · obtain ⟨p,hp,hq⟩ := Finset.not_disjoint_iff.mp hdis
    have hpP := (Finset.mem_filter.mp hq).1
    have hzero := local_sieve_blocked hq (Nat.dvd_of_mem_primeFactors hp)
    have H : (∏ p ∈ P,(localSieveCount b s t n p:ℝ))=0 := Finset.prod_eq_zero hpP (by simp [hzero])
    change (∏ p ∈ P,_) ≤ _*sieveWeight Q n
    rw [H,sieveWeight,supportWeight,if_neg hdis,mul_zero]

/-- The uniform crude rational sieve estimate. Only exceptional primes above
the displacement range survive the multiplicative-function average. -/
theorem crude_sieveTent :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ) (s t : ℕ), 2 ≤ b → b ≤ a → 0 < t → 1 ≤ t/b →
      sieveTentMean a b s t ≤ C*(kappa a*kappa b)*
        ∏ p ∈ badPrimes a b s t \ Nat.primesLE ⌊(t:ℝ)/b⌋₊, primeRatio p := by
  obtain ⟨C,hC,h⟩ := sieveWeight_count
  refine ⟨2*C,by positivity,?_⟩
  intro a b s t hb hab ht hR
  let R := (t:ℝ)/b
  let Q := badPrimes a b s t
  let P := Nat.primesLE ⌊a⌋₊
  let I := Finset.Icc 1 ⌊R⌋₊
  let M := ∏ p ∈ P,(sieveBase b s t p+sieveIncrement b s t p/p)
  let E := Q \ Nat.primesLE ⌊R⌋₊
  let J := Nat.primesLE ⌊R⌋₊ ∩ Q
  let prod (S : Finset ℕ) := ∏ p ∈ S,primeRatio p
  have hM : 0 ≤ M := Finset.prod_nonneg fun _ hp => local_mean_nonneg (Nat.prime_of_mem_primesLE hp) ..
  have hQ (S : Finset ℕ) (hS : S ⊆ Q) : 0 ≤ prod S := Finset.prod_nonneg fun _ hp =>
    zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (hS hp)).1))
  have hprod : prod Q = prod E*prod J := by
    dsimp only [prod,E,J]
    rw [Finset.inter_comm,← Finset.prod_union (Finset.disjoint_left.mpr (by
      intro p hp hp'; exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hp').2)),Finset.sdiff_union_inter]
  have ht' : 0 < periodLength a t := mul_pos (mul_pos (Nat.cast_pos.mpr ht)
    (Nat.cast_pos.mpr (primorial_pos _))) (by linarith)
  have H := h Q R hR
  change (∑ n ∈ I,sieveWeight Q n)*prod J ≤ C*R at H
  have G := mul_le_mul_of_nonneg_left H (mul_nonneg hM (hQ E Finset.sdiff_subset))
  have row (n : ℕ) (hn : n ∈ I) :
      (∏ p ∈ P,(sieveBase b s t p+if p ∣ n then sieveIncrement b s t p else 0))*
        (1-(n:ℝ)/R) ≤ (M*prod Q)*sieveWeight Q n := by
    rw [Finset.prod_congr rfl (fun p hp => (localSieveCount_eq (Nat.prime_of_mem_primesLE hp) b s t n).symm)]
    apply (mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => by positivity)) _).trans
      (local_product_le (Finset.mem_Icc.mp hn).1)
    exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hR))
  have HH := Finset.sum_le_sum row
  rw [← Finset.mul_sum,hprod] at HH
  rw [zz1l (by linarith : 0<b) ht]
  apply (div_le_iff₀ ht').mpr
  have HM := sieve_mean_times_R (s := s) (t := t) (by linarith : 0<b) hab
  change R*M = _ at HM
  unfold weightedTent
  change 2*(∑ n ∈ I, (∏ p ∈ P, _)*(1-(n:ℝ)/R)) ≤ 2*C*(kappa a*kappa b)*prod E*periodLength a t
  nlinarith only [HH,G,congrArg (fun z => C*prod E*z) HM]

end
end OMA.KLL


namespace OMA.KLL
open Set
open scoped BigOperators Classical
noncomputable section

private lemma bad_subset_primeFactors {a b : ℝ} {s t : ℕ} (hs : 0<s) (ht : 0<t) :
    badPrimes a b s t ⊆ (s*t).primeFactors := by
  intro p hp
  obtain ⟨hp,hcond⟩ := Finset.mem_filter.mp hp
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp,?_,(Nat.mul_pos hs ht).ne'⟩
  rcases hcond with h|⟨_,h⟩
  · exact h.trans (dvd_mul_left ..)
  · exact h.trans (dvd_mul_right ..)

private lemma primeRatio_le_exp {p : ℕ} (hp : p.Prime) :
    primeRatio p ≤ Real.exp (2/(p:ℝ)) := by
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  apply le_trans _ (Real.add_one_le_exp _)
  unfold primeRatio
  apply (div_le_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr
  field_simp
  nlinarith

private lemma tail_product {s t : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ (s*t).primeFactors)
    {z : ℝ} (_hz : 0 ≤ z) (h : primeTail s t z ≤ 1) :
    (∏ p ∈ Q \ Nat.primesLE ⌊z⌋₊, primeRatio p) ≤ Real.exp 2 := by
  let E := Q \ Nat.primesLE ⌊z⌋₊
  have hsub : E ⊆ (s*t).primeFactors.filter (fun p : ℕ => z<(p:ℝ)) := by
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
    apply Finset.mem_filter.mpr ⟨hQ hp,?_⟩
    exact lt_of_not_ge fun hh => hn (Nat.mem_primesLE.mpr ⟨Nat.le_floor hh,Nat.prime_of_mem_primeFactors (hQ hp)⟩)
  have H : (∑ p ∈ E, 1/(p:ℝ)) ≤ primeTail s t z := Finset.sum_le_sum_of_subset_of_nonneg
    hsub (fun _ _ _ => by positivity)
  calc
    _ ≤ ∏ p ∈ E, Real.exp (2/(p:ℝ)) := Finset.prod_le_prod
      (fun p hp => zero_le_one.trans (zz00 (Nat.prime_of_mem_primeFactors (hQ (Finset.mem_sdiff.mp hp).1))))
      (fun p hp => primeRatio_le_exp (Nat.prime_of_mem_primeFactors (hQ (Finset.mem_sdiff.mp hp).1)))
    _ = Real.exp (2*∑ p ∈ E,1/(p:ℝ)) := by
      rw [← Real.exp_sum,Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private lemma split_tail_product {s t : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ (s*t).primeFactors)
    {R z : ℝ} (hR : 1≤R) (hRz : R ≤ z) (hz : primeTail s t z ≤ 1) :
    (∏ p ∈ Q \ Nat.primesLE ⌊R⌋₊, primeRatio p) ≤
      Real.exp 2*(primeProduct z/primeProduct R) := by
  let P := Nat.primesLE ⌊R⌋₊
  let Z := Nat.primesLE ⌊z⌋₊
  have hP : P ⊆ Z := Nat.primesLE_mono (Nat.floor_mono hRz)
  have hsub : Q \ P ⊆ (Q \ Z) ∪ (Z \ P) := by
    intro p hp
    obtain ⟨hq,hn⟩ := Finset.mem_sdiff.mp hp
    by_cases hz : p∈Z
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz,hn⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq,hz⟩)
  have hpr (p : ℕ) (hp : p ∈ (Q \ Z) ∪ (Z \ P)) : p.Prime := by
    rcases Finset.mem_union.mp hp with h|h
    · exact Nat.prime_of_mem_primeFactors (hQ (Finset.mem_sdiff.mp h).1)
    · exact Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp h).1
  have H := Finset.prod_le_prod_of_subset_of_one_le (f := primeRatio) hsub
    (fun p hp => zero_le_one.trans (zz00 (hpr p (hsub hp))))
    (fun p hp _ => zz00 (hpr p hp))
  rw [Finset.prod_union (Finset.disjoint_left.mpr (by intro p hp hp'; exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hp').1))] at H
  apply H.trans
  have he : (∏ p ∈ Z \ P, primeRatio p) = primeProduct z/primeProduct R := by
    apply (eq_div_iff (zero_lt_one.trans_le (zz0h R)).ne').mpr
    exact Finset.prod_sdiff hP
  rw [he]
  exact mul_le_mul_of_nonneg_right (tail_product hQ (zero_le_one.trans (hR.trans hRz)) hz)
    (div_nonneg (zero_le_one.trans (zz0h z)) (zero_le_one.trans (zz0h R)))

/-- KLL §3.3: the large-bracket, typical and exceptional estimates for the
explicit rational sieve. -/
theorem eulerSieveBounds : EulerSieveBounds := by
  obtain ⟨D,hD,hlarge⟩ := sieve_large_bracket
  obtain ⟨C,hC,hcrude⟩ := crude_sieveTent
  obtain ⟨A,hA,hupper⟩ := zz0o
  let B := C*Real.exp 2
  let K := D+B*(1+4*A)
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro a b s t hb hab hs ht _hst he hR
  let R := (t:ℝ)/b
  let Q := badPrimes a b s t
  let k := kappa a*kappa b
  have hk : 0≤k := mul_nonneg (zz0k (by linarith)) (zz0k (by linarith))
  have hreg := zz1a hb hab
  have hE := hcrude a b s t hb hab.le (by omega) hR.le
  change sieveTentMean a b s t ≤ C*k*(∏ p ∈ Q \ Nat.primesLE ⌊R⌋₊, primeRatio p) at hE
  have hQ : Q ⊆ (s*t).primeFactors := bad_subset_primeFactors hs (by omega)
  have hKD : D ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hB (show 0≤1+4*A by linarith)]
  have hKB : B ≤ K := by dsimp [K]; nlinarith only [hD,mul_nonneg hB (zero_le_one.trans hA)]
  have hK4 : B*(4*A) ≤ K := by dsimp [K]; linarith
  refine ⟨fun H => (hlarge a b s t hb hab hs (by omega) he H).trans
    (mul_le_mul_of_nonneg_right hKD hreg),?_,?_⟩
  · intro hL
    have hh := hE.trans (mul_le_mul_of_nonneg_left (tail_product hQ (zero_le_one.trans hR.le) hL)
      (mul_nonneg hC hk))
    change sieveTentMean a b s t-k ≤ K*(regularPair a b+k)
    dsimp only [B] at hKB
    nlinarith only [hh,hk,mul_le_mul_of_nonneg_right hKB hk,mul_nonneg hK hreg]
  · intro hL i r hr1 hr2 _hi1 hi2
    let z : ℝ := 2^(i+1)
    have hRz : R ≤ z := le_of_not_gt fun hz => (hL.trans_le ((primeTail_antitone s t) hz.le)).not_ge hi2
    have htail := split_tail_product hQ hR.le hRz hi2
    have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hzlog : Real.log (2*z) = ((i:ℝ)+2)*Real.log 2 := by
      dsimp [z]; rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; push_cast; ring
    have hlogR : ((r:ℝ)+1)*Real.log 2 ≤ Real.log (2*R) := by
      have H := Real.log_le_log (by positivity : 0<(2:ℝ)^r) hr1.le
      rw [Real.log_pow] at H
      rw [Real.log_mul (by norm_num) (show R≠0 from (zero_lt_one.trans hR).ne')]
      linarith
    have hh : primeProduct z/primeProduct R ≤ 4*A*(((i:ℝ)+1)/(r+1)) := by
      have hu := hupper z (hR.le.trans hRz)
      rw [hzlog] at hu
      have hl := hlogR.trans (primeProduct_lower hR.le)
      apply (div_le_iff₀ (zero_lt_one.trans_le (zz0h R))).mpr
      rw [show 4*A*(((i:ℝ)+1)/(r+1))*primeProduct R = (4*A*((i:ℝ)+1)*primeProduct R)/(r+1) by ring]
      apply (le_div_iff₀ (by positivity)).mpr
      have H₁ := mul_le_mul_of_nonneg_right hu (show 0≤(r:ℝ)+1 by positivity)
      have H₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ A*((i:ℝ)+2) by positivity)
      nlinarith only [H₁,H₂,mul_nonneg (mul_nonneg (show 0≤A by linarith) (Nat.cast_nonneg (α := ℝ) i))
        (zero_le_one.trans (zz0h R))]
    have H := hE.trans (mul_le_mul_of_nonneg_left (htail.trans
      (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)) (mul_nonneg hC hk))
    change sieveTentMean a b s t-k ≤ K*(regularPair a b+(((i:ℝ)+1)/(r+1))*k)
    have hmul : 0 ≤ (((i:ℝ)+1)/(r+1)*k) := by positivity
    dsimp only [B] at hK4
    nlinarith only [H,hk,mul_nonneg hK hreg,mul_le_mul_of_nonneg_right hK4 hmul]

/-- The unconditional average bilinear overlap bound for every admissible
family of blocks. -/
theorem zz20 : BilinearOverlapEstimate :=
  zz23 (rationalSieve_of_nonzeroLines (nonzeroLines_of_eulerSieve eulerSieveBounds))

end
end OMA.KLL

open OMA.KLL in
theorem OMA.zz1b (h : ExceptionalPairEstimate) : type_of% @Erdos143.erdos_143.parts.i :=
  OMA.solution_of_remaining h zz20

open OMA.KLL in
theorem OMA.zz0x (h : RationalThirdWeightEstimate) :
    type_of% @Erdos143.erdos_143.parts.i :=
  OMA.zz1b (zz28
    (fourthWeight_of_rooted (rooted_of_rationalThirdWeight h)))


namespace OMA.KLL
open scoped Classical BigOperators
noncomputable section

/-- The normalized form of theta-maximality on induced vertex subsets, for
the reciprocal vertex weights used by the rational graph proposition. -/
def thetaMaximal (θ : ℝ) (R : ℝ → ℝ → Prop) (U W : Finset ℝ) : Prop :=
  ∀ V ⊆ U, ∀ Z ⊆ W, (inducedEdgeMass R V Z / inducedEdgeMass R U W)^θ ≤
    ((reciprocalMass V/reciprocalMass U)*(reciprocalMass Z/reciprocalMass W))^(θ-1)

private lemma maximal_mass_fraction {θ E F v w : ℝ} (hθ : 1<θ) (hE : 0<E)
    (hF : 0≤F) (hv : 0≤v) (hw : 0≤w)
    (h : (F/E)^θ ≤ (v*w)^(θ-1)) :
    F/E ≤ (v*w)^(1-1/θ) := by
  have ht := zero_lt_one.trans hθ
  have H := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hF hE.le) _) h
    (inv_pos.mpr ht).le
  rw [← Real.rpow_mul (div_nonneg hF hE.le),mul_inv_cancel₀ ht.ne',Real.rpow_one,
    ← Real.rpow_mul (mul_nonneg hv hw),show (θ-1)*θ⁻¹=1-1/θ by field_simp] at H
  exact H

/-- KLL §5, few edges between two small vertex sets. -/
theorem maximal_smallSetEdges {θ η : ℝ} (hθ : 1<θ) (hη : 0 ≤ η)
    {R : ℝ → ℝ → Prop} {U W V Z : Finset ℝ} (hmax : thetaMaximal θ R U W)
    (hV : V ⊆ U) (hZ : Z ⊆ W) (hU : ∀ a ∈ U, 0<a) (hW : ∀ b ∈ W, 0<b)
    (hE : 0 < inducedEdgeMass R U W) (hsmallV : reciprocalMass V ≤ η*reciprocalMass U)
    (hsmallZ : reciprocalMass Z ≤ η*reciprocalMass W) :
    inducedEdgeMass R V Z ≤ η^(2-2/θ)*inducedEdgeMass R U W := by
  have nonemptyU : U.Nonempty := by by_contra! hh; simp [inducedEdgeMass,hh] at hE
  have nonemptyW : W.Nonempty := by by_contra! hh; simp [inducedEdgeMass,hh] at hE
  have u : 0 < reciprocalMass U := Finset.sum_pos (fun a ha => one_div_pos.mpr (hU a ha)) nonemptyU
  have w : 0 < reciprocalMass W := Finset.sum_pos (fun b hb => one_div_pos.mpr (hW b hb)) nonemptyW
  have v : 0 ≤ reciprocalMass V := Finset.sum_nonneg fun a ha => (one_div_pos.mpr (hU a (hV ha))).le
  have z : 0 ≤ reciprocalMass Z := Finset.sum_nonneg fun b hb => (one_div_pos.mpr (hW b (hZ hb))).le
  have hf : 0 ≤ inducedEdgeMass R V Z := Finset.sum_nonneg fun a ha => Finset.sum_nonneg (fun b hb => by
    split_ifs <;> positivity [hU a (hV ha),hW b (hZ hb)])
  have H := maximal_mass_fraction hθ hE hf (div_nonneg v u.le) (div_nonneg z w.le) (hmax V hV Z hZ)
  apply (div_le_iff₀ hE).mp
  apply H.trans
  have hpow : (0:ℝ) ≤ 1-1/θ := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hθ.le)
  rw [show (2:ℝ)-2/θ=2*(1-1/θ) by ring,Real.rpow_mul hη,Real.rpow_two,pow_two]
  apply Real.rpow_le_rpow (mul_nonneg (div_nonneg v u.le) (div_nonneg z w.le)) _ hpow
  exact mul_le_mul ((div_le_iff₀ u).mpr hsmallV) ((div_le_iff₀ w).mpr hsmallZ) (div_nonneg z w.le) hη

/-- The deletion inequality behind maximality-implies-connectivity. v is the
fraction of vertex mass deleted and e is the fraction of edge mass deleted. -/
private lemma deletion_edge_fraction {θ v e : ℝ} (hθ : 1<θ)
    (_hv : 0≤v) (hv1 : v≤1) (he1 : e≤1) (h : (1-e)^θ ≤ (1-v)^(θ-1)) :
    (1-1/θ)*v ≤ e := by
  let t := 1-1/θ
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hθ.le)
  have ht' : t ≤ 1 := sub_le_self _ (by positivity)
  have H := maximal_mass_fraction (F := 1-e) (E := 1) (v := 1-v) (w := 1) hθ
    (by norm_num) (by linarith) (by linarith) zero_le_one (by simpa using h)
  simp only [div_one,mul_one] at H
  have H' := rpow_one_add_le_one_add_mul_self (s := -v) (by linarith) ht ht'
  change (1-1/θ)*v ≤ e
  dsimp only [t] at H'
  rw [← sub_eq_add_neg] at H'
  linarith only [H,H']

/-- The minimum weighted row degree in a maximal graph. The transpose gives
the column version. -/
theorem maximal_row_degree {θ : ℝ} (hθ : 1<θ) {R : ℝ → ℝ → Prop}
    {U W : Finset ℝ} (hmax : thetaMaximal θ R U W) (hU : ∀ a ∈ U, 0<a)
    (hW : ∀ b ∈ W, 0<b) (hE : 0 < inducedEdgeMass R U W) {a : ℝ} (ha : a ∈ U) :
    (1-1/θ)*(inducedEdgeMass R U W / reciprocalMass U) ≤
      ∑ b ∈ W, if R a b then 1/b else 0 := by
  let u := reciprocalMass U
  let E := inducedEdgeMass R U W
  let c := 1/a
  let d := ∑ b ∈ W, if R a b then 1/b else 0
  have hc : 0 < c := one_div_pos.mpr (hU a ha)
  have hu : 0 < u := Finset.sum_pos (fun b hb => one_div_pos.mpr (hU b hb)) ⟨a,ha⟩
  have hn : W.Nonempty := by by_contra! hh; simp [inducedEdgeMass,hh] at hE
  have hw : 0 < reciprocalMass W := Finset.sum_pos (fun b hb => one_div_pos.mpr (hW b hb)) hn
  have hdel : reciprocalMass (U.erase a) = u-c := by
    have H := Finset.add_sum_erase U (fun a : ℝ => 1/a) ha
    dsimp [u,reciprocalMass,c]; linarith
  have hed : inducedEdgeMass R (U.erase a) W = E-c*d := by
    have H := Finset.add_sum_erase U (fun a : ℝ => ∑ b ∈ W, if R a b then (1/a)*(1/b) else 0) ha
    dsimp [E,inducedEdgeMass,c,d]
    rw [Finset.mul_sum]
    simp only [mul_ite,mul_zero] 
    linarith only [H]
  have hV : 0 ≤ reciprocalMass (U.erase a) := Finset.sum_nonneg fun b hb =>
    (one_div_pos.mpr (hU b (Finset.mem_of_mem_erase hb))).le
  have hF : 0 ≤ inducedEdgeMass R (U.erase a) W := Finset.sum_nonneg fun b hb => Finset.sum_nonneg
    (fun j hj => by split_ifs <;> positivity [hU b (Finset.mem_of_mem_erase hb),hW j hj])
  rw [hdel] at hV; rw [hed] at hF
  have H := hmax _ (Finset.erase_subset a U) W (Finset.Subset.refl _)
  rw [hdel,hed,div_self hw.ne',mul_one] at H
  change ((E-c*d)/E)^θ ≤ ((u-c)/u)^(θ-1) at H
  rw [sub_div,div_self hE.ne',sub_div,div_self hu.ne'] at H
  have H' := deletion_edge_fraction hθ (div_nonneg hc.le hu.le)
    ((div_le_one hu).mpr (by linarith)) ((div_le_one hE).mpr (by linarith)) H
  change (1-1/θ)*(E/u) ≤ d
  have H'' := (le_div_iff₀ hE).mp H'
  apply le_of_mul_le_mul_left (a := c) _ hc
  apply le_trans _ H''
  change c*((1-1/θ)*(E/u)) ≤ (1-1/θ)*(c/u)*E
  exact le_of_eq (by ring)

/-- KLL's gcd-graph quality, given the edge and vertex masses and the
already-recorded prime factor. -/
def gcdQuality (θ E V W P : ℝ) : ℝ := E^θ/(V*W)^(θ-1)*P

/-- KLL's quality-variation formula for restriction to a pair of p-adic
valuation levels. k and l are signed since vertices may be rational. -/
theorem zz26 {θ E V W P E' V' W' p : ℝ}
    (hE : 0<E) (hV : 0<V) (hW : 0<W) (hP : 0<P)
    (hf : 0≤E') (hv : 0<V') (hw : 0<W') (k l : ℤ) :
    gcdQuality θ E' V' W' (P*p^(k-l).natAbs) / gcdQuality θ E V W P =
      (E'/E)^θ * (V/V')^(θ-1) * (W/W')^(θ-1)*p^(k-l).natAbs := by
  unfold gcdQuality
  rw [Real.div_rpow hf hE.le,Real.div_rpow hV.le hv.le,Real.div_rpow hW.le hw.le,
    Real.mul_rpow hV.le hW.le,Real.mul_rpow hv.le hw.le]
  field_simp

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- A row of the geometric kernel on signed valuation levels has bounded mass. -/
private lemma zz0u (S : Finset ℤ) (i : ℤ) :
    ∑ j ∈ S, (4/5 : ℝ)^(i-j).natAbs ≤ 10 := by
  let f := fun j : ℤ => (i-j).natAbs
  have part (T : Finset ℤ) (hinj : Set.InjOn f T) :
      ∑ j ∈ T, (4/5 : ℝ)^(f j) ≤ 5 := by
    rw [← Finset.sum_image hinj]
    have h := hasSum_geometric_of_lt_one (r := (4/5:ℝ)) (by norm_num) (by norm_num)
    apply (h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans
    rw [h.tsum_eq]
    norm_num
  change ∑ j ∈ S, (4/5 : ℝ)^(f j) ≤ 10
  rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ i)]
  have h₁ := part (S.filter (· ≤ i)) (by
    intro x hx y hy h
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp [f] at h
    omega)
  have h₂ := part (S.filter (fun j => ¬ j ≤ i)) (by
    intro x hx y hy h
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp [f] at h
    omega)
  linarith

/-- Some valuation cell captures a geometric fraction of edge mass. The two
marginals here describe vertex weights and need not be marginals of the edges. -/
private theorem exists_valuation_cell (I J : Finset ℤ) (a b : ℤ → ℝ) (e : ℤ → ℤ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j)
    (hA : ∑ i ∈ I, a i = 1) (hB : ∑ j ∈ J, b j = 1)
    (hE : ∑ i ∈ I, ∑ j ∈ J, e i j = 1) :
    ∃ i ∈ I, ∃ j ∈ J, (a i + b j) * (4/5 : ℝ)^(i-j).natAbs < 22 * e i j := by
  by_contra! h
  let K := fun i j : ℤ => (4/5 : ℝ)^(i-j).natAbs
  have row (i : ℤ) := zz0u J i
  have col (j : ℤ) : ∑ i ∈ I, K i j ≤ 10 := by
    have sym (i : ℤ) : (j-i).natAbs = (i-j).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    simpa only [K, sym] using zz0u I j
  have A : (∑ i ∈ I, ∑ j ∈ J, a i * K i j) ≤ 10 := calc
    _ = ∑ i ∈ I, a i * ∑ j ∈ J, K i j := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ I, a i * 10 := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (row i) (ha i hi)
    _ = 10 := by rw [← Finset.sum_mul,hA,one_mul]
  have B : (∑ i ∈ I, ∑ j ∈ J, b j * K i j) ≤ 10 := calc
    _ = ∑ j ∈ J, b j * ∑ i ∈ I, K i j := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ J, b j * 10 := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (col j) (hb j hj)
    _ = 10 := by rw [← Finset.sum_mul,hB,one_mul]
  have H : (∑ i ∈ I, ∑ j ∈ J, 22 * e i j) ≤
      ∑ i ∈ I, ∑ j ∈ J, (a i+b j)*K i j :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i hi j hj
  simp_rw [← Finset.mul_sum,hE,mul_one,add_mul,Finset.sum_add_distrib] at H
  linarith

/-- For exponents in [2,3], the geometric loss in a selected cell is paid
for by the new prime in its quality. This works for every prime, even 2. -/
private lemma valuation_cell_quality {θ p a b e : ℝ} {d : ℕ} (hθ : 2 ≤ θ) (hθ' : θ ≤ 3)
    (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (hcell : (a+b)*(4/5:ℝ)^d < 22*e) :
    (1/11:ℝ)^θ * (a*b)^(θ-1) ≤ e^θ*p^d := by
  let m := (a+b)/2
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  have hab : a*b ≤ m^2 := by dsimp [m]; nlinarith [sq_nonneg (a-b)]
  have hmean : (a*b)^(θ-1) ≤ m^θ := calc
    _ ≤ (m^2)^(θ-1) := Real.rpow_le_rpow (by positivity) hab (by linarith)
    _ = m^(2*(θ-1)) := by rw [← Real.rpow_natCast_mul hm.le]; norm_num
    _ ≤ m^θ := Real.rpow_le_rpow_of_exponent_ge hm hm1 (by linarith)
  have hker : 1 ≤ ((4/5:ℝ)^d)^θ * p^d := calc
    (1:ℝ) = 1^d := (one_pow _).symm
    _ ≤ ((4/5:ℝ)^θ * p)^d := by
      gcongr
      calc
        (1:ℝ) ≤ (4/5:ℝ)^3 * 2 := by norm_num
        _ ≤ (4/5:ℝ)^θ * p := by
          apply mul_le_mul _ hp (by norm_num) (Real.rpow_nonneg (by norm_num) _)
          simpa only [Real.rpow_ofNat] using
            Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (4/5:ℝ)) (by norm_num) hθ'
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast (by norm_num),mul_comm θ,
      Real.rpow_natCast_mul (by norm_num)]
  have H : (1/11:ℝ)*m*(4/5:ℝ)^d ≤ e := by dsimp [m]; linarith only [hcell]
  calc
    _ ≤ (1/11:ℝ)^θ * m^θ := mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (by norm_num) _)
    _ ≤ ((1/11:ℝ)^θ * m^θ) * (((4/5:ℝ)^d)^θ * p^d) :=
      le_mul_of_one_le_right (by positivity) hker
    _ = ((1/11:ℝ)*m*(4/5:ℝ)^d)^θ * p^d := by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num) hm.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) H (by linarith))
      (pow_nonneg (by linarith) _)


private lemma zz08 (R : ℝ → ℝ → Prop) {U W : Finset ℝ}
    (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b) : 0 ≤ inducedEdgeMass R U W :=
  Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => by
    split_ifs <;> positivity [hu a ha, hw b hb]

private lemma zz01 {R : ℝ → ℝ → Prop} {U W : Finset ℝ}
    (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W) :
    0 < reciprocalMass U ∧ 0 < reciprocalMass W := by
  have nu : U.Nonempty := by by_contra! h; simp [inducedEdgeMass,h] at he
  have nw : W.Nonempty := by by_contra! h; simp [inducedEdgeMass,h] at he
  exact ⟨Finset.sum_pos (fun x hx => one_div_pos.mpr (hu x hx)) nu,
    Finset.sum_pos (fun x hx => one_div_pos.mpr (hw x hx)) nw⟩

private lemma zz1e {U V : Finset ℝ} (h : V ⊆ U)
    (hu : ∀ a ∈ U, 0 < a) (hU : 0 < reciprocalMass U) :
    reciprocalMass V / reciprocalMass U ≤ 1 := by
  apply (div_le_one hU).mpr
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi _ => (one_div_pos.mpr (hu i hi)).le)

/-- KLL §9, adding one small prime. The valuation can be any integer-valued
label, so the estimate applies directly to positive rationals with signed
valuations. The quality loss is uniform in the prime and the number of levels. -/
theorem exists_quality_level {θ p P : ℝ} (hθ : 2 ≤ θ) (hθ' : θ ≤ 3)
    (hp : 2 ≤ p) (hP : 0 < P) (v : ℝ → ℤ) {R : ℝ → ℝ → Prop} {U W : Finset ℝ}
    (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W) :
    ∃ k l : ℤ, let V := U.filter (fun a => v a = k)
               let Z := W.filter (fun b => v b = l)
               0 < inducedEdgeMass R V Z ∧
               (1/11:ℝ)^θ * gcdQuality θ (inducedEdgeMass R U W) (reciprocalMass U)
                 (reciprocalMass W) P ≤ gcdQuality θ (inducedEdgeMass R V Z)
                 (reciprocalMass V) (reciprocalMass Z) (P * p^(k-l).natAbs) := by
  let V := fun k => U.filter (fun a => v a = k)
  let Z := fun l => W.filter (fun b => v b = l)
  let I := U.image v
  let J := W.image v
  let E := inducedEdgeMass R U W
  let a := fun k => reciprocalMass (V k) / reciprocalMass U
  let b := fun l => reciprocalMass (Z l) / reciprocalMass W
  let e := fun k l => inducedEdgeMass R (V k) (Z l) / E
  have hV k : V k ⊆ U := Finset.filter_subset _ _
  have hZ l : Z l ⊆ W := Finset.filter_subset _ _
  have hv k : ∀ x ∈ V k, 0 < x := fun x hx => hu x (hV _ hx)
  have hz l : ∀ x ∈ Z l, 0 < x := fun x hx => hw x (hZ _ hx)
  obtain ⟨hU,hW⟩ := zz01 hu hw he
  have partU (f : ℝ → ℝ) : ∑ k ∈ I, ∑ x ∈ V k, f x = ∑ x ∈ U, f x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem v hx) _
  have partW (f : ℝ → ℝ) : ∑ l ∈ J, ∑ x ∈ Z l, f x = ∑ x ∈ W, f x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem v hx) _
  have A : ∑ k ∈ I, a k = 1 := by
    dsimp only [a,reciprocalMass]; rw [← Finset.sum_div, partU]; exact div_self hU.ne'
  have B : ∑ l ∈ J, b l = 1 := by
    dsimp only [b,reciprocalMass]; rw [← Finset.sum_div, partW]; exact div_self hW.ne'
  have H : ∑ k ∈ I, ∑ l ∈ J, e k l = 1 := by
    dsimp only [e,inducedEdgeMass]
    simp_rw [← Finset.sum_div]
    conv_lhs =>
      enter [1, 2, k]
      rw [Finset.sum_comm]
      arg 2
      ext x
      rw [partW]
    rw [partU]; exact div_self he.ne'
  have an k : 0 ≤ a k := div_nonneg (Finset.sum_nonneg fun x hx =>
    (one_div_pos.mpr (hv k x hx)).le) hU.le
  have bn l : 0 ≤ b l := div_nonneg (Finset.sum_nonneg fun x hx =>
    (one_div_pos.mpr (hz l x hx)).le) hW.le
  obtain ⟨k,_,l,_,hc⟩ := exists_valuation_cell I J a b e (fun k _ => an k) (fun l _ => bn l) A B H
  have ep : 0 < e k l := by
    have hn := mul_nonneg (add_nonneg (an k) (bn l)) (pow_nonneg (by norm_num : 0 ≤ (4/5:ℝ)) (k-l).natAbs)
    linarith only [hc,hn]
  have ef : 0 < inducedEdgeMass R (V k) (Z l) := (div_pos_iff_of_pos_right he).mp ep
  obtain ⟨vk,zl⟩ := zz01 (hv k) (hz l) ef
  refine ⟨k,l,ef,?_⟩
  have aq : 0 < a k := div_pos vk hU
  have bq : 0 < b l := div_pos zl hW
  have hab := valuation_cell_quality hθ hθ' hp aq bq (zz1e (hV k) hu hU)
    (zz1e (hZ l) hw hW) hc
  have hq : 0 < gcdQuality θ E (reciprocalMass U) (reciprocalMass W) P := by
    unfold gcdQuality; positivity [he]
  apply (le_div_iff₀ hq).mp
  rw [zz26 he hU hW hP ef.le vk zl]
  have h1 : reciprocalMass U / reciprocalMass (V k) = (a k)⁻¹ := by simp [a]
  have h2 : reciprocalMass W / reciprocalMass (Z l) = (b l)⁻¹ := by simp [b]
  change (1/11:ℝ)^θ ≤ (e k l)^θ * (reciprocalMass U / reciprocalMass (V k))^(θ-1) *
    (reciprocalMass W / reciprocalMass (Z l))^(θ-1) * p^(k-l).natAbs
  rw [h1,h2, Real.inv_rpow aq.le, Real.inv_rpow bq.le]
  rw [Real.mul_rpow aq.le bq.le] at hab
  apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos aq _) (Real.rpow_pos_of_pos bq _))).mpr hab |>.trans_eq
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]


/-- Simultaneously record exact levels at a prescribed finite set of primes.
Taking S to be the residual primes up to the fixed cutoff gives KLL's
small-prime proposition, with loss at most 11^(θ * #S). -/
theorem smallPrimes_exact_levels {θ : ℝ} (hθ : 2 ≤ θ) (hθ' : θ ≤ 3)
    (val : ℕ → ℝ → ℤ) (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p)
    {R : ℝ → ℝ → Prop} {U W : Finset ℝ} (hu : ∀ a ∈ U, 0 < a)
    (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W) {P : ℝ} (hP : 0 < P) :
    ∃ V ⊆ U, ∃ Z ⊆ W, ∃ f g : ℕ → ℤ, 0 < inducedEdgeMass R V Z ∧
      (∀ p ∈ S, (∀ a ∈ V, val p a = f p) ∧ (∀ b ∈ Z, val p b = g p)) ∧
      ((1/11:ℝ)^θ)^S.card * gcdQuality θ (inducedEdgeMass R U W) (reciprocalMass U)
        (reciprocalMass W) P ≤ gcdQuality θ (inducedEdgeMass R V Z) (reciprocalMass V)
        (reciprocalMass Z) (P * ∏ p ∈ S, (p:ℝ)^(f p-g p).natAbs) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨U,by rfl,W,by rfl,0,0,he,by simp,by simp⟩
  | @insert p T hpt ih =>
    obtain ⟨V,hV,Z,hZ,f,g,hE,hfg,hQ⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    have hprod : 0 < ∏ q ∈ T, (q:ℝ)^(f q-g q).natAbs := Finset.prod_pos fun q hq =>
      pow_pos (by exact_mod_cast (show 0 < q by have := hs q (Finset.mem_insert_of_mem hq); omega)) _
    have hp : (2:ℝ) ≤ p := by exact_mod_cast hs p (Finset.mem_insert_self ..)
    obtain ⟨k,l,hE',hQ'⟩ := exists_quality_level hθ hθ' hp (mul_pos hP hprod) (val p)
      (fun a ha => hu a (hV ha)) (fun b hb => hw b (hZ hb)) hE
    let f' := Function.update f p k
    let g' := Function.update g p l
    refine ⟨_, Finset.Subset.trans (Finset.filter_subset _ _) hV, _,
      Finset.Subset.trans (Finset.filter_subset _ _) hZ, f',g',hE',?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · simp [f', g']
      · have hn : q ≠ p := fun e => hpt (e ▸ hq)
        simpa [f',g',hn] using (show
          (∀ a ∈ V.filter (fun a => val p a = k), val q a = f q) ∧
          (∀ b ∈ Z.filter (fun b => val p b = l), val q b = g q) from
          ⟨fun a h => (hfg q hq).1 a (Finset.mem_filter.mp h).1,
           fun b h => (hfg q hq).2 b (Finset.mem_filter.mp h).1⟩)
    · have prod_eq : (∏ q ∈ T, (q:ℝ)^(f' q-g' q).natAbs) =
            ∏ q ∈ T, (q:ℝ)^(f q-g q).natAbs := by
        apply Finset.prod_congr rfl
        intro q hq
        have hn : q ≠ p := fun e => hpt (e ▸ hq)
        simp [f',g',hn]
      rw [Finset.card_insert_of_notMem hpt, pow_succ, mul_right_comm,
        Finset.prod_insert hpt, prod_eq]
      simp only [f',g',Function.update_self]
      exact (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg (by norm_num) _)).trans
        (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hQ')


set_option maxHeartbeats 800000 in
/-- With the prime data fixed, a positive-mass graph has a theta-maximal
induced subgraph of at least its original quality. -/
theorem zz16 {θ P : ℝ} (hθ : 1 < θ) (hP : 0 < P)
    {R : ℝ → ℝ → Prop} {U W : Finset ℝ} (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b)
    (he : 0 < inducedEdgeMass R U W) :
    ∃ V ⊆ U, ∃ Z ⊆ W, 0 < inducedEdgeMass R V Z ∧ thetaMaximal θ R V Z ∧
      gcdQuality θ (inducedEdgeMass R U W) (reciprocalMass U) (reciprocalMass W) P ≤ gcdQuality θ (inducedEdgeMass R V Z) (reciprocalMass V) (reciprocalMass Z) P := by
  let Q := fun t : Finset ℝ × Finset ℝ => gcdQuality θ (inducedEdgeMass R t.1 t.2)
    (reciprocalMass t.1) (reciprocalMass t.2) P
  let S := U.powerset ×ˢ W.powerset
  have mem {V Z : Finset ℝ} (hv : V ⊆ U) (hz : Z ⊆ W) : (V,Z) ∈ S :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hv,Finset.mem_powerset.mpr hz⟩
  have full := mem (Finset.Subset.refl U) (Finset.Subset.refl W)
  obtain ⟨⟨V,Z⟩,hVZ,H⟩ := S.exists_max_image Q ⟨_,full⟩
  obtain ⟨hv,hz⟩ := Finset.mem_product.mp hVZ
  have hV := Finset.mem_powerset.mp hv
  have hZ := Finset.mem_powerset.mp hz
  have hposV : ∀ x ∈ V, 0 < x := fun x hx => hu x (hV hx)
  have hposZ : ∀ x ∈ Z, 0 < x := fun x hx => hw x (hZ hx)
  obtain ⟨mU,mW⟩ := zz01 hu hw he
  have hQ : 0 < Q (U,W) := mul_pos (div_pos (Real.rpow_pos_of_pos he _)
    (Real.rpow_pos_of_pos (mul_pos mU mW) _)) hP
  have hF : 0 ≤ inducedEdgeMass R V Z := zz08 R hposV hposZ
  have hF' : 0 < inducedEdgeMass R V Z := by
    by_contra! h
    have H' := hQ.trans_le (H _ full)
    simp [Q,gcdQuality,le_antisymm h hF,Real.zero_rpow (by linarith : θ ≠ 0)] at H'
  obtain ⟨mV,mZ⟩ := zz01 hposV hposZ hF'
  refine ⟨V,hV,Z,hZ,hF',?_,H _ full⟩
  intro V' hV' Z' hZ'
  have he' := zz08 R (fun x hx => hposV x (hV' hx))
    (fun x hx => hposZ x (hZ' hx))
  have ma : 0 ≤ reciprocalMass V' := Finset.sum_nonneg fun x hx => (one_div_pos.mpr (hposV x (hV' hx))).le
  have mb : 0 ≤ reciprocalMass Z' := Finset.sum_nonneg fun x hx => (one_div_pos.mpr (hposZ x (hZ' hx))).le
  rcases eq_or_lt_of_le he' with h0|hpos
  · rw [← h0,zero_div,Real.zero_rpow (by linarith : θ ≠ 0)]
    exact Real.rpow_nonneg (mul_nonneg (div_nonneg ma mV.le) (div_nonneg mb mZ.le)) _
  obtain ⟨mv,mz⟩ := zz01 (fun x hx => hposV x (hV' hx))
    (fun x hx => hposZ x (hZ' hx)) hpos
  have H' := H (V',Z') (mem (hV'.trans hV) (hZ'.trans hZ))
  dsimp only [Q,gcdQuality] at H'
  have H'' := (div_le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos mv mz) _)
    (Real.rpow_pos_of_pos (mul_pos mV mZ) _)).mp ((mul_le_mul_iff_left₀ hP).mp H')
  rw [Real.div_rpow he' hF'.le, div_mul_div_comm,Real.div_rpow (mul_nonneg ma mb) (mul_pos mV mZ).le]
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hF' _) (Real.rpow_pos_of_pos (mul_pos mV mZ) _)).mpr
    (by simpa only [mul_comm] using H'')


/-- Slack in the diagonal contribution for an exponent just above one half.
It pays for the off-diagonal pairs in the large-prime selection argument. -/
private lemma diagonal_slack {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1)
    (hb' : b ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    (a*b)^((1/2:ℝ)+t) + t/2*(a*(1-b)+b*(1-a)) ≤ (a+b)/2 := by
  have hab := mul_nonneg ha hb
  have hroot : Real.sqrt (a*b) ≤ (a+b)/2 := by
    nlinarith [Real.sq_sqrt hab, sq_nonneg (a-b), Real.sqrt_nonneg (a*b)]
  have hp : (a*b)^t ≤ 1+t*(a*b-1) := by
    simpa only [show 1+(a*b-1)=a*b by ring] using
      rpow_one_add_le_one_add_mul_self (s := a*b-1) (by linarith only [hab]) ht.le ht'
  have hs : (a*b)^((1/2:ℝ)+t) = √(a*b)*(a*b)^t := by
    rw [Real.rpow_add' hab (by positivity : (0:ℝ) < 1/2+t).ne',← Real.sqrt_eq_rpow]
  have H := mul_le_mul hroot hp (Real.rpow_nonneg hab t) (by positivity : 0 ≤ (a+b)/2)
  rw [hs]
  nlinarith only [H, mul_nonneg (mul_nonneg ht.le hab) (sub_nonneg.mpr ha'),
    mul_nonneg (mul_nonneg ht.le hab) (sub_nonneg.mpr hb')]

/-- The pigeonhole step for the large-prime iteration (DS quantitative,
Lemma 13.1), in signed levels. Empty cells are excluded even if the displayed
threshold vanishes. -/
theorem exists_diagonal_or_mixed_cell (S : Finset ℤ) (a b : ℤ → ℝ) (e : ℤ → ℤ → ℝ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (he : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ e i j)
    (hA : ∑ i ∈ S, a i = 1) (hB : ∑ i ∈ S, b i = 1)
    (hE : ∑ i ∈ S, ∑ j ∈ S, e i j = 1) :
    let m := fun i => a i*(1-b i) + b i*(1-a i)
    ∃ i ∈ S, ∃ j ∈ S, 0 < e i j ∧
      (if i=j then (a i*b i)^((1/2:ℝ)+t)
       else t/40 * (m i + m j) * (4/5:ℝ)^(i-j).natAbs) ≤ e i j := by
  let m := fun i => a i*(1-b i) + b i*(1-a i)
  let K := fun i j : ℤ => (4/5:ℝ)^(i-j).natAbs
  let d := fun i => (a i*b i)^((1/2:ℝ)+t)
  let w := fun i j => if i=j then d i else t/40*(m i+m j)*K i j
  change ∃ i ∈ S, ∃ j ∈ S, 0 < e i j ∧ w i j ≤ e i j
  have a1 i hi : a i ≤ 1 := (Finset.single_le_sum ha hi).trans_eq hA
  have b1 i hi : b i ≤ 1 := (Finset.single_le_sum hb hi).trans_eq hB
  have mn i hi : 0 ≤ m i := add_nonneg (mul_nonneg (ha i hi) (sub_nonneg.mpr (b1 i hi)))
    (mul_nonneg (hb i hi) (sub_nonneg.mpr (a1 i hi)))
  have kn i j : 0 ≤ K i j := pow_nonneg (by norm_num) _
  have bound : ∑ i ∈ S, ∑ j ∈ S, w i j ≤ 1 := by
    have row (i : ℤ) : ∑ j ∈ S, K i j ≤ 10 := zz0u S i
    have col (j : ℤ) : ∑ i ∈ S, K i j ≤ 10 := by
      have sym (i : ℤ) : (j-i).natAbs=(i-j).natAbs := by rw [← Int.natAbs_neg,neg_sub]
      simpa only [K,sym] using zz0u S j
    have M₁ : (∑ i ∈ S, ∑ j ∈ S, m i*K i j) ≤ (∑ i ∈ S, m i)*10 := by
      rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i hi
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (row _) (mn i hi)
    have M₂ : (∑ i ∈ S, ∑ j ∈ S, m j*K i j) ≤ (∑ i ∈ S, m i)*10 := by
      rw [Finset.sum_comm,Finset.sum_mul]; apply Finset.sum_le_sum; intro j hj
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (col _) (mn j hj)
    have D := Finset.sum_le_sum (fun i hi => diagonal_slack (ha i hi) (hb i hi)
      (a1 i hi) (b1 i hi) ht ht')
    change (∑ i ∈ S, (d i + t/2*m i)) ≤ ∑ i ∈ S, (a i+b i)/2 at D
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib (f := a) (g := b),hA,hB] at D
    have F : ∀ i ∈ S, ∀ j ∈ S, w i j ≤ (if j=i then d i else 0) +
        t/40*(m i*K i j+m j*K i j) := by
      intro i hi j hj
      by_cases h : i=j
      · subst j; simp only [w,if_true]; linarith [mul_nonneg (by positivity : 0 ≤ t/40)
          (add_nonneg (mul_nonneg (mn i hi) (kn i i)) (mul_nonneg (mn i hi) (kn i i)))]
      · simp [w,h,Ne.symm h,add_mul,mul_add,mul_assoc]
    have H := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (F i hi))
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq'] at H
    have diag : (∑ i ∈ S, if i∈S then d i else 0) = ∑ i ∈ S, d i := Finset.sum_congr rfl fun _ hi => if_pos hi
    rw [diag] at H
    simp_rw [← Finset.mul_sum] at M₁
    nlinarith only [H,D,mul_nonneg ht.le (sub_nonneg.mpr M₁),mul_nonneg ht.le (sub_nonneg.mpr M₂)]
  by_contra! h
  have hn (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) : 0 ≤ w i j := by
    dsimp only [w]; split_ifs
    · exact Real.rpow_nonneg (mul_nonneg (ha i hi) (hb i hi)) _
    · exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (mn i hi) (mn j hj))) (kn i j)
  have lew (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) : e i j ≤ w i j := by
    rcases eq_or_lt_of_le (he i hi j hj) with h0 | hp
    · rw [← h0]; exact hn i hi j hj
    · exact (h i hi j hj hp).le
  have pos : 0 < ∑ i ∈ S, ∑ j ∈ S, e i j := by rw [hE]; norm_num
  obtain ⟨i,hi,hi'⟩ := (Finset.sum_pos_iff_of_nonneg (fun i hi => Finset.sum_nonneg (he i hi))).mp pos
  obtain ⟨j,hj,hj'⟩ := (Finset.sum_pos_iff_of_nonneg (he i hi)).mp hi'
  have strict := Finset.sum_lt_sum (fun i hi => Finset.sum_le_sum (lew i hi))
    ⟨i,hi,Finset.sum_lt_sum (lew i hi) ⟨j,hj,h i hi j hj hj'⟩⟩
  linarith only [hE,strict,bound]


/-- In an off-diagonal cell the two cross-mismatch terms control both
marginals unless both concentrate at the same level. -/
private lemma mixed_cell_concentration {a b x y δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hax : a+x ≤ 1) (hby : b+y ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4)
    (h : (a*(1-y)+y*(1-a)+x*(1-b)+b*(1-x))^2 ≤ δ*(a*b)) :
    (1-2*δ ≤ a ∧ 1-2*δ ≤ y) ∨ (1-2*δ ≤ x ∧ 1-2*δ ≤ b) := by
  let m := a*(1-y)+y*(1-a)+x*(1-b)+b*(1-x)
  change m^2 ≤ δ*(a*b) at h
  have ha' : 0 ≤ a*(1-y) := mul_nonneg ha.le (by linarith)
  have hb' : 0 ≤ b*(1-x) := mul_nonneg hb.le (by linarith)
  have hx' : 0 ≤ x*(1-b) := mul_nonneg hx (by linarith)
  have hy' : 0 ≤ y*(1-a) := mul_nonneg hy (by linarith)
  have hm : a*b ≤ m := by dsimp [m]; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hby)]
  have hmp := (mul_pos ha hb).trans_le hm
  have md : m ≤ δ := by
    by_contra! H
    nlinarith only [mul_pos hmp (sub_pos.mpr H), mul_nonneg hδ (sub_nonneg.mpr hm),h]
  have big : 1/2 ≤ y ∨ 1/2 ≤ x := by
    by_contra! H
    have hsum : (a+b)/2 ≤ m := by
      dsimp [m]; nlinarith [mul_pos ha (sub_pos.mpr H.1),mul_pos hb (sub_pos.mpr H.2)]
    have hprod : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
    have hsmall : m^2 ≤ (1/4)*(a*b) := h.trans (mul_le_mul_of_nonneg_right hδ' (mul_pos ha hb).le)
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (a+b)/2) hsum 2,mul_pos ha hb]
  have close (v w : ℝ) (h1 : v ≤ 1) (h2 : w ≤ 1) (hv : 1/2 ≤ v)
      (hvw : v*(1-w) ≤ m) (hwv : w*(1-v) ≤ m) : 1-2*δ ≤ v ∧ 1-2*δ ≤ w := by
    have hw : 1-2*δ ≤ w := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h2)]
    have hw' : 1/2 ≤ w := by linarith
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr h1)],hw⟩
  rcases big with hy₀|hx₀
  · left; exact (close y a (by linarith) (by linarith) hy₀ (by dsimp [m]; linarith)
      (by dsimp [m]; linarith)).symm
  · right; exact close x b (by linarith) (by linarith) hx₀ (by dsimp [m]; linarith)
      (by dsimp [m]; linarith)

/-- Paying for the mixed-cell geometric kernel by the prime factor controls
the squared mismatch. Here c is the fixed coefficient of the kernel. -/
private lemma mixed_cell_gain {θ p c m a b e M : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ht : 2 ≤ θ) (ht' : θ ≤ 3) (hp : 2 ≤ p) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hm : a*b ≤ m) (hs : c*m*(4/5:ℝ)^n ≤ e)
    (hsmall : e^θ*p^n < M*(a*b)^(θ-1)) :
    m^2 < (2*M/(c^θ*p))*(a*b) := by
  have ab := mul_pos ha hb
  have mp := ab.trans_le hm
  have cp := Real.rpow_pos_of_pos hc θ
  have pp : 0 < p := by linarith
  have base : p/2 ≤ (4/5:ℝ)^θ*p := by
    have H := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (4/5:ℝ)) (by norm_num) ht'
    rw [Real.rpow_ofNat] at H
    nlinarith [mul_nonneg pp.le (show 0 ≤ (4/5:ℝ)^θ-1/2 by norm_num at H; linarith)]
  have factor : p/2 ≤ ((4/5:ℝ)^n)^θ * p^n := calc
    _ ≤ ((4/5:ℝ)^θ*p)^1 := by simpa using base
    _ ≤ _ ^ n := pow_le_pow_right₀ (by linarith) hn
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast (by norm_num),mul_comm θ,Real.rpow_natCast_mul (by norm_num)]
  have F : c^θ*m^θ*(p/2) < M*(a*b)^(θ-1) := calc
    _ ≤ c^θ*m^θ*(((4/5:ℝ)^n)^θ*p^n) := mul_le_mul_of_nonneg_left factor (by positivity)
    _ = (c*m*(4/5:ℝ)^n)^θ *p^n := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le mp.le]
      ring
    _ ≤ e^θ*p^n := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hs (by linarith)) (by positivity)
    _ < _ := hsmall
  rw [show θ-1 = (θ-2)+1 by ring,Real.rpow_add ab,Real.rpow_one] at F
  nth_rw 2 [show θ=(θ-2)+2 by ring] at F
  rw [Real.rpow_add mp, Real.rpow_two] at F
  have lower := Real.rpow_le_rpow ab.le hm (sub_nonneg.mpr ht)
  have final : (a*b)^(θ-2)*(c^θ*m^2*(p/2)) < (a*b)^(θ-2)*(M*(a*b)) :=
    calc _ ≤ m^(θ-2)*(c^θ*m^2*(p/2)) := mul_le_mul_of_nonneg_right lower (by positivity)
         _ < _ := by linarith only [F]
  have H := (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos ab _)).mp final
  rw [div_mul_eq_mul_div,lt_div_iff₀ (mul_pos cp pp)]
  linarith only [H]


/-- Large-prime dichotomy on a normalized matrix of valuation levels.
Either the diagonal quality is preserved or an off-diagonal cell gains M,
unless both vertex distributions concentrate on a single valuation level. -/
theorem zz1i (S : Finset ℤ) (a b : ℤ → ℝ)
    (e : ℤ → ℤ → ℝ) {θ p M : ℝ} (hθ : 2 < θ) (hθ' : θ ≤ 3) (hp : 2 ≤ p) (hM : 0 < M)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) (he : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ e i j)
    (hA : ∑ i ∈ S, a i = 1) (hB : ∑ i ∈ S, b i = 1)
    (hE : ∑ i ∈ S, ∑ j ∈ S, e i j = 1)
    (habs : ∀ i ∈ S, ∀ j ∈ S, 0 < e i j → 0 < a i ∧ 0 < b j) :
    let c := ((1/2:ℝ)-1/θ)/40
    let δ := 2*M/(c^θ*p)
    δ ≤ 1/4 →
      (∃ i ∈ S, ∃ j ∈ S, 0 < e i j ∧
        (if i=j then 1 else M)*(a i*b j)^(θ-1) ≤ (e i j)^θ*p^(i-j).natAbs) ∨
      ∃ k ∈ S, 1-2*δ ≤ a k ∧ 1-2*δ ≤ b k := by
  let t := (1/2:ℝ)-1/θ
  let c := t/40
  let δ := 2*M/(c^θ*p)
  have hθ₀ : 0 < θ := by linarith
  have ht : 0 < t := sub_pos.mpr ((div_lt_iff₀ hθ₀).mpr (by linarith))
  have ht' : t ≤ 1 := by dsimp [t]; linarith [one_div_pos.mpr hθ₀]
  have hc : 0 < c := div_pos ht (by norm_num)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity [show 0 < p by linarith]
  dsimp only
  intro hδ'
  obtain ⟨i,hi,j,hj,ep,H⟩ := exists_diagonal_or_mixed_cell S a b e ht ht' ha hb he hA hB hE
  obtain ⟨ap,bp⟩ := habs i hi j hj ep
  by_cases h : i=j
  · subst j
    refine Or.inl ⟨i,hi,i,hj,ep,?_⟩
    simp at H ⊢
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg ap.le bp.le) _) H hθ₀.le
    rwa [← Real.rpow_mul (mul_nonneg ap.le bp.le),
      show ((2:ℝ)⁻¹+t)*θ=θ-1 by dsimp [t]; field_simp; ring] at hpow
  · simp only [if_neg h] at H
    by_cases good : M*(a i*b j)^(θ-1) ≤ (e i j)^θ*p^(i-j).natAbs
    · exact Or.inl ⟨i,hi,j,hj,ep,by simpa only [if_neg h] using good⟩
    let m := a i*(1-b i)+b i*(1-a i)+a j*(1-b j)+b j*(1-a j)
    have pair (f : ℤ → ℝ) (nonneg : ∀ k ∈ S, 0 ≤ f k) (tot : ∑ k ∈ S, f k = 1) :
        f i+f j ≤ 1 := calc
      _ = ∑ k ∈ ({i,j} : Finset ℤ), f k := by simp [h]
      _ ≤ ∑ k ∈ S, f k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩)
        (fun k hk _ => nonneg k hk)
      _ = 1 := tot
    have A := pair a ha hA
    have B := pair b hb hB
    have hm : a i*b j ≤ m := by
      dsimp [m]
      have i₁ : 0 ≤ b i*(1-a i) := mul_nonneg (hb i hi) (by linarith [ha j hj])
      have j₁ : 0 ≤ a j*(1-b j) := mul_nonneg (ha j hj) (by linarith [hb i hi])
      have j₂ : 0 ≤ b j*(1-a j) := mul_nonneg bp.le (by linarith)
      nlinarith [mul_nonneg ap.le (sub_nonneg.mpr B)]
    have n : 1 ≤ (i-j).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_sub_ne_zero_iff.mpr h)
    have H' : c*m*(4/5:ℝ)^(i-j).natAbs ≤ e i j := by simpa only [c,m,add_assoc] using H
    have small := mixed_cell_gain n hθ.le hθ' hp hc ap bp hm H' (lt_of_not_ge good)
    rcases mixed_cell_concentration ap bp (ha j hj) (hb i hi) A (by linarith only [B]) hδ hδ' small.le with hl|hr
    · exact Or.inr ⟨i,hi,hl⟩
    · exact Or.inr ⟨j,hj,hr⟩


/-- The large-prime dichotomy for the actual reciprocal-weight graph and
signed valuation v, before taking a maximal subgraph of the selected cell. -/
theorem zz22 {θ p P M : ℝ} (hθ : 2 < θ) (hθ' : θ ≤ 3)
    (hp : 2 ≤ p) (hP : 0 < P) (hM : 0 < M) (v : ℝ → ℤ) {R : ℝ → ℝ → Prop} {U W : Finset ℝ}
    (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W) :
    let c := ((1/2:ℝ)-1/θ)/40
    let δ := 2*M/(c^θ*p)
    let V := fun k => U.filter (fun a => v a=k)
    let Z := fun l => W.filter (fun b => v b=l)
    δ ≤ 1/4 →
      (∃ k l : ℤ, 0 < inducedEdgeMass R (V k) (Z l) ∧
        (if k=l then 1 else M)*gcdQuality θ (inducedEdgeMass R U W) (reciprocalMass U)
          (reciprocalMass W) P ≤ gcdQuality θ (inducedEdgeMass R (V k) (Z l))
          (reciprocalMass (V k)) (reciprocalMass (Z l)) (P*p^(k-l).natAbs)) ∨
      ∃ k : ℤ, 1-2*δ ≤ reciprocalMass (V k)/reciprocalMass U ∧
               1-2*δ ≤ reciprocalMass (Z k)/reciprocalMass W := by
  dsimp only
  intro hδ
  let V := fun k => U.filter (fun a => v a = k)
  let Z := fun l => W.filter (fun b => v b = l)
  let S := U.image v ∪ W.image v
  let E := inducedEdgeMass R U W
  let a := fun k => reciprocalMass (V k) / reciprocalMass U
  let b := fun l => reciprocalMass (Z l) / reciprocalMass W
  let e := fun k l => inducedEdgeMass R (V k) (Z l) / E
  have hV k : V k ⊆ U := Finset.filter_subset _ _
  have hZ l : Z l ⊆ W := Finset.filter_subset _ _
  have hv k : ∀ x ∈ V k, 0 < x := fun x hx => hu x (hV _ hx)
  have hz l : ∀ x ∈ Z l, 0 < x := fun x hx => hw x (hZ _ hx)
  obtain ⟨hU,hW⟩ := zz01 hu hw he
  have partU (f : ℝ → ℝ) : ∑ k ∈ S, ∑ x ∈ V k, f x = ∑ x ∈ U, f x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem v hx)) _
  have partW (f : ℝ → ℝ) : ∑ l ∈ S, ∑ x ∈ Z l, f x = ∑ x ∈ W, f x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem v hx)) _
  have A : ∑ k ∈ S, a k = 1 := by
    dsimp only [a,reciprocalMass]; rw [← Finset.sum_div, partU]; exact div_self hU.ne'
  have B : ∑ l ∈ S, b l = 1 := by
    dsimp only [b,reciprocalMass]; rw [← Finset.sum_div, partW]; exact div_self hW.ne'
  have H : ∑ k ∈ S, ∑ l ∈ S, e k l = 1 := by
    dsimp only [e,inducedEdgeMass]
    simp_rw [← Finset.sum_div]
    conv_lhs =>
      enter [1, 2, k]
      rw [Finset.sum_comm]
      arg 2
      ext x
      rw [partW]
    rw [partU]; exact div_self he.ne'
  have an k : 0 ≤ a k := div_nonneg (Finset.sum_nonneg fun x hx =>
    (one_div_pos.mpr (hv k x hx)).le) hU.le
  have bn l : 0 ≤ b l := div_nonneg (Finset.sum_nonneg fun x hx =>
    (one_div_pos.mpr (hz l x hx)).le) hW.le
  have en k l : 0 ≤ e k l := div_nonneg (zz08 R (hv k) (hz l)) he.le
  have ef {k l} (ep : 0 < e k l) : 0 < inducedEdgeMass R (V k) (Z l) :=
    (div_pos_iff_of_pos_right he).mp ep
  have abscont k l (ep : 0 < e k l) : 0 < a k ∧ 0 < b l := by
    obtain ⟨vk,zl⟩ := zz01 (hv k) (hz l) (ef ep)
    exact ⟨div_pos vk hU,div_pos zl hW⟩
  obtain H|⟨k,_,H⟩ := zz1i S a b e hθ hθ' hp hM
    (fun k _ => an k) (fun l _ => bn l) (fun k _ l _ => en k l) A B H
    (fun k _ l _ => abscont k l) hδ
  · obtain ⟨k,_,l,_,ep,hab⟩ := H
    obtain ⟨vk,zl⟩ := zz01 (hv k) (hz l) (ef ep)
    obtain ⟨aq,bq⟩ := abscont k l ep
    refine Or.inl ⟨k,l,ef ep,?_⟩
    have hq : 0 < gcdQuality θ E (reciprocalMass U) (reciprocalMass W) P :=
      mul_pos (div_pos (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos (mul_pos hU hW) _)) hP
    apply (le_div_iff₀ hq).mp
    rw [zz26 he hU hW hP (ef ep).le vk zl]
    have h1 : reciprocalMass U / reciprocalMass (V k) = (a k)⁻¹ := by simp [a]
    have h2 : reciprocalMass W / reciprocalMass (Z l) = (b l)⁻¹ := by simp [b]
    change (if k=l then 1 else M) ≤ (e k l)^θ * (reciprocalMass U / reciprocalMass (V k))^(θ-1) *
      (reciprocalMass W / reciprocalMass (Z l))^(θ-1) * p^(k-l).natAbs
    rw [h1,h2, Real.inv_rpow aq.le, Real.inv_rpow bq.le]
    rw [Real.mul_rpow aq.le bq.le] at hab
    apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos aq _) (Real.rpow_pos_of_pos bq _))).mpr hab |>.trans_eq
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · exact Or.inr ⟨k,H⟩


/-- Recover the unique rational value of a rational real vertex. -/
def vertexRat (a : ℝ) : ℚ := Function.invFun (fun q : ℚ => (q : ℝ)) a

@[simp] theorem vertexRat_cast (q : ℚ) : vertexRat (q:ℝ) = q :=
  Function.leftInverse_invFun (fun _ _ h => by exact_mod_cast h) q

theorem zz0n {X a : ℝ} (ha : rationalVertex X a) :
    (vertexRat a : ℝ) = a := by
  obtain ⟨_,u,v,hv,hu,_⟩ := ha
  have h : ((u/v : ℚ) : ℝ) = a := by
    push_cast
    exact (div_eq_iff (by exact_mod_cast hv.ne')).mpr hu.symm
  rw [← h,vertexRat_cast]

def vertexVal (p : ℕ) (a : ℝ) : ℤ := padicValRat p (vertexRat a)

/-- The two types of common prime at an edge, in reduced representations. -/
def commonPrimes (a b : ℝ) : Finset ℕ :=
  ((vertexRat a).num.natAbs.primeFactors ∩ (vertexRat b).num.natAbs.primeFactors) ∪
  ((vertexRat a).den.primeFactors ∩ (vertexRat b).den.primeFactors)

/-- Residual primes at edges after recording a finite set of levels. -/
def residualPrimes (R : ℝ → ℝ → Prop) (U W : Finset ℝ) (P : Finset ℕ) :=
  (U.biUnion fun a => (W.filter (R a)).biUnion (commonPrimes a)) \ P

theorem mem_residualPrimes {R : ℝ → ℝ → Prop} {U W : Finset ℝ} {P : Finset ℕ} {p : ℕ} :
    p ∈ residualPrimes R U W P ↔
    (∃ a ∈ U, ∃ b ∈ W, R a b ∧ p ∈ commonPrimes a b) ∧ p ∉ P := by
  simp only [residualPrimes,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,ha,b,⟨hb,hr⟩,hc⟩,hn⟩
    exact ⟨⟨a,ha,b,hb,hr,hc⟩,hn⟩
  · rintro ⟨⟨a,ha,b,hb,hr,hc⟩,hn⟩
    exact ⟨⟨a,ha,b,⟨hb,hr⟩,hc⟩,hn⟩

theorem zz0a {R : ℝ → ℝ → Prop} {U W : Finset ℝ} {P : Finset ℕ} {p : ℕ}
    (hp : p ∈ residualPrimes R U W P) : p.Prime := by
  obtain ⟨⟨a,_,b,_,_,h⟩,_⟩ := mem_residualPrimes.mp hp
  rcases Finset.mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1

theorem zz0v {R R' : ℝ → ℝ → Prop} {U W V Z : Finset ℝ} {P P' : Finset ℕ}
    (hV : V⊆U) (hZ : Z⊆W) (hR : ∀ a ∈ V, ∀ b ∈ Z, R' a b → R a b) (hP : P⊆P') :
    residualPrimes R' V Z P' ⊆ residualPrimes R U W P := by
  intro p hp
  obtain ⟨⟨a,ha,b,hb,hr,hc⟩,hn⟩ := mem_residualPrimes.mp hp
  exact mem_residualPrimes.mpr ⟨⟨a,hV ha,b,hZ hb,hR a ha b hb hr,hc⟩,fun h => hn (hP h)⟩

/-- KLL's small-prime proposition for a real cutoff N (given here as its
integer floor). Only small residual primes are added to the recorded data. -/
theorem smallPrimes_subgraph {θ Q : ℝ} (hθ : 2 ≤ θ) (hθ' : θ ≤ 3) (N : ℕ)
    {R : ℝ → ℝ → Prop} {U W : Finset ℝ} (P : Finset ℕ) (hQ : 0 < Q)
    (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W) :
    let S := (residualPrimes R U W P).filter (· ≤ N)
    ∃ V ⊆ U, ∃ Z ⊆ W, ∃ f g : ℕ → ℤ, 0 < inducedEdgeMass R V Z ∧
      (∀ p ∈ S, (∀ a ∈ V, vertexVal p a = f p) ∧ (∀ b ∈ Z, vertexVal p b = g p)) ∧
      (∀ p ∈ residualPrimes R V Z (P∪S), N < p) ∧
      ((1/11:ℝ)^θ)^(N+1) * gcdQuality θ (inducedEdgeMass R U W) (reciprocalMass U)
        (reciprocalMass W) Q ≤ gcdQuality θ (inducedEdgeMass R V Z) (reciprocalMass V)
        (reciprocalMass Z) (Q*∏ p ∈ S, (p:ℝ)^(f p-g p).natAbs) := by
  let S := (residualPrimes R U W P).filter (· ≤ N)
  have prime p (hp : p∈S) := zz0a (Finset.mem_filter.mp hp).1
  obtain ⟨V,hV,Z,hZ,f,g,ep,hfg,hq⟩ := smallPrimes_exact_levels hθ hθ' vertexVal S
    (fun p hp => (prime p hp).two_le) hu hw he hQ
  refine ⟨V,hV,Z,hZ,f,g,ep,hfg,?_,?_⟩
  · intro p hp
    have h := zz0v hV hZ (fun _ _ _ _ e => e) Finset.subset_union_left hp
    by_contra! hle
    exact (mem_residualPrimes.mp hp).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hle⟩))
  · have hs : S ⊆ Finset.range (N+1) := fun p hp => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    have hn : S.card ≤ N+1 := by simpa using Finset.card_le_card hs
    obtain ⟨u,w⟩ := zz01 hu hw he
    refine (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ gcdQuality θ _ _ _ Q from
      (mul_pos (div_pos (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos (mul_pos u w) _)) hQ).le)).trans hq
    exact pow_le_pow_of_le_one (by positivity) (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)) hn


/-- First exact iteration, KLL §7. A residual prime failing either sharpness
condition can be recorded with the full off-diagonal gain. The strict decrease
of the residual set is witnessed by the prime p itself. -/
theorem nonsharp_prime_step {θ Q M : ℝ} (hθ : 2 < θ) (hθ' : θ ≤ 3) (hQ : 0 < Q) (hM : 0 < M)
    {R : ℝ → ℝ → Prop} {U W : Finset ℝ} (P : Finset ℕ) {p : ℕ}
    (hp : p∈residualPrimes R U W P) (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b)
    (he : 0 < inducedEdgeMass R U W) :
    let c := ((1/2:ℝ)-1/θ)/40
    let δ := 2*M/(c^θ*p)
    let V := fun k => U.filter (fun a => vertexVal p a=k)
    let Z := fun l => W.filter (fun b => vertexVal p b=l)
    let q := fun A B F => gcdQuality θ (inducedEdgeMass R A B) (reciprocalMass A) (reciprocalMass B) F
    δ ≤ 1/4 →
    ¬ ((∃ k : ℤ, 1-2*δ ≤ reciprocalMass (V k)/reciprocalMass U ∧
                1-2*δ ≤ reciprocalMass (Z k)/reciprocalMass W) ∧
       (∀ i j : ℤ, i≠j → q (V i) (Z j) (Q*(p:ℝ)^(i-j).natAbs) < M*q U W Q)) →
    ∃ i j : ℤ, ∃ A ⊆ V i, ∃ B ⊆ Z j, 0 < inducedEdgeMass R A B ∧
      thetaMaximal θ R A B ∧ residualPrimes R A B (insert p P) ⊂ residualPrimes R U W P ∧
      (if i=j then 1 else M)*q U W Q ≤ q A B (Q*(p:ℝ)^(i-j).natAbs) := by
  let V := fun i => U.filter (fun a => vertexVal p a=i)
  let Z := fun j => W.filter (fun b => vertexVal p b=j)
  let q := fun A B F => gcdQuality θ (inducedEdgeMass R A B) (reciprocalMass A) (reciprocalMass B) F
  dsimp only
  intro hδ bad
  have pp : (2:ℝ) ≤ p := by exact_mod_cast (zz0a hp).two_le
  have ppos : 0 < (p:ℝ) := by linarith
  obtain ⟨u,w⟩ := zz01 hu hw he
  have qq : 0 < q U W Q := mul_pos (div_pos (Real.rpow_pos_of_pos he _)
    (Real.rpow_pos_of_pos (mul_pos u w) _)) hQ
  have good : ∃ i j : ℤ, 0 < inducedEdgeMass R (V i) (Z j) ∧
      (if i=j then 1 else M)*q U W Q ≤ q (V i) (Z j) (Q*(p:ℝ)^(i-j).natAbs) := by
    rcases zz22 hθ hθ' pp hQ hM (vertexVal p) hu hw he hδ with h|h
    · exact h
    have H : ¬ ∀ i j : ℤ, i ≠ j → q (V i) (Z j) (Q*(p:ℝ)^(i-j).natAbs) < M*q U W Q :=
      fun h' => bad ⟨h,h'⟩
    push Not at H
    obtain ⟨i,j,hij,hgain⟩ := H
    refine ⟨i,j,?_,by simpa only [if_neg hij] using hgain⟩
    have hn := zz08 R (fun a (ha : a∈V i) => hu a (Finset.mem_filter.mp ha).1)
      (fun b (hb : b∈Z j) => hw b (Finset.mem_filter.mp hb).1)
    by_contra! h0
    have zero := le_antisymm h0 hn
    have hh := (mul_pos hM qq).trans_le hgain
    change 0 < gcdQuality θ (inducedEdgeMass R (V i) (Z j)) _ _ _ at hh
    simp [gcdQuality,zero,Real.zero_rpow (by linarith : θ ≠ 0)] at hh
  obtain ⟨i,j,ep,gain⟩ := good
  obtain ⟨A,hA,B,hB,eP,hmax,hgain⟩ := zz16 (by linarith : 1 < θ)
    (mul_pos hQ (pow_pos ppos (i-j).natAbs)) (fun a (ha : a∈V i) => hu a (Finset.mem_filter.mp ha).1)
    (fun b (hb : b∈Z j) => hw b (Finset.mem_filter.mp hb).1) ep
  refine ⟨i,j,A,hA,B,hB,eP,hmax,?_,gain.trans hgain⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨zz0v (hA.trans (Finset.filter_subset _ _))
    (hB.trans (Finset.filter_subset _ _)) (fun _ _ _ _ h => h) (Finset.subset_insert ..),?_⟩
  intro h
  rw [← h] at hp
  exact (mem_residualPrimes.mp hp).2 (Finset.mem_insert_self ..)


/-- For a partition of the edges into rectangles, e is normalized edge mass
and m is normalized rectangle area. A quality budget w can be spent among
the rectangles whenever its sum and the sum of areas are at most one. -/
theorem exists_rectangle_quality {ι : Type*} (S : Finset ι) (e m w : ι → ℝ) {θ : ℝ}
    (hθ : 1 < θ) (he : ∀ i ∈ S, 0 ≤ e i) (hm : ∀ i ∈ S, 0 ≤ m i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hE : ∑ i ∈ S, e i = 1) (hA : ∑ i ∈ S, m i ≤ 1) (hW : ∑ i ∈ S, w i ≤ 1) :
    ∃ i ∈ S, 0 < e i ∧ w i*(m i)^(θ-1) ≤ (e i)^θ := by
  let t := 1/θ
  have θp : 0 < θ := by linarith
  have tp : 0 < t := one_div_pos.mpr θp
  have tc : 0 < 1-t := sub_pos.mpr ((div_lt_one θp).mpr hθ)
  let threshold := fun i => (w i)^t*(m i)^(1-t)
  have bound : ∑ i ∈ S, threshold i ≤ 1 := calc
    _ ≤ ∑ i ∈ S, (t*w i+(1-t)*m i) := Finset.sum_le_sum fun i hi =>
      Real.geom_mean_le_arith_mean2_weighted tp.le tc.le (hw i hi) (hm i hi) (by ring)
    _ ≤ 1 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      nlinarith [mul_nonneg tp.le (sub_nonneg.mpr hW),mul_nonneg tc.le (sub_nonneg.mpr hA)]
  suffices H : ∃ i ∈ S, 0 < e i ∧ threshold i ≤ e i by
    obtain ⟨i,hi,ep,h⟩ := H
    refine ⟨i,hi,ep,?_⟩
    have h' := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hw i hi) _) (Real.rpow_nonneg (hm i hi) _)) h θp.le
    rwa [Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (Real.rpow_nonneg (hm i hi) _),
      ← Real.rpow_mul (hw i hi),← Real.rpow_mul (hm i hi),
      show t*θ=1 by dsimp [t]; field_simp,
      show (1-t)*θ=θ-1 by dsimp [t]; field_simp,Real.rpow_one] at h'
  by_contra! h
  have H i (hi : i∈S) : e i ≤ threshold i := by
    rcases eq_or_lt_of_le (he i hi) with h0|ep
    · rw [← h0]; exact mul_nonneg (Real.rpow_nonneg (hw i hi) _) (Real.rpow_nonneg (hm i hi) _)
    · exact (h i hi ep).le
  have pos : 0 < ∑ i ∈ S, e i := by rw [hE]; norm_num
  obtain ⟨i,hi,ep⟩ := (Finset.sum_pos_iff_of_nonneg he).mp pos
  have hh := Finset.sum_lt_sum H ⟨i,hi,h i hi ep⟩
  linarith only [hh,hE,bound]

/-- The numerical core of KLL §11. Rectangle 0 includes the central level
and the permitted neighboring level on both sides. Rectangles 1 and 2
have valuation difference one. Their prime factors pay for their budgets. -/
theorem structured_three_rectangles (e m : Fin 3 → ℝ) {θ p : ℝ}
    (hθ : 1 < θ) (hp : 2 < p) (he : ∀ i, 0 ≤ e i) (hm : ∀ i, 0 ≤ m i)
    (hE : ∑ i, e i = 1) (hA : ∑ i, m i ≤ 1) :
    ∃ i, 0 < e i ∧ (if i=0 then 1-2/p else 1)*(m i)^(θ-1) ≤ (e i)^θ*(if i=0 then 1 else p) := by
  let w : Fin 3 → ℝ := fun i => if i=0 then 1-2/p else 1/p
  have pp : 0 < p := by linarith
  have wn (i : Fin 3) : 0 ≤ w i := by
    dsimp [w]; split_ifs
    · exact sub_nonneg.mpr ((div_le_one pp).mpr hp.le)
    · positivity
  have ws : ∑ i, w i ≤ 1 := by
    rw [Fin.sum_univ_three]
    norm_num [w,show (2:Fin 3) ≠ 0 by decide]
    ring_nf
    rfl
  obtain ⟨i,_,ep,h⟩ := exists_rectangle_quality Finset.univ e m w hθ
    (fun i _ => he i) (fun i _ => hm i) (fun i _ => wn i) hE hA ws
  refine ⟨i,ep,?_⟩
  by_cases hi : i=0
  · simpa only [hi,w,if_true,mul_one] using h
  · simp only [w,hi,if_false,one_mul] at h ⊢
    apply (div_le_iff₀ pp).mp
    simpa only [one_div,div_eq_inv_mul,mul_one] using h

private def centralLevels (r : ℤ) : Prop := r=0 ∨ r=1
private def leftRect (i : Fin 3) (r : ℤ) : Prop :=
  if i=0 then centralLevels r else if i=1 then r= -1 else r=0
private def rightRect (i : Fin 3) (r : ℤ) : Prop :=
  if i=0 then centralLevels r else if i=1 then r=0 else r= -1

private lemma sum_filtered_rectangle (U W : Finset ℝ) (A B : ℝ → Prop) (h : ℝ → ℝ → ℝ) :
    (∑ a ∈ U.filter A, ∑ b ∈ W.filter B, h a b) =
      ∑ a ∈ U, ∑ b ∈ W, if A a ∧ B b then h a b else 0 := by
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases H : A a <;> simp [H]

/-- Exact rectangle selection for a structured prime. The input r is the
signed displacement from the structured level, oriented so r=1 is the
direction retained with the center. Reversing r swaps numerators and denominators. -/
theorem structured_rectangle_step {θ p P : ℝ} (hθ : 1 < θ) (hp : 2 < p) (hP : 0 < P)
    {U W : Finset ℝ} {R : ℝ → ℝ → Prop} (hu : ∀ a ∈ U, 0 < a)
    (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W) (r : ℝ → ℤ)
    (hs : ∀ a ∈ U, ∀ b ∈ W, R a b →
      (r a=0 ∧ (r b= -1 ∨ r b=0 ∨ r b=1)) ∨ ((r a= -1 ∨ r a=1) ∧ r b=0)) :
    ∃ i : Fin 3, ∃ V ⊆ U, ∃ Z ⊆ W, 0 < inducedEdgeMass R V Z ∧ thetaMaximal θ R V Z ∧
      (∀ a ∈ V, if i=0 then r a=0 ∨ r a=1 else if i=1 then r a= -1 else r a=0) ∧
      (∀ b ∈ Z, if i=0 then r b=0 ∨ r b=1 else if i=1 then r b=0 else r b= -1) ∧
      (if i=0 then 1-2/p else 1)*gcdQuality θ (inducedEdgeMass R U W)
        (reciprocalMass U) (reciprocalMass W) P ≤ gcdQuality θ (inducedEdgeMass R V Z) (reciprocalMass V) (reciprocalMass Z)
          (P*(if i=0 then 1 else p)) := by
  let V (i : Fin 3) := U.filter (fun a => leftRect i (r a))
  let Z (i : Fin 3) := W.filter (fun b => rightRect i (r b))
  let E := inducedEdgeMass R U W
  let A := reciprocalMass U * reciprocalMass W
  let e := fun i => inducedEdgeMass R (V i) (Z i)/E
  let m := fun i => (reciprocalMass (V i)*reciprocalMass (Z i))/A
  obtain ⟨u,w⟩ := zz01 hu hw he
  have ap : 0 < A := mul_pos u w
  have hv (i) : ∀ a ∈ V i, 0 < a := fun a ha => hu a (Finset.mem_filter.mp ha).1
  have hz (i) : ∀ b ∈ Z i, 0 < b := fun b hb => hw b (Finset.mem_filter.mp hb).1
  have en i : 0 ≤ e i := div_nonneg (zz08 R (hv i) (hz i)) he.le
  have mn i : 0 ≤ m i := div_nonneg (mul_nonneg (Finset.sum_nonneg fun a ha =>
    (one_div_pos.mpr (hv i a ha)).le) (Finset.sum_nonneg fun b hb =>
    (one_div_pos.mpr (hz i b hb)).le)) ap.le
  have expand (f : ℝ → ℝ → ℝ) : (∑ i : Fin 3, ∑ a ∈ V i, ∑ b ∈ Z i, f a b) =
      ∑ a ∈ U, ∑ b ∈ W, ∑ i : Fin 3,
        if leftRect i (r a) ∧ rightRect i (r b) then f a b else 0 := by
    dsimp only [V,Z]; simp_rw [sum_filtered_rectangle]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hE : ∑ i, e i = 1 := by
    dsimp only [e,inducedEdgeMass]; rw [← Finset.sum_div,expand]
    apply (div_eq_iff he.ne').mpr
    rw [one_mul]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    by_cases hr : R a b
    · rcases hs a ha b hb hr with ⟨h,h'|h'|h'⟩|⟨h|h,h'⟩ <;>
        norm_num [Fin.sum_univ_three,leftRect,rightRect,centralLevels,h,h',hr,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
    · simp [hr]
  have hA : ∑ i, m i ≤ 1 := by
    dsimp only [m]
    rw [← Finset.sum_div,div_le_one ap]
    dsimp only [A,reciprocalMass]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [expand]
    apply Finset.sum_le_sum; intro a ha
    apply Finset.sum_le_sum; intro b hb
    rw [Fin.sum_univ_three]
    have pos : 0 ≤ (1/a)*(1/b) := by positivity [hu a ha,hw b hb]
    simp only [leftRect,rightRect,centralLevels]
    norm_num
    split_ifs <;> first | linarith | omega | grind
  obtain ⟨i,ep,H⟩ := structured_three_rectangles e m hθ hp en mn hE hA
  have ep' : 0 < inducedEdgeMass R (V i) (Z i) := (div_pos_iff_of_pos_right he).mp ep
  obtain ⟨v,z⟩ := zz01 (hv i) (hz i) ep'
  have pp : 0 < (if i=0 then (1:ℝ) else p) := by split_ifs <;> linarith
  have hh := H
  dsimp only [e,m,A,E] at hh
  rw [Real.div_rpow (mul_pos v z).le (mul_pos u w).le,Real.div_rpow ep'.le he.le] at hh
  have gain : (if i=0 then 1-2/p else 1)*gcdQuality θ E (reciprocalMass U) (reciprocalMass W) P ≤ gcdQuality θ (inducedEdgeMass R (V i) (Z i)) (reciprocalMass (V i)) (reciprocalMass (Z i))
        (P*(if i=0 then 1 else p)) := by
    dsimp only [gcdQuality,E]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (mul_pos u w) (θ-1)),
      ne_of_gt (Real.rpow_pos_of_pos he θ),ne_of_gt (Real.rpow_pos_of_pos (mul_pos v z) (θ-1))] at hh ⊢
    exact hh
  obtain ⟨V',hV,Z',hZ,ep'',hm,hg⟩ := zz16 hθ (mul_pos hP pp) (hv i) (hz i) ep'
  exact ⟨i,V',hV.trans (Finset.filter_subset ..),Z',hZ.trans (Finset.filter_subset ..),ep'',hm,
    fun a ha => (Finset.mem_filter.mp (hV ha)).2,fun b hb => (Finset.mem_filter.mp (hZ hb)).2,gain.trans hg⟩


/-- A bound on each off-diagonal cell in a row whose opposite marginal
outside the central column is at most C/p. The first factor pays 1/p
exactly, and every extra valuation step gives another p^(-1/θ). -/
theorem unbalanced_cell_bound {θ p C M e a b : ℝ} {d : ℕ} (hθ : 1 < θ) (hp : 0 < p)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1)
    (hb1 : b ≤ C/p) (hd : 1 ≤ d) (h : e^θ*p^d ≤ M*(a*b)^(θ-1)) :
    e ≤ (M*(C^(θ-1)))^(1/θ)/p * ((p^(1/θ))⁻¹)^(d-1) := by
  let t := 1/θ
  have ht : 0 < t := one_div_pos.mpr (by linarith)
  have θp : 0 < θ := by linarith
  have h1 : a*b ≤ C/p := (mul_le_of_le_one_left hb ha1).trans hb1
  have H := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg ha hb) h1 (by linarith)) hM)
  rw [Real.div_rpow hC hp.le] at H
  have pp := Real.rpow_pos_of_pos hp (θ-1)
  have H' : e^θ*(p^d * p^(θ-1)) ≤ M*C^(θ-1) := by
    rw [← mul_div_assoc] at H
    have := (le_div_iff₀ pp).mp H
    linarith only [this]
  have hd' : d=(d-1)+1 := by omega
  have split : p^d*p^(θ-1) = p^(d-1)*p^θ := by
    conv_lhs => lhs; rw [hd',pow_succ]
    have H : p^θ = p*p^(θ-1) := by
      conv_lhs => rw [show θ=1+(θ-1) by ring,Real.rpow_add hp,Real.rpow_one]
    rw [mul_assoc,← H]
  rw [split] at H'
  have lift := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg he _) (by positivity)) H' ht.le
  change (e^θ*(p^(d-1)*p^θ))^t ≤ (M*C^(θ-1))^t at lift
  have hθt : θ*t=1 := by dsimp [t]; field_simp
  rw [Real.mul_rpow (Real.rpow_nonneg he _) (by positivity),
    Real.mul_rpow (pow_nonneg hp.le _) (Real.rpow_nonneg hp.le _),
    ← Real.rpow_mul he,← Real.rpow_mul hp.le,hθt,Real.rpow_one,Real.rpow_one,
    ← Real.rpow_natCast_mul hp.le,mul_comm _ t,Real.rpow_mul_natCast hp.le] at lift
  change e ≤ (M*C^(θ-1))^t/p*((p^t)⁻¹)^(d-1)
  rw [inv_pow,← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hp t) _)).mpr
    ((le_div_iff₀ hp).mpr (by simpa only [mul_assoc] using lift))

/-- The resulting mass beyond the nearest two signed levels is summably
small. A fixed geometric kernel controls both sides of the central level. -/
theorem unbalanced_row_tail (S : Finset ℤ) (k : ℤ) (e : ℤ → ℝ) {B x : ℝ}
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hx' : x ≤ 4/5)
    (h : ∀ l ∈ S, 2 ≤ (k-l).natAbs → e l ≤ B*x^((k-l).natAbs-1)) :
    ∑ l ∈ S.filter (fun l => 2 ≤ (k-l).natAbs), e l ≤ 16*B*x := by
  let T := S.filter (fun l => 2 ≤ (k-l).natAbs)
  have cell (l) (hl : l∈T) : e l ≤ (25/16*B*x)*(4/5:ℝ)^(k-l).natAbs := by
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hl
    have h1 : (k-l).natAbs-1 = ((k-l).natAbs-2)+1 := by omega
    have h2 : (k-l).natAbs = ((k-l).natAbs-2)+2 := by omega
    apply (h l hs hd).trans
    rw [h1,pow_succ]
    conv_rhs => rhs; rw [h2,pow_add]
    nlinarith only [mul_nonneg (mul_nonneg hB hx)
      (sub_nonneg.mpr (pow_le_pow_left₀ hx hx' ((k-l).natAbs-2)))]
  have H := Finset.sum_le_sum cell
  rw [← Finset.mul_sum] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (zz0u T k) (by positivity)).trans
    (by nlinarith [mul_nonneg hB hx]))


/-- A finite tail bound independent of how many primes occur in the graph. -/
theorem zz25 {S : Finset ℕ} {z : ℝ} (hz : 1 ≤ z)
    (hS : ∀ n ∈ S, z < (n:ℝ)) : ∑ n ∈ S, 1/(n:ℝ)^2 ≤ 2/z := by
  have hsub : S ⊆ Finset.Ioo ⌊z⌋₊ (S.sup id+1) := by
    intro n hn
    exact Finset.mem_Ioo.mpr ⟨(Nat.floor_lt (by linarith)).mpr (hS n hn),
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
  simp only [one_div]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans
    ((sum_Ioo_inv_sq_le (α := ℝ) _ _).trans (div_le_div_of_nonneg_left (by norm_num)
      (by linarith) (Nat.lt_floor_add_one z).le))

/-- KLL §8's multiplicative weight for removing the exceptional tail. -/
def tailWeight (z : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => z < (p:ℝ)), Real.exp (4*z/p)

/-- The total excess of the local Euler factors is bounded uniformly in z. -/
theorem zz0i (S : Finset ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hs : ∀ p ∈ S, p.Prime) : ∑ p ∈ S, (tailWeight z p-1)/p ≤ 2*(Real.exp 4-1) := by
  let T := S.filter (fun p : ℕ => z < (p:ℝ))
  have piece (p) (hp : p∈S) : (tailWeight z p-1)/(p:ℝ) =
      if z < (p:ℝ) then (Real.exp (4*z/p)-1)/p else 0 := by
    by_cases h : z < (p:ℝ) <;> simp [tailWeight,(hs p hp).primeFactors,Finset.prod_filter,h]
  rw [Finset.sum_congr rfl piece,← Finset.sum_filter]
  change (∑ p ∈ T, (Real.exp (4*z/p)-1)/p) ≤ _
  have zn : 0 < z := by linarith
  have pos : 0 ≤ Real.exp 4-1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have cell p (hp : p∈T) : (Real.exp (4*z/p)-1)/p ≤ (Real.exp 4-1)*z*(1/(p:ℝ)^2) := by
    have gt := (Finset.mem_filter.mp hp).2
    have pp : 0 < (p:ℝ) := zn.trans gt
    have frac := (div_le_one pp).mpr gt.le
    have H : Real.exp ((z/p)*4+(1-z/p)*0) ≤ (z/p)*Real.exp 4+(1-z/p)*Real.exp 0 :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (div_nonneg zn.le pp.le) (sub_nonneg.mpr frac) (by ring)
    rw [mul_zero,add_zero,Real.exp_zero,mul_one,div_mul_eq_mul_div,mul_comm z] at H
    apply (div_le_iff₀ pp).mpr
    field_simp at H ⊢
    nlinarith only [H]
  have H := Finset.sum_le_sum cell
  rw [← Finset.mul_sum] at H
  have bound := zz25 hz (fun p (hp : p∈T) => (Finset.mem_filter.mp hp).2)
  refine H.trans ((mul_le_mul_of_nonneg_left bound (mul_nonneg pos zn.le)).trans_eq ?_)
  field_simp


/-- Expanding the tail weight reduces its mean value on a family to bounds
for the subfamilies whose members contain a specified set of prime factors.
For reciprocal weights this permits the unweighted primitive-numerator bound
to be applied after dividing the numerators by the selected product. -/
theorem tailWeight_transfer {S P : Finset ℕ} (a : ℕ → ℝ) {A z : ℝ} (hA : 0≤A)
    (hz : 1≤z) (hP : ∀ p ∈ P, p.Prime) (hs : ∀ n ∈ S, n.primeFactors ⊆ P)
    (H : ∀ D ⊆ P, (∑ n ∈ S.filter (fun n : ℕ => D ⊆ n.primeFactors), a n) ≤
      A/(∏ p ∈ D, (p:ℝ))) :
    ∑ n ∈ S, a n*tailWeight z n ≤ A*Real.exp (2*(Real.exp 4-1)) := by
  let g := fun p : ℕ => tailWeight z p - 1
  have pos p (hp : p∈P) : 0 ≤ g p := by
    dsimp only [g,tailWeight]
    apply sub_nonneg.mpr
    exact Finset.one_le_prod fun q _ => Real.one_le_exp (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have eq1 n : tailWeight z n = ∏ p ∈ n.primeFactors, (1+g p) := by
    unfold tailWeight
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases h : z<(p:ℝ) <;> simp [g,tailWeight,prime.primeFactors,Finset.prod_filter,h]
  have expand n (hn : n∈S) : tailWeight z n =
      ∑ D ∈ P.powerset, if D ⊆ n.primeFactors then ∏ p ∈ D, g p else 0 := by
    rw [eq1 n,Finset.prod_one_add,← Finset.sum_filter]
    congr 1
    ext D
    simp only [Finset.mem_powerset,Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (hs n hn),h⟩,And.right⟩
  have sum_eq : (∑ n ∈ S, a n*tailWeight z n) =
      ∑ D ∈ P.powerset, (∑ n ∈ S.filter (fun n : ℕ => D ⊆ n.primeFactors), a n)*(∏ p ∈ D,g p) := by
    calc
      _ = ∑ n ∈ S, ∑ D ∈ P.powerset, if D ⊆ n.primeFactors then a n*(∏ p ∈ D,g p) else 0 := by
        apply Finset.sum_congr rfl; intro n hn
        rw [expand n hn,Finset.mul_sum]
        simp only [mul_ite,mul_zero]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul,Finset.sum_filter,ite_mul,zero_mul]
  rw [sum_eq]
  calc
    _ ≤ ∑ D ∈ P.powerset, (A/(∏ p ∈ D,(p:ℝ)))*(∏ p ∈ D,g p) :=
      Finset.sum_le_sum fun D hD => mul_le_mul_of_nonneg_right (H D (Finset.mem_powerset.mp hD))
        (Finset.prod_nonneg fun p hp => pos p (Finset.mem_powerset.mp hD hp))
    _ = A*∏ p ∈ P, (1+g p/p) := by
      rw [Finset.prod_one_add,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      rw [Finset.prod_div_distrib]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply (Finset.prod_le_prod (fun p hp => add_nonneg zero_le_one (div_nonneg (pos p hp) (Nat.cast_nonneg _)))
        fun p _ => (by linarith only [Real.add_one_le_exp (g p/p)] : 1+g p/p ≤ Real.exp (g p/p))).trans
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (zz0i P hz hP)


/-- KLL §10 edge pruning. Each prime supplies a negligible set of forbidden
edges and a first-moment estimate for its unequal-level edges. Intersecting
the permitted sets and truncating the weighted sum loses at most one eighth
of the total edge mass. The conclusion includes the zero-mean case. -/
theorem prune_structured_edges {ι κ : Type*} (E : Finset ι) (P : Finset κ)
    (w : ι → ℝ) (weight : κ → ℝ) (good different : κ → ι → Prop)
    (error freq : κ → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) (hz : ∀ p ∈ P, 0 ≤ weight p)
    (bad : ∀ p ∈ P, (∑ e ∈ E.filter (fun e => ¬good p e), w e) ≤ error p)
    (he : ∑ p ∈ P, error p ≤ (∑ e ∈ E, w e)/16)
    (rare : ∀ p ∈ P, (∑ e ∈ E.filter (fun e => good p e ∧ different p e), w e) ≤ freq p) :
    ∃ F ⊆ E, (7/8:ℝ)*(∑ e ∈ E, w e) ≤ ∑ e ∈ F, w e ∧
      ∀ e ∈ F, (∀ p ∈ P, good p e) ∧
        (∑ p ∈ P.filter (fun p => different p e), weight p)*(∑ e ∈ E, w e) ≤
          16 * ∑ p ∈ P, weight p*freq p := by
  let G := E.filter (fun e => ∀ p ∈ P, good p e)
  let B := ∑ p ∈ P, weight p*freq p
  let M := ∑ e ∈ E, w e
  let cost := fun e => ∑ p ∈ P.filter (fun p => different p e), weight p
  let F := G.filter (fun e => cost e*M ≤ 16*B)
  have badTotal : M-∑ e ∈ G, w e ≤ M/16 := by
    have point (e) (h : e∈E) : w e - (if ∀ p ∈ P, good p e then w e else 0) ≤
        ∑ p ∈ P, if ¬good p e then w e else 0 := by
      split_ifs with hh
      · rw [sub_self]; apply Finset.sum_nonneg; intro p hp; split_ifs <;> simp [hw e h]
      · push Not at hh
        obtain ⟨p,hp,hn⟩ := hh
        rw [sub_zero]
        have H := Finset.single_le_sum (f := fun q => if ¬good q e then w e else 0)
          (fun q _ => by split_ifs <;> simp [hw e h]) hp
        simpa only [if_pos hn] using H
    have H := Finset.sum_le_sum point
    dsimp only [M,G]
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := E) (t := P)] at H
    simp_rw [← Finset.sum_filter] at H
    exact H.trans ((Finset.sum_le_sum bad).trans he)
  have moment : ∑ e ∈ G, w e*cost e ≤ B := by
    dsimp only [cost,B]
    simp_rw [Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro p hp
    calc
      _ = (∑ e ∈ G.filter (fun e => different p e), w e)*weight p := by
        simp only [G,Finset.sum_mul,Finset.sum_filter,ite_mul,zero_mul]
      _ ≤ (∑ e ∈ E.filter (fun e => good p e ∧ different p e), w e)*weight p := by
        apply mul_le_mul_of_nonneg_right _ (hz p hp)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e h
          obtain ⟨hG,hd⟩ := Finset.mem_filter.mp h
          obtain ⟨hE,hg⟩ := Finset.mem_filter.mp hG
          exact Finset.mem_filter.mpr ⟨hE,hg p hp,hd⟩
        · exact fun e h _ => hw e (Finset.mem_filter.mp h).1
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (rare p hp) (hz p hp)
  have wn e (hg : e∈G) := hw e (Finset.mem_filter.mp hg).1
  have cn e : 0 ≤ cost e := Finset.sum_nonneg fun p hp => hz p (Finset.mem_filter.mp hp).1
  have bp : 0 ≤ B := (Finset.sum_nonneg fun e he => mul_nonneg (wn e he) (cn e)).trans moment
  have mp : 0 ≤ M := Finset.sum_nonneg hw
  let T := G.filter (fun e => ¬ cost e*M ≤ 16*B)
  have split : (∑ e ∈ F, w e)+(∑ e ∈ T, w e)=∑ e ∈ G, w e :=
    Finset.sum_filter_add_sum_filter_not .. 
  have tail : ∑ e ∈ T, w e ≤ M/16 := by
    by_contra! high
    have pos : 0 < ∑ e ∈ T, w e := (by positivity : 0 ≤ M/16).trans_lt high
    obtain ⟨e,het,hep⟩ := (Finset.sum_pos_iff_of_nonneg (fun e (h : e∈T) => wn e (Finset.mem_filter.mp h).1)).mp pos
    have strict {e} (h : e∈T) := lt_of_not_ge (Finset.mem_filter.mp h).2
    have H := Finset.sum_lt_sum (s := T) (f := fun e => w e*(16*B)) (g := fun e => (w e*cost e)*M)
      (fun e h => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (strict h).le (wn e (Finset.mem_filter.mp h).1))
      ⟨e,het,by rw [mul_assoc]; exact mul_lt_mul_of_pos_left (strict het) hep⟩
    rw [← Finset.sum_mul,← Finset.sum_mul] at H
    have H' : (∑ e ∈ T, w e*cost e) ≤ B :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e he _ => mul_nonneg (wn e he) (cn e))).trans moment
    nlinarith only [H,mul_nonneg mp (sub_nonneg.mpr H'),mul_nonneg bp (sub_nonneg.mpr high.le)]
  refine ⟨F,(Finset.filter_subset ..).trans (Finset.filter_subset ..),by linarith only [split,tail,badTotal],?_⟩
  intro e he
  exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,(Finset.mem_filter.mp he).2⟩

/-- In a sharp prime's central row, levels at distance at least two have
summably small total edge mass. The two adjacent levels together carry
at most a constant times 1/p. Transposing gives both column bounds. -/
theorem sharp_row_estimates (S : Finset ℤ) (k : ℤ) (b e : ℤ → ℝ)
    {θ p C M a : ℝ} (hθ : 1 < θ) (hθ' : θ ≤ 3) (hp : 2 ≤ p)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : ∀ j ∈ S, 0 ≤ b j) (he : ∀ j ∈ S, 0 ≤ e j)
    (hc : ∀ j ∈ S, j ≠ k → b j ≤ C/p)
    (hn : ∀ j ∈ S, j ≠ k → (e j)^θ*p^(k-j).natAbs ≤ M*(a*b j)^(θ-1)) :
    let B := (M*C^(θ-1))^(1/θ)/p
    (∑ j ∈ S.filter (fun j => 2 ≤ (k-j).natAbs), e j) ≤ 16*B*(p^(1/θ))⁻¹ ∧
    (∑ j ∈ S.filter (fun j => (k-j).natAbs=1), e j) ≤ 2*B := by
  let B := (M*C^(θ-1))^(1/θ)/p
  have pp : 0 < p := by linarith
  have tp : 0 < θ := by linarith
  have Bn : 0 ≤ B := div_nonneg (Real.rpow_nonneg (mul_nonneg hM (Real.rpow_nonneg hC _)) _) pp.le
  have hroot : (5/4:ℝ) ≤ p^(1/θ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (Real.rpow_nonneg pp.le _) tp).mp
    rw [← Real.rpow_mul pp.le,one_div_mul_cancel tp.ne',Real.rpow_one]
    calc
      _ ≤ (5/4:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ'
      _ ≤ p := by norm_num; linarith
  have bound {j} (hj : j∈S) (hd : 1 ≤ (k-j).natAbs) :
      e j ≤ B*((p^(1/θ))⁻¹)^((k-j).natAbs-1) := by
    have neq : j≠k := by rintro rfl; simp at hd
    exact unbalanced_cell_bound hθ pp hC hM (he j hj) ha (hb j hj) ha' (hc j hj neq) hd (hn j hj neq)
  constructor
  · apply unbalanced_row_tail S k e Bn (inv_nonneg.mpr (Real.rpow_nonneg pp.le _))
    · have h := one_div_le_one_div_of_le (by norm_num : 0 < (5/4:ℝ)) hroot
      norm_num [one_div] at h ⊢
      exact h
    · exact fun j hj hd => bound hj (by omega)
  · let T := S.filter (fun j => (k-j).natAbs=1)
    have sub : T ⊆ {k-1,k+1} := by
      intro j hj
      have H := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have qty : T.card ≤ 2 := (Finset.card_le_card sub).trans Finset.card_le_two
    calc
      _ ≤ ∑ _j ∈ T, B := Finset.sum_le_sum fun j hj => by
        obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hj
        simpa only [hd,Nat.sub_self,pow_zero,mul_one] using bound hs hd.ge
      _ ≤ 2*B := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast qty) Bn

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- The exact graphs used before structured pruning. -/
structure ExactRationalGCDGraph (R : ℝ → ℝ → Prop) where
  U : Finset ℝ
  W : Finset ℝ
  P : Finset ℕ
  f : ℕ → ℤ
  g : ℕ → ℤ
  primes : ∀ p ∈ P, p.Prime
  levels : ∀ p ∈ P, (∀ a ∈ U, vertexVal p a = f p) ∧ (∀ b ∈ W, vertexVal p b = g p)
  posU : ∀ a ∈ U, 0 < a
  posW : ∀ b ∈ W, 0 < b
  posE : 0 < inducedEdgeMass R U W

namespace ExactRationalGCDGraph
variable {R : ℝ → ℝ → Prop}

def factor (G : ExactRationalGCDGraph R) : ℝ :=
  ∏ p ∈ G.P, (p:ℝ)^(G.f p-G.g p).natAbs

theorem factor_pos (G : ExactRationalGCDGraph R) : 0 < G.factor :=
  Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (G.primes p hp).pos) _

def quality (G : ExactRationalGCDGraph R) (θ : ℝ) : ℝ :=
  gcdQuality θ (inducedEdgeMass R G.U G.W) (reciprocalMass G.U) (reciprocalMass G.W) G.factor

def bonus (G : ExactRationalGCDGraph R) (N : ℕ) (M : ℝ) : ℝ :=
  ∏ p ∈ G.P, if N < p ∧ G.f p ≠ G.g p then M else 1

theorem bonus_pos (G : ExactRationalGCDGraph R) (N : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < G.bonus N M := Finset.prod_pos fun _ _ => by split <;> positivity

def residual (G : ExactRationalGCDGraph R) := residualPrimes R G.U G.W G.P

def delta (θ M : ℝ) (p : ℕ) := 2*M/((((1/2:ℝ)-1/θ)/40)^θ*p)

def Sharp (G : ExactRationalGCDGraph R) (θ M : ℝ) (p : ℕ) : Prop :=
  let V := fun k => G.U.filter (fun a => vertexVal p a=k)
  let Z := fun l => G.W.filter (fun b => vertexVal p b=l)
  (∃ k : ℤ, 1-2*delta θ M p ≤ reciprocalMass (V k)/reciprocalMass G.U ∧
             1-2*delta θ M p ≤ reciprocalMass (Z k)/reciprocalMass G.W) ∧
  ∀ i j : ℤ, i≠j →
    gcdQuality θ (inducedEdgeMass R (V i) (Z j)) (reciprocalMass (V i)) (reciprocalMass (Z j))
      (G.factor*(p:ℝ)^(i-j).natAbs) < M*G.quality θ

/-- Recording one exact cell preserves all previously recorded levels. -/
private def record (G : ExactRationalGCDGraph R) {p : ℕ} (h : p ∈ G.residual)
    {i j : ℤ} {A B : Finset ℝ} (hA : A ⊆ G.U.filter (fun a => vertexVal p a=i))
    (hB : B ⊆ G.W.filter (fun b => vertexVal p b=j)) (hE : 0 < inducedEdgeMass R A B) :
    ExactRationalGCDGraph R where
  U := A
  W := B
  P := insert p G.P
  f := Function.update G.f p i
  g := Function.update G.g p j
  primes q hq := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact zz0a h
    · exact G.primes q hq
  levels q hq := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa only [Function.update_self] using
        And.intro (fun a ha => (Finset.mem_filter.mp (hA (x := a) ha)).2)
          (fun b hb => (Finset.mem_filter.mp (hB (x := b) hb)).2)
    · have hne : q ≠ p := fun eq => (mem_residualPrimes.mp h).2 (eq ▸ hq)
      simp only [Function.update_of_ne hne]
      exact ⟨fun a ha => (G.levels q hq).1 a (Finset.mem_filter.mp (hA ha)).1,
             fun b hb => (G.levels q hq).2 b (Finset.mem_filter.mp (hB hb)).1⟩
  posU a ha := G.posU a (Finset.mem_filter.mp (hA ha)).1
  posW b hb := G.posW b (Finset.mem_filter.mp (hB hb)).1
  posE := hE

private theorem prod_record {α : Type*} [CommMonoid α] (G : ExactRationalGCDGraph R)
    {p : ℕ} (hp : p ∉ G.P) (i j : ℤ) (F : ℕ → ℤ → ℤ → α) :
    (∏ q ∈ insert p G.P, F q (Function.update G.f p i q) (Function.update G.g p j q)) =
      (∏ q ∈ G.P, F q (G.f q) (G.g q)) * F p i j := by
  rw [Finset.prod_insert hp, mul_comm]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hne : q ≠ p := fun eq => hp (eq ▸ hq)
  simp [hne]

/-- The first iteration of §8 terminates in an exact graph in which every
residual prime is sharp. The quotient by the bonus retains every off-diagonal gain. -/
theorem iterate_nonsharp {θ M : ℝ} (hθ : 2 < θ) (hθ' : θ ≤ 3) (hM : 0 < M)
    (N : ℕ) (cut : ∀ p : ℕ, N < p → delta θ M p ≤ 1/4)
    (G : ExactRationalGCDGraph R) (hm : thetaMaximal θ R G.U G.W)
    (large : ∀ p ∈ G.residual, N < p) :
    ∃ H : ExactRationalGCDGraph R, H.U ⊆ G.U ∧ H.W ⊆ G.W ∧ G.P ⊆ H.P ∧
      (∀ p ∈ G.P, H.f p = G.f p ∧ H.g p = G.g p) ∧
      thetaMaximal θ R H.U H.W ∧ (∀ p ∈ H.residual, N < p ∧ H.Sharp θ M p) ∧
      G.quality θ / G.bonus N M ≤ H.quality θ / H.bonus N M := by
  classical
  by_cases allsharp : ∀ p ∈ G.residual, G.Sharp θ M p
  · exact ⟨G,by rfl,by rfl,by rfl,fun _ _ => ⟨rfl,rfl⟩,hm,
      fun p hp => ⟨large p hp,allsharp p hp⟩,le_rfl⟩
  push Not at allsharp
  obtain ⟨p,hp,bad⟩ := allsharp
  obtain ⟨i,j,A,hA,B,hB,hE,hmax,hlt,gain⟩ := nonsharp_prime_step hθ hθ' G.factor_pos hM
    G.P hp G.posU G.posW G.posE (cut p (large p hp)) bad
  let K := G.record hp hA hB hE
  have ltK : K.residual ⊂ G.residual := hlt
  have hnp := (mem_residualPrimes.mp hp).2
  have old (q) (hq : q ∈ G.P) : K.f q = G.f q ∧ K.g q = G.g q := by
    have hn : q ≠ p := fun eq => hnp (eq ▸ hq)
    simp [K,record,hn]
  have factorK : K.factor = G.factor*(p:ℝ)^(i-j).natAbs :=
    prod_record G hnp i j (fun q k l => (q:ℝ)^(k-l).natAbs)
  have bonusK : K.bonus N M = G.bonus N M * (if i=j then 1 else M) := by
    let F := fun (q : ℕ) (k l : ℤ) => if N < q ∧ k ≠ l then M else 1
    have hh : F p i j = (if i=j then 1 else M) := by
      by_cases eq : i=j <;> simp [F,large p hp,eq]
    exact (prod_record G hnp i j F).trans (congrArg (G.bonus N M * ·) hh)
  have incr : (if i=j then 1 else M)*G.quality θ ≤ K.quality θ := by
    unfold quality
    rw [factorK]
    exact gain
  have step : G.quality θ / G.bonus N M ≤ K.quality θ / K.bonus N M := by
    apply (div_le_div_iff₀ (G.bonus_pos N hM) (K.bonus_pos N hM)).mpr
    rw [bonusK]
    calc
      _ = ((if i=j then 1 else M)*G.quality θ)*G.bonus N M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right incr (G.bonus_pos N hM).le
  obtain ⟨H,u,w,ps,fg,m,sharp,q⟩ := iterate_nonsharp hθ hθ' hM N cut K hmax
    (fun q hq => large q ((Finset.ssubset_iff_subset_ne.mp ltK).1 hq))
  refine ⟨H,u.trans (hA.trans (Finset.filter_subset ..)),w.trans (hB.trans (Finset.filter_subset ..)),
    (Finset.subset_insert ..).trans ps,?_,m,sharp,step.trans q⟩
  intro q hq
  obtain ⟨hf,hg⟩ := fg q (Finset.mem_insert_of_mem hq)
  exact ⟨hf.trans (old q hq).1,hg.trans (old q hq).2⟩
termination_by G.residual.card
decreasing_by exact Finset.card_lt_card ltK

end ExactRationalGCDGraph
end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- A uniform unweighted bound for primitive families with a fixed coprimality
condition also controls the tail-weighted sum at the same height and modulus. -/
theorem zz1w {x A z : ℝ} {m : ℕ} (hA : 0 ≤ A) (hz : 1 ≤ z)
    (H : ∀ T : Finset ℕ, (∀ a ∈ T, 0 < a ∧ (a:ℝ) ≤ x ∧ a.Coprime m) →
      (∀ a ∈ T, ∀ b ∈ T, a ∣ b → a=b) → (∑ a ∈ T, 1/(a:ℝ)) ≤ A)
    (S : Finset ℕ) (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ x ∧ a.Coprime m)
    (prim : ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a=b) :
    (∑ a ∈ S, tailWeight z a / a) ≤ A * Real.exp (2*(Real.exp 4-1)) := by
  let P := S.biUnion Nat.primeFactors
  have hP (p) (hp : p ∈ P) : p.Prime := by
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors h
  have sub (a) (ha : a ∈ S) : a.primeFactors ⊆ P :=
    fun _ h => Finset.mem_biUnion.mpr ⟨a,ha,h⟩
  simp_rw [div_eq_inv_mul]
  apply tailWeight_transfer (a := fun n : ℕ => (n:ℝ)⁻¹) hA hz hP sub
  intro D hD
  let d := ∏ p ∈ D, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (hP p (hD hp)).pos
  let B := S.filter (fun n : ℕ => D ⊆ n.primeFactors)
  let T := B.image (· / d)
  have divides (n) (hn : n ∈ B) : d ∣ n :=
    (Finset.prod_dvd_prod_of_subset D n.primeFactors id (Finset.mem_filter.mp hn).2).trans
      (Nat.prod_primeFactors_dvd n)
  have cancel (n) (hn : n ∈ B) : n / d * d = n := Nat.div_mul_cancel (divides n hn)
  have inject : Set.InjOn (fun n : ℕ => n / d) B := by
    intro a ha b hb eq
    exact (cancel a ha).symm.trans ((congrArg (· * d) eq).trans (cancel b hb))
  have bound := H T (by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    have h := hs n (Finset.mem_filter.mp hn).1
    have pos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd h.1 (divides n hn)) hd
    refine ⟨pos,(by exact_mod_cast Nat.div_le_self n d : (↑(n/d):ℝ) ≤ n).trans h.2.1,?_⟩
    exact Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (divides n hn)) h.2.2) (by
    intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    have dvd := mul_dvd_mul hab (dvd_refl d)
    rw [cancel u hu,cancel v hv] at dvd
    rw [prim u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 dvd])
  have sum_eq : (∑ n ∈ B, (n:ℝ)⁻¹) = (∑ t ∈ T, 1/(t:ℝ))/(d:ℝ) := by
    rw [Finset.sum_div,Finset.sum_image inject]
    apply Finset.sum_congr rfl
    intro n hn
    have e : (↑(n/d):ℝ)*(d:ℝ) = n := by exact_mod_cast cancel n hn
    rw [← e,one_div,mul_inv_rev,div_eq_mul_inv,mul_comm]
  rw [sum_eq]
  simpa [d] using div_le_div_of_nonneg_right bound (Nat.cast_nonneg d)

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section
open ExactRationalGCDGraph

/-- Phase one, starting with trivial prime data. The constant depends only
on the small-prime cutoff. Each new large unequal pair earns a factor M. -/
theorem sharp_exact_subgraph {θ M : ℝ} (hθ : 2 < θ) (hθ' : θ ≤ 3) (hM : 0 < M)
    (N : ℕ) (cut : ∀ p : ℕ, N < p → delta θ M p ≤ 1/4)
    {R : ℝ → ℝ → Prop} {U W : Finset ℝ} (hu : ∀ a ∈ U, 0 < a)
    (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W) :
    ∃ H : ExactRationalGCDGraph R, H.U ⊆ U ∧ H.W ⊆ W ∧ thetaMaximal θ R H.U H.W ∧
      (∀ p ∈ H.residual, N < p ∧ H.Sharp θ M p) ∧
      H.bonus N M * (((1/11:ℝ)^θ)^(N+1) * gcdQuality θ (inducedEdgeMass R U W)
        (reciprocalMass U) (reciprocalMass W) 1) ≤ H.quality θ := by
  let S := (residualPrimes R U W ∅).filter (· ≤ N)
  obtain ⟨V,hV,Z,hZ,f,g,ep,exactS,large,q⟩ := smallPrimes_subgraph hθ.le hθ' N ∅
    (by norm_num : (0:ℝ) < 1) hu hw he
  let F := ∏ p ∈ S, (p:ℝ)^(f p-g p).natAbs
  have primes (p) (hp : p ∈ S) : p.Prime := zz0a (Finset.mem_filter.mp hp).1
  have hF : 0 < F := Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (primes p hp).pos) _
  obtain ⟨A,hA,B,hB,e,m,q'⟩ := zz16 (by linarith : 1 < θ) hF
    (fun a ha => hu a (hV ha)) (fun b hb => hw b (hZ hb)) ep
  let G : ExactRationalGCDGraph R := {
    U := A, W := B, P := S, f := f, g := g, primes := primes,
    levels := fun p hp => ⟨fun a ha => (exactS p hp).1 a (hA ha),
                            fun b hb => (exactS p hp).2 b (hB hb)⟩,
    posU := fun a ha => hu a (hV (hA ha)), posW := fun b hb => hw b (hZ (hB hb)), posE := e }
  have lb (p) (hp : p ∈ G.residual) : N < p := by
    apply large p
    simp only [Finset.empty_union]
    exact zz0v hA hB (fun _ _ _ _ h => h) (Finset.Subset.refl S) hp
  obtain ⟨H,u,w,_,_,hm,hs,gain⟩ := iterate_nonsharp hθ hθ' hM N cut G m lb
  refine ⟨H,u.trans (hA.trans hV),w.trans (hB.trans hZ),hm,hs,?_⟩
  have one : G.bonus N M = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp [not_lt.mpr (Finset.mem_filter.mp (show p∈S from hp)).2]
  rw [one,div_one] at gain
  rw [mul_comm]
  apply (le_div_iff₀ (H.bonus_pos N hM)).mp
  have start := q
  simp only [one_mul] at start
  exact start.trans (q'.trans gain)

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem zz1p {D P : Finset ℕ} (h : D ⊆ P) (prime : ∀ p ∈ P, p.Prime)
    {n : ℕ} (hn : n ≠ 0) :
    D ⊆ n.primeFactors ↔ (∏ p ∈ D, p) ∣ n := by
  constructor
  · intro hd
    exact (Finset.prod_dvd_prod_of_subset _ _ id hd).trans (Nat.prod_primeFactors_dvd n)
  · intro hd p hp
    exact (Nat.mem_primeFactors_of_ne_zero hn).mpr
      ⟨prime p (h hp),(Finset.dvd_prod_of_mem id hp).trans hd⟩

/-- Exact mean of 2 to the number of distinct prime factors of gcd(n,Q)
over one period. -/
private theorem mean_divisor_subsets {Q : ℕ} (hQ : 0 < Q) :
    (∑ n ∈ Finset.Ioc 0 Q, (2:ℝ)^(Q.gcd n).primeFactors.card) =
      Q * ∏ p ∈ Q.primeFactors, (1+1/(p:ℝ)) := by
  let P := Q.primeFactors
  let I := Finset.Ioc 0 Q
  have pr p (hp : p ∈ P) := Nat.prime_of_mem_primeFactors hp
  have eqn (n : ℕ) :
      (2:ℝ)^(Q.gcd n).primeFactors.card =
      ∑ D ∈ P.powerset, if (∏ p ∈ D, p) ∣ n then (1:ℝ) else 0 := by
    have hsub := Nat.primeFactors_mono (Nat.gcd_dvd_left Q n) hQ.ne'
    have hset : P.powerset.filter (fun D => (∏ p ∈ D, p) ∣ n) = (Q.gcd n).primeFactors.powerset := by
      ext D
      simp only [Finset.mem_filter,Finset.mem_powerset]
      constructor
      · rintro ⟨hs,hd⟩
        exact (zz1p hs pr (Nat.gcd_ne_zero_left hQ.ne')).mpr
          (Nat.dvd_gcd ((zz1p hs pr hQ.ne').mp hs) hd)
      · intro hs
        exact ⟨hs.trans hsub,((zz1p (hs.trans hsub) pr (Nat.gcd_ne_zero_left hQ.ne')).mp hs).trans
          (Nat.gcd_dvd_right Q n)⟩
    rw [← Finset.sum_filter,hset,Finset.sum_const,Finset.card_powerset]
    simp
  rw [Finset.sum_congr rfl (fun n _ => eqn n),Finset.sum_comm,Finset.prod_one_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  have hs := Finset.mem_powerset.mp hD
  have hd := (zz1p hs pr hQ.ne').mp hs
  have pos : 0 < ∏ p ∈ D, p := Nat.pos_of_dvd_of_pos hd hQ
  rw [← Finset.sum_filter,Finset.sum_const,Nat.Ioc_filter_dvd_card_eq_div]
  simp only [nsmul_eq_mul,mul_one,one_div,Finset.prod_inv_distrib]
  rw [Nat.cast_div hd (Nat.cast_ne_zero.mpr pos.ne'),div_eq_mul_inv,Nat.cast_prod]

private theorem zz13 (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, 1/(p:ℝ)^2) ≤ 11/12 := by
  let S := insert 2 (Finset.Ioo 2 (P.sup id + 1))
  have sub : P ⊆ S := by
    intro p hp
    by_cases h : p=2
    · exact Finset.mem_insert.mpr (Or.inl h)
    exact Finset.mem_insert_of_mem (Finset.mem_Ioo.mpr
      ⟨lt_of_le_of_ne (pr p hp).two_le (Ne.symm h),Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩)
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)).trans
  dsimp only [S]
  rw [Finset.sum_insert (by simp)]
  have h := sum_Ioo_inv_sq_le (α := ℝ) 2 (P.sup id + 1)
  simp only [one_div]
  norm_num at h ⊢
  linarith

/-- Count the multiples of a for which gcd(n,Q)/a is squarefree. -/
private theorem squarefree_quotient_frequency {Q a : ℕ} (hQ : 0 < Q) (ha : a ∣ Q) :
    (Q:ℝ)/(12*a) ≤ ((Finset.Ioc 0 Q).filter
      (fun n => a ∣ n ∧ Squarefree (Q.gcd n/a))).card := by
  let I := Finset.Ioc 0 Q
  let P := Q.primeFactors
  have apos := Nat.pos_of_dvd_of_pos ha hQ
  let hit := fun (c n : ℕ) => if c ∣ n then (1:ℝ) else 0
  let good := fun n => a ∣ n ∧ Squarefree (Q.gcd n/a)
  have count (c : ℕ) : (∑ n ∈ I, hit c n) = (↑(Q/c):ℝ) := by
    simp only [hit,← Finset.sum_filter,Finset.sum_const,I,Nat.Ioc_filter_dvd_card_eq_div,
      nsmul_eq_mul,mul_one]
  have point (n : ℕ) : hit a n ≤ (if good n then 1 else 0) + ∑ p ∈ P, hit (a*(p*p)) n := by
    have nn : 0 ≤ ∑ p ∈ P, hit (a*(p*p)) n :=
      Finset.sum_nonneg fun _ _ => by dsimp only [hit]; split <;> norm_num
    by_cases hd : a ∣ n
    · by_cases hg : good n
      · simp [hit,hd,hg] at *
      have bad : ¬ Squarefree (Q.gcd n/a) := fun h => hg ⟨hd,h⟩
      simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not] at bad
      obtain ⟨p,pp,hpp⟩ := bad
      have hh : a*(p*p) ∣ Q.gcd n := by
        have e := mul_dvd_mul (dvd_refl a) hpp
        rwa [Nat.mul_div_cancel' (Nat.dvd_gcd ha hd)] at e
      have hp : p ∈ P := (Nat.mem_primeFactors_of_ne_zero hQ.ne').mpr
        ⟨pp,((dvd_mul_right p p).trans (dvd_mul_left (p*p) a)).trans (hh.trans (Nat.gcd_dvd_left ..))⟩
      have H := Finset.single_le_sum (f := fun p => hit (a*(p*p)) n)
        (fun _ _ => by dsimp only [hit]; split <;> norm_num) hp
      simpa only [hit,if_pos hd,if_neg hg,zero_add,if_pos (hh.trans (Nat.gcd_dvd_right ..))] using H
    · simp only [hit,if_neg hd]
      positivity
  have agg := Finset.sum_le_sum (s := I) (fun n _ => point n)
  rw [count,Finset.sum_add_distrib,Finset.sum_comm (s := I) (t := P)] at agg
  simp only [count] at agg
  have ct : (∑ n ∈ I, if good n then (1:ℝ) else 0) = (I.filter good).card := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [ct] at agg
  have hcost : (∑ p ∈ P, (↑(Q/(a*(p*p))):ℝ)) ≤ (Q:ℝ)/a * (11/12) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (zz13 P
      (fun _ h => Nat.prime_of_mem_primeFactors h)) (by positivity : 0 ≤ (Q:ℝ)/a))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    apply Nat.cast_div_le.trans_eq
    push_cast
    ring
  rw [Nat.cast_div ha (Nat.cast_ne_zero.mpr apos.ne')] at agg
  change (Q:ℝ)/(12*a) ≤ ((I.filter good).card:ℝ)
  have eq : (Q:ℝ)/(12*a) = (Q:ℝ)/a/12 := by ring
  rw [eq]
  linarith

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- Finite Behrend bound in terms of the allowed primes. The period Q may be
any common multiple of the primitive family. -/
theorem zz2d {Q : ℕ} (hQ : 0 < Q) (S : Finset ℕ)
    (hs : ∀ a ∈ S, a ∣ Q) (prim : ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a=b) (k : ℕ) :
    (∑ a ∈ S, 1/(a:ℝ)) ≤
      12*((2:ℝ)^k + (∏ p ∈ Q.primeFactors, (1+1/(p:ℝ)))/Real.sqrt (k+1)) := by
  let I := Finset.Ioc 0 Q
  let F := fun n : ℕ => S.filter (fun a => a ∣ n ∧ Squarefree (Q.gcd n/a))
  let width := fun n : ℕ => (Q.gcd n).primeFactors.card
  let t := Real.sqrt ((k:ℝ)+1)
  have tpos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have localBound (n : ℕ) :
      ((F n).card:ℝ) ≤ (2:ℝ)^k + (2:ℝ)^(width n)/t := by
    have hp : 0 < Q.gcd n := Nat.gcd_pos_of_pos_left n hQ
    have H := zz1x (F n) (Q.gcd n).primeFactors hp
      (fun a ha b hb => prim a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      (fun a ha => by
        obtain ⟨ha,hd,hf⟩ := Finset.mem_filter.mp ha
        have d := Nat.dvd_gcd (hs a ha) hd
        exact ⟨d,hf,Nat.primeFactors_mono (Nat.div_dvd_of_dvd d) hp.ne'⟩)
    change (width n+1)*(F n).card^2 ≤ 4^width n at H
    have H' : ((width n:ℝ)+1)*((F n).card:ℝ)^2 ≤ ((2:ℝ)^width n)^2 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num only [Nat.reducePow,show (2:ℝ)^2=4 by norm_num]
      exact_mod_cast H
    by_cases hk : width n ≤ k
    · have c : ((F n).card:ℝ) ≤ 2^width n := by
        nlinarith only [H',mul_nonneg (Nat.cast_nonneg (width n) : (0:ℝ) ≤ _) (sq_nonneg ((F n).card:ℝ)),
          show 0 ≤ (2:ℝ)^width n by positivity]
      exact (c.trans (pow_le_pow_right₀ (by norm_num) hk)).trans
        (le_add_of_nonneg_right (by positivity))
    · have a : (k:ℝ)+1 ≤ (width n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (le_of_not_ge hk)
      have ht : t^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
      have Ht := (mul_le_mul_of_nonneg_right a (sq_nonneg ((F n).card:ℝ))).trans H'
      have c : ((F n).card:ℝ)*t ≤ 2^width n := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,ht,mul_comm]
        exact Ht
      exact ((le_div_iff₀ tpos).mpr c).trans (le_add_of_nonneg_left (by positivity))
  have lb (a) (ha : a ∈ S) := squarefree_quotient_frequency hQ (hs a ha)
  have lo : (Q:ℝ)/12 * ∑ a ∈ S, 1/(a:ℝ) ≤ ∑ n ∈ I, ((F n).card:ℝ) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a ∈ S, (((I.filter (fun n => a ∣ n ∧ Squarefree (Q.gcd n/a))).card):ℝ) :=
        Finset.sum_le_sum (fun a ha => (by ring : (Q:ℝ)/12*(1/a) = Q/(12*a)).le.trans (lb a ha))
      _ = _ := by
        simp only [F,Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,Nat.cast_zero]
        exact Finset.sum_comm
  have hi := Finset.sum_le_sum (s := I) (fun n _ => localBound n)
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const] at hi
  simp only [I,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,width,mean_divisor_subsets hQ] at hi
  have h := lo.trans hi
  apply (le_of_mul_le_mul_left (a := (Q:ℝ)/12) _ (by positivity))
  exact h.trans_eq (by dsimp only [t]; ring)

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private def modulusRatio (m : ℕ) := ∏ p ∈ m.primeFactors, primeRatio p

private theorem zz06 (m : ℕ) : 0 < modulusRatio m :=
  zero_lt_one.trans_le (Finset.one_le_prod fun _ hp => zz00 (Nat.prime_of_mem_primeFactors hp))

private theorem zz1s (m : ℕ) :
    (m.totient:ℝ)*modulusRatio m = m := by
  have h : (m.totient:ℝ) = m * ∏ p ∈ m.primeFactors, (1-(p:ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv]
      using congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors m)
  have e : (∏ p ∈ m.primeFactors, (1-(p:ℝ)⁻¹)) = (modulusRatio m)⁻¹ := by
    rw [modulusRatio,← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ hp => (zz1o (Nat.prime_of_mem_primeFactors hp)).symm
  rw [h,e,mul_assoc,inv_mul_cancel₀ (zz06 m).ne',mul_one]

private theorem coprime_prime_product {Q m : ℕ} (hm : 0 < m) (hcop : Q.Coprime m)
    {x : ℝ} (hmx : (m:ℝ) ≤ x) (hs : ∀ p ∈ Q.primeFactors, (p:ℝ) ≤ x) :
    (∏ p ∈ Q.primeFactors, (1+1/(p:ℝ))) * modulusRatio m ≤ primeProduct x := by
  have loc p (hp : p ∈ Q.primeFactors) : 1+1/(p:ℝ) ≤ primeRatio p := by
    have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    unfold primeRatio
    apply (le_div_iff₀ (by linarith)).mpr
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun p _ => by positivity) loc)
    (zz06 m).le).trans
  rw [modulusRatio,← Finset.prod_union hcop.disjoint_primeFactors]
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p h),Nat.prime_of_mem_primeFactors h⟩
    · exact Nat.mem_primesLE.mpr ⟨Nat.le_floor
        ((by exact_mod_cast Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors h) : (p:ℝ) ≤ m).trans hmx),Nat.prime_of_mem_primeFactors h⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h <;> exact zero_le_one.trans (zz00 (Nat.prime_of_mem_primeFactors h))
  · exact fun p hp _ => zz00 (Nat.prime_of_mem_primesLE hp)

/-- Removing the primes of a modulus at most x squared costs at most a
constant times one plus log log x. -/
private theorem modulusRatio_loglog :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : ℝ) (m : ℕ), 1 ≤ Real.log x → 0 < x → 0 < m →
      (m:ℝ) ≤ x^2 → modulusRatio m ≤ C*(1+Real.log (Real.log x)) := by
  obtain ⟨A,hA,upper⟩ := zz0o
  let B := Real.exp (2/Real.log 2)
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨max 1 (4*A*B),le_max_left ..,?_⟩
  intro x m hx xp hm hmx
  let L := Real.log x
  let P := m.primeFactors
  let small := P.filter (fun p : ℕ => (p:ℝ) ≤ 2*L)
  let big := P.filter (fun p : ℕ => ¬(p:ℝ) ≤ 2*L)
  have hL : 1 ≤ L := hx
  have lp : 0 < L := by linarith
  have pr (p) (hp : p ∈ P) := Nat.prime_of_mem_primeFactors hp
  have lo : (∏ p ∈ small, primeRatio p) ≤ A*Real.log (2*(2*L)) := by
    apply le_trans _ (upper _ (by linarith))
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (Finset.mem_filter.mp hp).2,pr p (Finset.mem_filter.mp hp).1⟩
    · exact fun p hp => zero_le_one.trans (zz00 (pr p (Finset.mem_filter.mp hp).1))
    · exact fun p hp _ => zz00 (Nat.prime_of_mem_primesLE hp)
  have card : (P.card:ℝ)*Real.log 2 ≤ 2*L := by
    have hpow : 2^P.card ≤ m := by
      calc
        _ = ∏ _p ∈ P, 2 := by simp
        _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => (pr p hp).two_le
        _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^P.card)
      ((by exact_mod_cast hpow : (2:ℝ)^P.card ≤ m).trans hmx)
    simpa [Real.log_pow,L] using hh
  have hi : (∏ p ∈ big, primeRatio p) ≤ B := by
    have point p (hp : p ∈ big) : primeRatio p ≤ Real.exp (1/L) := by
      have gt := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have den : 0 < (p:ℝ)-1 := by linarith
      unfold primeRatio
      apply le_trans _ (Real.add_one_le_exp (1/L))
      apply (div_le_iff₀ den).mpr
      field_simp
      nlinarith only [gt,hL]
    apply (Finset.prod_le_prod (fun p hp => (zz00 (pr p (Finset.mem_filter.mp hp).1)).trans' zero_le_one) point).trans
    rw [Finset.prod_const,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hc : (big.card:ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ P)
    rw [mul_one_div,div_le_div_iff₀ lp hl2]
    exact (mul_le_mul_of_nonneg_right hc hl2.le).trans card
  have e : (∏ p ∈ small, primeRatio p)*(∏ p ∈ big, primeRatio p) = modulusRatio m :=
    Finset.prod_filter_mul_prod_filter_not .. 
  rw [← e]
  apply (mul_le_mul lo hi (Finset.prod_nonneg fun p hp => zero_le_one.trans
    (zz00 (pr p (Finset.mem_filter.mp hp).1))) (by positivity [Real.log_nonneg (by linarith : 1 ≤ 2*(2*L))])).trans
  have hlog : Real.log (2*(2*L)) ≤ 4*(1+Real.log L) := by
    rw [show 2*(2*L)=4*L by ring,Real.log_mul (by norm_num) lp.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),Real.log_nonneg hL]
  calc
    _ ≤ A*(4*(1+Real.log L))*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by linarith)) (Real.exp_pos _).le
    _ = (4*A*B)*(1+Real.log L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith [Real.log_nonneg hL])

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- The coprime unweighted Behrend bound needed in the §8 numerator sums. -/
theorem coprime_behrend_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (m : ℕ), 3 ≤ x → 0 < m → (m:ℝ) ≤ x^2 →
    ∀ S : Finset ℕ, (∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ x ∧ a.Coprime m) →
      (∀ a ∈ S, ∀ b ∈ S, a ∣ b → a=b) →
      (∑ a ∈ S, 1/(a:ℝ)) ≤ C*(m.totient/m:ℝ)*Real.log x/Real.sqrt (Real.log (Real.log x)) := by
  obtain ⟨A,hA,hprime⟩ := zz0o
  obtain ⟨B,hB,hmod⟩ := modulusRatio_loglog
  refine ⟨12*(16*B+6*A),by positivity,?_⟩
  intro x m hx hm hmx S hs prim
  let L := Real.log x
  let u := Real.log L
  let k := ⌊u/2⌋₊
  let Q := ∏ a ∈ S, a
  let F := ∏ p ∈ Q.primeFactors, (1+1/(p:ℝ))
  have xp : 0 < x := by linarith
  have lp : 1 < L := by
    apply (Real.lt_log_iff_exp_lt xp).mpr
    exact Real.exp_one_lt_d9.trans_le (by linarith)
  have up : 0 < u := Real.log_pos lp
  have ep : Real.exp u = L := Real.exp_log (by linarith)
  have qpos : 0 < Q := Finset.prod_pos fun a ha => (hs a ha).1
  have pr (p) (hp : p ∈ Q.primeFactors) : (p:ℝ) ≤ x^2 := by
    obtain ⟨a,ha,dvd⟩ := ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff id).mp
      (Nat.dvd_of_mem_primeFactors hp)
    have h := hs a ha
    exact ((by exact_mod_cast Nat.le_of_dvd h.1 dvd : (p:ℝ) ≤ a).trans h.2.1).trans (by nlinarith)
  have cop : Q.Coprime m := Nat.coprime_prod_left_iff.mpr fun a ha => (hs a ha).2.2
  have fp := coprime_prime_product hm cop hmx pr
  have fm : F * modulusRatio m ≤ 3*A*L := by
    apply fp.trans ((hprime _ (by nlinarith)).trans _)
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ xp.ne'),Real.log_pow]
    dsimp only [L]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    calc
      _ ≤ A*(3*Real.log x) := mul_le_mul_of_nonneg_left (by norm_num; linarith [show 1 < Real.log x from lp]) (by linarith)
      _ = _ := by ring
  have small : (2:ℝ)^k ≤ Real.exp (u/2) := by
    calc
      _ ≤ (Real.exp 1)^k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp (k:ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr (Nat.floor_le (by positivity))
  have sqrtk : Real.sqrt u ≤ 2*Real.sqrt ((k:ℝ)+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt up.le,mul_pow,Real.sq_sqrt (by positivity)]
    have hh := Nat.lt_floor_add_one (u/2)
    dsimp only [k]; linarith
  have sqrts : Real.sqrt u ≤ 1+u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt up.le]; nlinarith [sq_nonneg u]
  have poly : (1+u)^2 ≤ 16*Real.exp (u/2) := by
    have h := Real.pow_div_factorial_le_exp (u/2) (by positivity) 2
    norm_num only [Nat.factorial,Nat.cast_ofNat,Nat.reduceMul,Nat.cast_one] at h
    nlinarith only [h,Real.add_one_le_exp (u/2),Real.one_le_exp (by positivity : 0 ≤ u/2)]
  have hmod' := hmod x m lp.le xp hm hmx
  change modulusRatio m ≤ B*(1+u) at hmod'
  have b1 : (2:ℝ)^k*modulusRatio m*Real.sqrt u ≤ 16*B*L := by
    apply (mul_le_mul (mul_le_mul small hmod' (zz06 m).le (Real.exp_pos _).le)
      sqrts (Real.sqrt_nonneg _) (by positivity)).trans
    calc
      _ = B*Real.exp (u/2)*(1+u)^2 := by ring
      _ ≤ B*Real.exp (u/2)*(16*Real.exp (u/2)) := mul_le_mul_of_nonneg_left poly (by positivity)
      _ = 16*B*L := by
        have e : Real.exp (u/2)*Real.exp (u/2) = L := by rw [← Real.exp_add,show u/2+u/2=u by ring,ep]
        linear_combination 16*B*e
  have fn : 0 ≤ F := Finset.prod_nonneg fun _ _ => by positivity
  have b2 : F/Real.sqrt ((k:ℝ)+1)*modulusRatio m*Real.sqrt u ≤ 6*A*L := by
    apply (mul_le_mul_of_nonneg_left sqrtk (mul_nonneg (div_nonneg fn (Real.sqrt_nonneg _)) (zz06 m).le)).trans
    have ht : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    calc
      _ = 2*(F*modulusRatio m) := by field_simp
      _ ≤ _ := by linarith only [fm]
  have bound := zz2d qpos S (fun a ha => Finset.dvd_prod_of_mem id ha) prim k
  change (∑ a ∈ S, 1/(a:ℝ)) ≤ 12*(2^k+F/Real.sqrt ((k:ℝ)+1)) at bound
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (zz06 m).le)
    (Real.sqrt_nonneg u)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr up)).mpr
  apply (le_of_mul_le_mul_right _ (zz06 m))
  have htot : (m.totient:ℝ)/m * modulusRatio m = 1 := by
    rw [div_mul_eq_mul_div,zz1s,div_self (by exact_mod_cast hm.ne')]
  change _ ≤ 12*(16*B+6*A)*((m.totient:ℝ)/m)*L*modulusRatio m
  rw [show 12*(16*B+6*A)*((m.totient:ℝ)/m)*L*modulusRatio m =
    12*(16*B+6*A)*L*((m.totient:ℝ)/m*modulusRatio m) by ring,htot,mul_one]
  linarith only [H,b1,b2]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

theorem zz2b :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x z : ℝ) (m : ℕ), 3 ≤ x → 1 ≤ z → 0 < m → (m:ℝ) ≤ x^2 →
    ∀ S : Finset ℕ, (∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ x ∧ a.Coprime m) →
      (∀ a ∈ S, ∀ b ∈ S, a ∣ b → a=b) →
      (∑ a ∈ S, tailWeight z a/a) ≤ C*(m.totient/m:ℝ)*Real.log x/Real.sqrt (Real.log (Real.log x)) := by
  obtain ⟨C,hC,H⟩ := coprime_behrend_bound
  refine ⟨C*Real.exp (2*(Real.exp 4-1)),by positivity,?_⟩
  intro x z m hx hz hm hmx S hs hp
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  apply (zz1w (by positivity) hz (H x m hx hm hmx) S hs hp).trans_eq
  ring

private theorem zz05 {z : ℝ} (hz : 1≤z) (n : ℕ) : 1 ≤ tailWeight z n :=
  Finset.one_le_prod fun p _ => Real.one_le_exp (div_nonneg (by linarith) (Nat.cast_nonneg _))

private theorem tailWeight_prime_le {z : ℝ} {p : ℕ} (hp : p.Prime) :
    tailWeight z p ≤ Real.exp 4 := by
  by_cases h : z<(p:ℝ)
  · simp only [tailWeight,hp.primeFactors,Finset.filter_singleton,h,if_true,Finset.prod_singleton]
    apply Real.exp_le_exp.mpr
    exact (div_le_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr (by linarith)
  · simpa only [tailWeight,hp.primeFactors,Finset.prod_filter,Finset.prod_singleton,if_neg h] using (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4))

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem supportWeight_prime_pow (v : ℕ → ℝ) (Q : Finset ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hv : ∀ p : ℕ, p.Prime → 0 ≤ v p ∧ v p ≤ K) {m d : ℕ} (hm : 0 < m) (hd : IsPrimePow d) :
    supportWeight v Q (d*m) ≤ K*supportWeight v Q m := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hd
  have nn : 0 ≤ ∏ q ∈ m.primeFactors, v q :=
    Finset.prod_nonneg fun _ h => (hv _ (Nat.prime_of_mem_primeFactors h)).1
  simp only [supportWeight,Nat.primeFactors_mul (pow_pos hp.pos k).ne' hm.ne',
    Nat.primeFactors_prime_pow hk.ne' hp,Finset.singleton_union,Finset.disjoint_insert_left]
  split_ifs with h h' h'
  · by_cases hh : p ∈ m.primeFactors
    · rw [Finset.insert_eq_of_mem hh]
      exact le_mul_of_one_le_left nn hK
    · rw [Finset.prod_insert hh]
      exact mul_le_mul_of_nonneg_right (hv _ hp).2 nn
  · exact False.elim (h' h.2)
  · exact mul_nonneg (zero_le_one.trans hK) nn
  · simp

private theorem zz1d (T : Finset ℕ) (v : ℕ → ℝ)
    (pr : ∀ p ∈ T, p.Prime) (hv : ∀ p : ℕ, p.Prime → 0 ≤ v p)
    {B : ℝ} (avg : (∑ p ∈ T, (v p-1)/p) ≤ B) :
    (∏ p ∈ T, (1+v p/(p-1))) ≤ Real.exp B * ∏ p ∈ T, primeRatio p := by
  have loc (p) (hp : p∈T) : 1+v p/(p-1) ≤ Real.exp ((v p-1)/p) * primeRatio p := by
    have pn : (1:ℝ) < p := by exact_mod_cast (pr p hp).one_lt
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((v p-1)/p))
      (zero_le_one.trans (zz00 (pr p hp))))
    apply le_of_eq
    unfold primeRatio
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
    ring
  have H := Finset.prod_le_prod (fun p hp => add_nonneg zero_le_one
    (div_nonneg (hv p (pr p hp)) (sub_nonneg.mpr (by exact_mod_cast (pr p hp).one_le)))) loc
  rw [Finset.prod_mul_distrib,← Real.exp_sum] at H
  exact H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr avg)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (zz00 (pr p hp))))

/-- Mean value estimate with sieving primes for multiplicative functions that
depend only on the prime support. K bounds the individual factors. -/
private theorem supportWeight_sifted_count {K B : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℕ → ℝ), (∀ p : ℕ, p.Prime → 0 ≤ v p ∧ v p ≤ K) →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∑ p ∈ T, (v p-1)/p) ≤ B) →
    ∀ (Q : Finset ℕ) (x : ℝ), 1 ≤ x →
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, supportWeight v Q n) *
      (∏ p ∈ Nat.primesLE ⌊x⌋₊ ∩ Q, primeRatio p) ≤ C*x := by
  obtain ⟨A,hA,upper⟩ := zz0o
  let k := K*(Real.log 4+4)+2
  have hk : 0 ≤ k := by dsimp [k]; positivity [zero_le_one.trans hK]
  refine ⟨k*Real.exp B*A,by positivity,?_⟩
  intro v hv avg Q x hx
  let P := Nat.primesLE ⌊x⌋₊
  let T := P \ Q
  let Z := ∏ p ∈ P ∩ Q, primeRatio p
  have pr p (hp : p∈T) := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun _ h => zero_le_one.trans
    (zz00 (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp h).1))
  have hprod : (∏ p ∈ T,primeRatio p)*Z = primeProduct x := by
    have hd : Disjoint (P \ Q) (P ∩ Q) := Finset.disjoint_left.mpr fun p hp h =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp h).2
    dsimp only [T,Z]
    rw [← Finset.prod_union hd,Finset.sdiff_union_inter]
    rfl
  have eq : (∏ p ∈ P, if p∈Q then (1:ℝ) else 1+v p/(p-1)) =
      ∏ p ∈ T, (1+v p/(p-1)) := by
    dsimp only [T]
    rw [Finset.sdiff_eq_filter,Finset.prod_filter]; simp
  have he := zz1d T v pr (fun p hp => (hv p hp).1) (avg T pr)
  have harm := (zz19 v (fun p hp => (hv p hp).1) Q hx).trans (eq.le.trans he)
  have H := supportWeight_average (supportWeight v Q) (zero_le_one.trans hK)
    (zz1h v Q (fun p hp => (hv p hp).1)) (supportWeight_prime_pow v Q hK hv) hx
  have hh := mul_le_mul_of_nonneg_right (H.trans (mul_le_mul_of_nonneg_left harm
    (show 0 ≤ k*x by positivity [zero_lt_one.trans_le hx]))) hZ
  apply le_of_mul_le_mul_left (a := Real.log (2*x)) _ (Real.log_pos (by linarith))
  change Real.log (2*x)*(_*Z) ≤ _
  change Real.log (2*x)*_*Z ≤ k*x*(Real.exp B*_)*Z at hh
  nlinarith only [hh,congrArg (fun e => k*x*Real.exp B*e) hprod,
    mul_le_mul_of_nonneg_left (upper x hx) (show 0 ≤ k*x*Real.exp B by positivity [zero_lt_one.trans_le hx])]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem zz21 (z : ℝ) (n : ℕ) : (∏ p ∈ n.primeFactors, tailWeight z p) = tailWeight z n := by
  unfold tailWeight
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  by_cases gt : z < (p:ℝ) <;> simp [pp.primeFactors,Finset.prod_filter,gt]

/-- Mean value used for the two denominator ranges of §8. The empty sieving
set gives the unrestricted estimate with weight h(n)n/φ(n). -/
theorem zz1z :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Finset ℕ) (x z : ℝ), 1 ≤ x → 1 ≤ z →
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Disjoint n.primeFactors Q),
      tailWeight z n * modulusRatio n) *
      (∏ p ∈ Nat.primesLE ⌊x⌋₊ ∩ Q, primeRatio p) ≤ C*x := by
  let K := 2*Real.exp 4
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤4)]
  obtain ⟨C,hC,H⟩ := supportWeight_sifted_count (B := 4*(Real.exp 4-1)+2) hK
  refine ⟨C,hC,?_⟩
  intro Q x z hx hz
  let v := fun p : ℕ => tailWeight z p*primeRatio p
  have ratio (p) (pp : p.Prime) : primeRatio p ≤ 2 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    exact (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
  have hv (p) (pp : p.Prime) : 0 ≤ v p ∧ v p ≤ K := by
    have hp := zz00 pp
    have hh := zz05 hz p
    exact ⟨mul_nonneg (by linarith) (by linarith),(mul_le_mul (tailWeight_prime_le pp)
      (ratio p pp) (by linarith) (Real.exp_pos _).le).trans_eq (mul_comm ..)⟩
  have avg (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
      (∑ p ∈ T, (v p-1)/p) ≤ 4*(Real.exp 4-1)+2 := by
    have loc (p) (hp : p ∈ T) :
        (v p-1)/p ≤ 2*((tailWeight z p-1)/p)+2*(1/(p:ℝ)^2) := by
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (ht p hp).two_le
      have pp : 0 < (p:ℝ) := by linarith
      have hr : primeRatio p-1 ≤ 2/p := by
        have hden : 0 < (p:ℝ)-1 := by linarith
        have eq : primeRatio p-1 = 1/((p:ℝ)-1) := by unfold primeRatio; field_simp; ring
        rw [eq]
        exact (div_le_div_iff₀ hden pp).mpr (by linarith)
      have d := mul_le_mul_of_nonneg_left (ratio p (ht p hp)) (sub_nonneg.mpr (zz05 hz p))
      apply (div_le_iff₀ pp).mpr
      dsimp only [v]
      have eq : (2*((tailWeight z p-1)/p)+2*(1/(p:ℝ)^2))*p = 2*(tailWeight z p-1)+2/p := by field_simp
      rw [eq]
      linarith only [d,hr]
    have h := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
    linarith only [h,zz0i T hz ht,zz13 T ht]
  have cell (n : ℕ) : supportWeight v Q n = if Disjoint n.primeFactors Q then tailWeight z n*modulusRatio n else 0 := by
    simp only [supportWeight,v,Finset.prod_mul_distrib,zz21,modulusRatio]
  simpa only [cell,Finset.sum_filter] using H v hv avg Q x hx

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- Simultaneous structured-prime reduction. Orient the displacement r
towards larger absolute valuations, and select the signs of the centers
to be processed by choosing S. Keeping S fixed before the iteration is
valid because the cross condition is inherited by induced subgraphs. -/
theorem zz2c {θ : ℝ} (hθ : 1 < θ)
    (S : Finset ℕ) (hp : ∀ p ∈ S, 2 < p) (r : ℕ → ℝ → ℤ)
    {U W : Finset ℝ} {R : ℝ → ℝ → Prop} (hu : ∀ a ∈ U, 0 < a)
    (hw : ∀ b ∈ W, 0 < b) (he : 0 < inducedEdgeMass R U W)
    (hm : thetaMaximal θ R U W) {Q : ℝ} (hQ : 0 < Q)
    (cross : ∀ p ∈ S, ∀ a ∈ U, ∀ b ∈ W, R a b →
      (r p a=0 ∧ (r p b= -1 ∨ r p b=0 ∨ r p b=1)) ∨
      ((r p a= -1 ∨ r p a=1) ∧ r p b=0)) :
    ∃ V ⊆ U, ∃ Z ⊆ W, ∃ i : ℕ → Fin 3, 0 < inducedEdgeMass R V Z ∧ thetaMaximal θ R V Z ∧
      (∀ p ∈ S, (∀ a ∈ V, if i p=0 then r p a=0 ∨ r p a=1 else if i p=1 then r p a= -1 else r p a=0) ∧
        (∀ b ∈ Z, if i p=0 then r p b=0 ∨ r p b=1 else if i p=1 then r p b=0 else r p b= -1)) ∧
      (∏ p ∈ S, if i p=0 then 1-2/(p:ℝ) else 1) *
        gcdQuality θ (inducedEdgeMass R U W) (reciprocalMass U) (reciprocalMass W) Q ≤
      gcdQuality θ (inducedEdgeMass R V Z) (reciprocalMass V) (reciprocalMass Z)
        (Q*∏ p ∈ S, if i p=0 then 1 else (p:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨U,by rfl,W,by rfl,0,he,hm,by simp,by simp⟩
  | @insert p T fresh ih =>
    obtain ⟨V,hV,Z,hZ,i,e,_,recT,gain⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
      (fun q hq => cross q (Finset.mem_insert_of_mem hq))
    let F := ∏ q ∈ T, if i q=0 then 1 else (q:ℝ)
    have fp : 0 < F := Finset.prod_pos fun q hq => by
      have h := hp q (Finset.mem_insert_of_mem hq)
      split <;> positivity
    have pp : 2 < (p:ℝ) := by exact_mod_cast hp p (Finset.mem_insert_self ..)
    obtain ⟨j,A,hA,B,hB,ep,m,lv,lw,one⟩ := structured_rectangle_step hθ pp (mul_pos hQ fp)
      (fun a ha => hu a (hV ha)) (fun b hb => hw b (hZ hb)) e (r p)
      (fun a ha b hb => cross p (Finset.mem_insert_self ..) a (hV ha) b (hZ hb))
    let i' := Function.update i p j
    have old (q) (hq : q ∈ T) : i' q = i q :=
      Function.update_of_ne (show q ≠ p from fun eq => fresh (eq ▸ hq)) ..
    have cur : i' p = j := Function.update_self ..
    refine ⟨A,hA.trans hV,B,hB.trans hZ,i',ep,m,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · simpa only [cur] using And.intro lv lw
      · rw [old q hq]
        exact ⟨fun a ha => (recT q hq).1 a (hA ha),fun b hb => (recT q hq).2 b (hB hb)⟩
    · let loss := fun (q : ℕ) (j : Fin 3) => if j=0 then 1-2/(q:ℝ) else 1
      let mult := fun (q : ℕ) (j : Fin 3) => if j=0 then 1 else (q:ℝ)
      have update (f : ℕ → Fin 3 → ℝ) : (∏ q ∈ insert p T,f q (i' q)) =
          f p j * ∏ q ∈ T, f q (i q) := by
        rw [Finset.prod_insert fresh,cur]
        exact congrArg (_ * ·) (Finset.prod_congr rfl fun q hq => congrArg (f q) (old q hq))
      have nonneg : 0 ≤ loss p j := by
        dsimp only [loss]; split
        · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr pp.le)
        · norm_num
      change (∏ q ∈ insert p T,loss q (i' q))*_ ≤ gcdQuality _ _ _ _ (Q*∏ q ∈ insert p T,mult q (i' q))
      rw [update loss,update mult,mul_assoc]
      apply (mul_le_mul_of_nonneg_left gain nonneg).trans
      simpa only [F,mult,loss,mul_assoc,mul_comm,mul_left_comm] using one

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- The §8 common-neighbor reduction at exponent three. All selected left
vertices meet the same right vertex, and the remaining right vertices have
positive degree. The edge mass controls the original cubic quality. -/
theorem cubic_common_neighbor {R : ℝ → ℝ → Prop} {U W : Finset ℝ}
    (hu : ∀ a ∈ U, 0 < a) (hw : ∀ b ∈ W, 0 < b) (ep : 0 < inducedEdgeMass R U W)
    (hm : thetaMaximal 3 R U W) :
    ∃ b₀ ∈ W, ∃ V ⊆ U, ∃ Z ⊆ W, (∀ a ∈ V, R a b₀) ∧ (∀ b ∈ Z, ∃ a ∈ V, R a b) ∧
      gcdQuality 3 (inducedEdgeMass R U W) (reciprocalMass U) (reciprocalMass W) 1 ≤
        (3/2:ℝ)*inducedEdgeMass R V Z := by
  let E := inducedEdgeMass R U W
  let u := reciprocalMass U
  let w := reciprocalMass W
  obtain ⟨up,wp⟩ := zz01 hu hw ep
  change 0 < u at up
  change 0 < w at wp
  let col := fun b => ∑ a ∈ U, if R a b then 1/a else 0
  have ne : W.Nonempty := by by_contra! h; simp [w,reciprocalMass,h] at wp
  obtain ⟨b,hb,maxb⟩ := W.exists_max_image col ne
  have repr : E = ∑ j ∈ W, col j * (1/j) := by
    dsimp only [E,inducedEdgeMass,col]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul,ite_mul,zero_mul]
  have cmax : E ≤ col b*w := by
    rw [repr]
    change _ ≤ col b * ∑ j ∈ W, 1/j
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (maxb j hj) (one_div_pos.mpr (hw j hj)).le
  have cw : E/w ≤ col b := (div_le_iff₀ wp).mpr cmax
  have col_le : col b ≤ u := by
    apply Finset.sum_le_sum
    intro a ha
    split <;> simp [le_of_lt (hu a ha)]
  have full : E ≤ u*w := cmax.trans (mul_le_mul_of_nonneg_right col_le wp.le)
  let s := (2/3:ℝ)*(E/u)
  have sp : 0 ≤ s := mul_nonneg (by norm_num) (div_nonneg ep.le up.le)
  have row (a) (ha : a∈U) : s*(1/a) ≤ ∑ j ∈ W, if R a j then (1/a)*(1/j) else 0 := by
    have h := maximal_row_degree (by norm_num : (1:ℝ)<3) hm hu hw ep ha
    have hh := mul_le_mul_of_nonneg_left h (one_div_pos.mpr (hu a ha)).le
    rw [Finset.mul_sum] at hh
    simp only [mul_ite,mul_zero,show (1-1/3:ℝ)=2/3 by norm_num] at hh
    simpa only [s,E,u,mul_comm (1/a) ((2/3:ℝ)*_)] using hh
  obtain ⟨V,hV,Z,hZ,hroot,meet,weight,mass⟩ := common_neighbor_subgraph U W R
    (fun a => 1/a) (fun b => 1/b) row cw
  refine ⟨b,hb,V,hV,Z,hZ,hroot,meet,?_⟩
  have hh := (mul_le_mul_of_nonneg_left weight sp).trans mass
  change s*(E/w) ≤ inducedEdgeMass R V Z at hh
  have bound : E^2/(u*w) ≤ (3/2:ℝ)*inducedEdgeMass R V Z := by
    dsimp only [s] at hh
    linarith only [hh,show (2/3:ℝ)*(E/u)*(E/w)=(2/3)*(E^2/(u*w)) by ring]
  change gcdQuality 3 E u w 1 ≤ _
  apply le_trans _ bound
  rw [gcdQuality,show (3:ℝ)-1=2 by norm_num,Real.rpow_two,Real.rpow_ofNat,mul_one]
  apply (div_le_div_iff₀ (sq_pos_of_pos (mul_pos up wp)) (mul_pos up wp)).mpr
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg E) (mul_pos up wp).le) (sub_nonneg.mpr full)]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- A sharp prime bounds every off-diagonal cell in the normalized units
used by the row and column estimates. This also covers empty cells. -/
theorem sharp_cell_cubic {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    {M : ℝ} (hM : 0 ≤ M) {p : ℕ} (sharp : G.Sharp 3 M p)
    (i j : ℤ) (hne : i ≠ j) :
    let A := G.U.filter (fun a => vertexVal p a=i)
    let B := G.W.filter (fun b => vertexVal p b=j)
    (inducedEdgeMass R A B / inducedEdgeMass R G.U G.W)^3*(p:ℝ)^(i-j).natAbs ≤
      M*((reciprocalMass A/reciprocalMass G.U)*(reciprocalMass B/reciprocalMass G.W))^2 := by
  dsimp only
  let A := G.U.filter (fun a => vertexVal p a=i)
  let B := G.W.filter (fun b => vertexVal p b=j)
  let E := inducedEdgeMass R G.U G.W
  let F := inducedEdgeMass R A B
  let U := reciprocalMass G.U
  let W := reciprocalMass G.W
  let V := reciprocalMass A
  let Z := reciprocalMass B
  have av a (ha : a∈A) := G.posU a (Finset.mem_filter.mp ha).1
  have bw b (hb : b∈B) := G.posW b (Finset.mem_filter.mp hb).1
  have nn : 0 ≤ F := zz08 R av bw
  change (F/E)^3*(p:ℝ)^(i-j).natAbs ≤ M*((V/U)*(Z/W))^2
  rcases eq_or_lt_of_le nn with hzero|fp
  · rw [← hzero,zero_div,zero_pow (by decide : 3≠0),zero_mul]
    exact mul_nonneg hM (sq_nonneg _)
  obtain ⟨a,b⟩ := zz01 av bw fp
  obtain ⟨c,d⟩ := zz01 G.posU G.posW G.posE
  change 0 < V at a
  change 0 < Z at b
  change 0 < U at c
  change 0 < W at d
  have ee : 0 < E := G.posE
  have hh := (sharp.2 i j hne).le
  change gcdQuality 3 F V Z (G.factor*(p:ℝ)^(i-j).natAbs) ≤
    M*gcdQuality 3 E U W G.factor at hh
  simp only [gcdQuality,show (3:ℝ)-1=2 by norm_num,Real.rpow_ofNat] at hh
  have gain : F^3/(V*Z)^2*(p:ℝ)^(i-j).natAbs ≤ M*(E^3/(U*W)^2) := by
    exact (mul_le_mul_iff_left₀ G.factor_pos).mp (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hh)
  field_simp at gain ⊢
  nlinarith only [gain]

/-- The mass away from the central valuation, on either side of a sharp
prime, is controlled by its concentration parameter. -/
private theorem noncentral_mass {U : Finset ℝ}
    {k : ℤ} (v : ℝ → ℤ) {η : ℝ} (u : 0 < reciprocalMass U)
    (central : 1-η ≤ reciprocalMass (U.filter (fun a => v a=k))/reciprocalMass U) :
    reciprocalMass (U.filter (fun a => v a ≠ k)) ≤ η*reciprocalMass U := by
  have eq : reciprocalMass (U.filter (fun a => v a=k)) +
      reciprocalMass (U.filter (fun a => v a≠k)) = reciprocalMass U :=
    Finset.sum_filter_add_sum_filter_not ..
  have h := (le_div_iff₀ u).mp central
  linarith only [h,eq]

/-- Per-prime sharp estimates for one central row in the actual rational
graph. The first bound discards distant cells. The second counts the
adjacent cells that can contribute to the reciprocal-prime tail. -/
theorem sharp_cubic_row {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    {M : ℝ} (hM : 0 ≤ M) {p : ℕ} (prime : p.Prime) (sharp : G.Sharp 3 M p)
    {k : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hc : 1-C/p ≤ reciprocalMass (G.W.filter (fun b => vertexVal p b=k))/reciprocalMass G.W) :
    let S := G.W.image (vertexVal p)
    let A := G.U.filter (fun a => vertexVal p a=k)
    let e := fun j => inducedEdgeMass R A (G.W.filter (fun b => vertexVal p b=j))/inducedEdgeMass R G.U G.W
    let B := (M*C^(2:ℝ))^(1/(3:ℝ))/p
    (∑ j ∈ S.filter (fun j => 2 ≤ (k-j).natAbs), e j) ≤ 16*B*((p:ℝ)^(1/(3:ℝ)))⁻¹ ∧
    (∑ j ∈ S.filter (fun j => (k-j).natAbs=1), e j) ≤ 2*B := by
  let S := G.W.image (vertexVal p)
  let A := G.U.filter (fun a => vertexVal p a=k)
  let Z := fun j => G.W.filter (fun b => vertexVal p b=j)
  let a := reciprocalMass A / reciprocalMass G.U
  let b := fun j => reciprocalMass (Z j) / reciprocalMass G.W
  let e := fun j => inducedEdgeMass R A (Z j)/inducedEdgeMass R G.U G.W
  obtain ⟨up,wp⟩ := zz01 G.posU G.posW G.posE
  have av x (hx : x∈A) := G.posU x (Finset.mem_filter.mp hx).1
  have zw j y (hy : y∈Z j) := G.posW y (Finset.mem_filter.mp hy).1
  have h := noncentral_mass (U := G.W) (vertexVal p) wp hc
  have small (j : ℤ) (hj : j≠k) : b j ≤ C/p := by
    apply (div_le_iff₀ wp).mpr
    apply le_trans _ h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      obtain ⟨hW,hj'⟩ := Finset.mem_filter.mp (show y∈Z j from hy)
      exact Finset.mem_filter.mpr ⟨hW,fun eq => hj (hj'.symm.trans eq)⟩
    · exact fun y hy _ => (one_div_pos.mpr (G.posW y (Finset.mem_filter.mp hy).1)).le
  have H := sharp_row_estimates S k b e (θ := (3:ℝ)) (p := (p:ℝ)) (C := C) (M := M) (a := a)
    (by norm_num) le_rfl (by exact_mod_cast prime.two_le) hC hM
    (div_nonneg (Finset.sum_nonneg fun y hy => (one_div_pos.mpr (av y hy)).le) up.le)
    (zz1e (Finset.filter_subset ..) G.posU up)
    (fun j _ => div_nonneg (Finset.sum_nonneg fun y hy => (one_div_pos.mpr (zw j y hy)).le) wp.le)
    (fun j _ => div_nonneg (zz08 R av (zw j)) G.posE.le)
    (fun j _ hj => small j hj) (fun j _ hj => by
      simpa only [show (3:ℝ)-1=2 by norm_num,Real.rpow_ofNat] using sharp_cell_cubic G hM sharp k j hj.symm)
  simpa only [show (3:ℝ)-1=2 by norm_num] using H

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem zz0q (R : ℝ → ℝ → Prop) (U W : Finset ℝ) :
    inducedEdgeMass (fun b a => R a b) W U = inducedEdgeMass R U W := by
  unfold inducedEdgeMass
  rw [Finset.sum_comm]
  simp only [mul_comm]

private def ExactRationalGCDGraph.transpose {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R) :
    ExactRationalGCDGraph (fun b a => R a b) where
  U := G.W
  W := G.U
  P := G.P
  f := G.g
  g := G.f
  primes := G.primes
  levels := fun p hp => (G.levels p hp).symm
  posU := G.posW
  posW := G.posU
  posE := (zz0q ..).symm ▸ G.posE

private theorem sharp_transpose {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    {θ M : ℝ} {p : ℕ} (hs : G.Sharp θ M p) : G.transpose.Sharp θ M p := by
  have factor : G.transpose.factor = G.factor := by
    apply Finset.prod_congr rfl
    exact fun q _ => congrArg ((q:ℝ)^·) (show (G.g q-G.f q).natAbs=(G.f q-G.g q).natAbs by omega)
  obtain ⟨⟨k,hu,hw⟩,low⟩ := hs
  refine ⟨⟨k,hw,hu⟩,?_⟩
  intro i j hij
  specialize low j i hij.symm
  have diff : (i-j).natAbs=(j-i).natAbs := by omega
  dsimp only [ExactRationalGCDGraph.quality] at low ⊢
  rw [factor,diff]
  dsimp only [ExactRationalGCDGraph.transpose]
  rw [zz0q R _ _,zz0q R G.U G.W]
  simpa only [gcdQuality,mul_assoc,mul_comm,mul_left_comm] using low

private def graphEdges (R : ℝ → ℝ → Prop) (U W : Finset ℝ) := (U ×ˢ W).filter (fun t => R t.1 t.2)
private def pairWeight (t : ℝ × ℝ) := (1/t.1)*(1/t.2)

private theorem zz1g (R : ℝ → ℝ → Prop) (U W : Finset ℝ) :
    (∑ e ∈ graphEdges R U W,pairWeight e) = inducedEdgeMass R U W := by
  simp only [graphEdges,Finset.sum_filter,Finset.sum_product,inducedEdgeMass,pairWeight]

private theorem edge_rect (R : ℝ → ℝ → Prop) (U W : Finset ℝ) (l r : ℝ → Prop) [DecidablePred l] [DecidablePred r] :
    (∑ e ∈ (graphEdges R U W).filter (fun e => l e.1 ∧ r e.2),pairWeight e) =
      inducedEdgeMass R (U.filter l) (W.filter r) := by
  rw [← zz1g]
  congr 1
  ext e
  simp only [graphEdges,Finset.mem_filter,Finset.mem_product]
  tauto

/-- Convert the sum of central-row cells to edge mass for an arbitrary
condition on the opposite valuation. -/
private theorem sum_central_cells (R : ℝ → ℝ → Prop) (U W : Finset ℝ) (v : ℝ → ℤ)
    (k : ℤ) (sel : ℤ → Prop) [DecidablePred sel] :
    (∑ j ∈ (W.image v).filter sel, inducedEdgeMass R (U.filter (fun a => v a=k))
      (W.filter (fun b => v b=j))) =
      ∑ e ∈ (graphEdges R U W).filter (fun e => v e.1=k ∧ sel (v e.2)),pairWeight e := by
  rw [edge_rect R U W (fun a => v a=k) (fun b => sel (v b))]
  let T := W.filter (fun b => sel (v b))
  let J := (W.image v).filter sel
  have eq (j) (hj : j∈J) : W.filter (fun b => v b=j) = T.filter (fun b => v b=j) := by
    ext b
    simp only [T,Finset.mem_filter]
    exact ⟨fun ⟨h,e⟩ => ⟨⟨h,e ▸ (Finset.mem_filter.mp hj).2⟩,e⟩,fun ⟨h,e⟩ => ⟨h.1,e⟩⟩
  change (∑ j ∈ J, _) = inducedEdgeMass R _ T
  rw [Finset.sum_congr rfl (fun j hj => congrArg (inducedEdgeMass R _) (eq j hj))]
  unfold inducedEdgeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_fiberwise_of_maps_to
  intro b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2⟩

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private def valuationCross (k i j : ℤ) :=
  (i=k ∧ (k-j).natAbs ≤ 1) ∨ (j=k ∧ (k-i).natAbs ≤ 1)

private theorem sharp_row_edge_bounds {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    {M : ℝ} (hM : 0 ≤ M) {p : ℕ} (prime : p.Prime) (sharp : G.Sharp 3 M p)
    {k : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hc : 1-C/p ≤ reciprocalMass (G.W.filter (fun b => vertexVal p b=k))/reciprocalMass G.W) :
    let v := vertexVal p
    let F := graphEdges R G.U G.W
    let E := inducedEdgeMass R G.U G.W
    let B := (M*C^(2:ℝ))^(1/(3:ℝ))/p
    (∑ e ∈ F.filter (fun e => v e.1=k ∧ 2 ≤ (k-v e.2).natAbs),pairWeight e) ≤
        16*B*((p:ℝ)^(1/(3:ℝ)))⁻¹ * E ∧
    (∑ e ∈ F.filter (fun e => v e.1=k ∧ (k-v e.2).natAbs=1),pairWeight e) ≤ 2*B*E := by
  obtain ⟨a,b⟩ := sharp_cubic_row G hM prime sharp hC hc
  dsimp only at a b ⊢
  rw [← Finset.sum_div,sum_central_cells R G.U G.W (vertexVal p) k (fun j => 2 ≤ (k-j).natAbs)] at a
  rw [← Finset.sum_div,sum_central_cells R G.U G.W (vertexVal p) k (fun j => (k-j).natAbs=1)] at b
  exact ⟨(div_le_iff₀ G.posE).mp a,(div_le_iff₀ G.posE).mp b⟩

private theorem zz18 {α : Type*} (E : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ E, 0 ≤ f a) (a b c : α → Prop) [DecidablePred a] [DecidablePred b] [DecidablePred c] (cover : ∀ e ∈ E, a e → b e ∨ c e) :
    (∑ e ∈ E.filter a,f e) ≤ (∑ e ∈ E.filter b,f e) + ∑ e ∈ E.filter c,f e := by
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  have := cover e he
  have := hf e he
  split_ifs <;> grind

/-- Per-prime estimates supplying the two inputs of structured-edge pruning. -/
theorem sharp_cubic_edge_bounds {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    {M : ℝ} (hM : 0 ≤ M) {p : ℕ} (prime : p.Prime) (sharp : G.Sharp 3 M p)
    (maximal : thetaMaximal 3 R G.U G.W) {C : ℝ} (hC : 0 ≤ C)
    (hδ : 2*ExactRationalGCDGraph.delta 3 M p ≤ C/p) :
    let v := vertexVal p
    let F := graphEdges R G.U G.W
    let E := inducedEdgeMass R G.U G.W
    let B := (M*C^(2:ℝ))^(1/(3:ℝ))/p
    ∃ k : ℤ,
      (∑ t ∈ F.filter (fun t => ¬valuationCross k (v t.1) (v t.2)),pairWeight t) ≤
        ((C/p)^(4/3:ℝ)+32*B*((p:ℝ)^(1/(3:ℝ)))⁻¹)*E ∧
      (∑ t ∈ F.filter (fun t => valuationCross k (v t.1) (v t.2) ∧ v t.1 ≠ v t.2), pairWeight t) ≤
        4*B*E := by
  let F := graphEdges R G.U G.W
  let v := vertexVal p
  let E := inducedEdgeMass R G.U G.W
  let B := (M*C^(2:ℝ))^(1/(3:ℝ))/p
  obtain ⟨k,h1,h2⟩ := sharp.1
  have c1 : 1-C/p ≤ reciprocalMass (G.U.filter (fun a => v a=k))/reciprocalMass G.U := by linarith only [h1,hδ]
  have c2 : 1-C/p ≤ reciprocalMass (G.W.filter (fun b => v b=k))/reciprocalMass G.W := by linarith only [h2,hδ]
  obtain ⟨u,w⟩ := zz01 G.posU G.posW G.posE
  let row := fun (d : ℕ → Prop) (t : ℝ × ℝ) => v t.1=k ∧ d (k-v t.2).natAbs
  let col := fun (d : ℕ → Prop) (t : ℝ × ℝ) => v t.2=k ∧ d (k-v t.1).natAbs
  let both := fun t : ℝ × ℝ => v t.1≠k ∧ v t.2≠k
  have wu (t) (ht : t∈F) : 0 ≤ pairWeight t := by
    obtain ⟨h,_⟩ := Finset.mem_filter.mp ht
    exact mul_nonneg (one_div_pos.mpr (G.posU _ (Finset.mem_product.mp h).1)).le
      (one_div_pos.mpr (G.posW _ (Finset.mem_product.mp h).2)).le
  obtain ⟨rf,ra⟩ := sharp_row_edge_bounds G hM prime sharp hC c2
  obtain ⟨cf,ca⟩ := sharp_row_edge_bounds G.transpose hM prime (sharp_transpose G sharp) hC c1
  have flip (d : ℕ → Prop) [DecidablePred d] :
      (∑ t ∈ (graphEdges (fun b a => R a b) G.W G.U).filter (row d),pairWeight t) =
      ∑ t ∈ F.filter (col d), pairWeight t :=
    by
      dsimp only [F,row,col,graphEdges,pairWeight]
      simp only [Finset.sum_filter,Finset.sum_product]
      rw [Finset.sum_comm]
      simp only [mul_comm]
  let F' := graphEdges (fun b a => R a b) G.W G.U
  change (∑ t ∈ F'.filter (row (2 ≤ ·)),pairWeight t) ≤ 16*B*((p:ℝ)^(1/(3:ℝ)))⁻¹*inducedEdgeMass (fun b a => R a b) G.W G.U at cf
  change (∑ t ∈ F'.filter (row (· = 1)),pairWeight t) ≤ 2*B*inducedEdgeMass (fun b a => R a b) G.W G.U at ca
  rw [flip (2 ≤ ·),zz0q] at cf
  rw [flip (· = 1),zz0q] at ca
  have small := maximal_smallSetEdges (by norm_num : (1:ℝ)<3) (div_nonneg hC (Nat.cast_nonneg p))
    maximal (Finset.filter_subset (fun a => v a≠k) G.U) (Finset.filter_subset (fun b => v b≠k) G.W)
    G.posU G.posW G.posE (noncentral_mass v u c1) (noncentral_mass v w c2)
  have ss : (∑ t ∈ F.filter both,pairWeight t) ≤ (C/p)^(4/3:ℝ)*E := by
    change (∑ t ∈ (graphEdges R G.U G.W).filter (fun t => v t.1≠k ∧ v t.2≠k),pairWeight t) ≤ _
    rw [edge_rect R G.U G.W (fun a => v a≠k) (fun b => v b≠k)]
    simpa only [show (2-2/3:ℝ)=4/3 by norm_num] using small
  let far := fun t => row (2 ≤ ·) t ∨ col (2 ≤ ·) t
  have first := zz18 F pairWeight wu
    (fun t => ¬valuationCross k (v t.1) (v t.2)) both far (by
      intro t _ h
      dsimp only [both,far,row,col,valuationCross] at *
      omega)
  have second := zz18 F pairWeight wu far (row (2 ≤ ·)) (col (2 ≤ ·)) (fun _ _ h => h)
  have last := zz18 F pairWeight wu
    (fun t => valuationCross k (v t.1) (v t.2) ∧ v t.1≠v t.2) (row (· = 1)) (col (· = 1)) (by
      intro t _ h
      dsimp only [row,col,valuationCross] at *
      omega)
  refine ⟨k,?_,?_⟩
  · change (∑ t ∈ F.filter _,_) ≤ ((C/p)^(4/3:ℝ)+32*B*((p:ℝ)^(1/(3:ℝ)))⁻¹)*E
    change (∑ t ∈ F.filter (row (2 ≤ ·)),_) ≤ 16*B*((p:ℝ)^(1/(3:ℝ)))⁻¹*E at rf
    change (∑ t ∈ F.filter (col (2 ≤ ·)),_) ≤ 16*B*((p:ℝ)^(1/(3:ℝ)))⁻¹*E at cf
    linarith only [first,second,ss,rf,cf]
  · change (∑ t ∈ F.filter _,_) ≤ 4*B*E
    change (∑ t ∈ F.filter (row (· = 1)),_) ≤ 2*B*E at ra
    change (∑ t ∈ F.filter (col (· = 1)),_) ≤ 2*B*E at ca
    linarith only [last,ra,ca]

end
end OMA.KLL

namespace OMA.KLL
open Filter Set
open scoped BigOperators Classical Topology
noncomputable section

private theorem cubic_error_sum_cutoff (C : ℝ) :
    ∃ N : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, N < p) →
      ∑ p ∈ P, C*(1/(p:ℝ)^(4/3:ℝ)) ≤ 1/16 := by
  have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<4/3)).mul_left C
  obtain ⟨S,hS⟩ := cauchySeq_finset_iff_sum_vanishing.mp h.hasSum.cauchySeq
    (Iio (1/16:ℝ)) (Iio_mem_nhds (by norm_num))
  refine ⟨S.sup id,fun P hp => (hS P (Finset.disjoint_left.mpr ?_)).le⟩
  intro n hn hs
  exact (not_lt_of_ge (Finset.le_sup (f := id) hs)) (hp n hn)

/-- The structure theorem for the specific tail 1/p on primes p>z before
maximalization. The cutoff and constants are independent of z and the graph. -/
theorem cubic_structured_pruning {M : ℝ} (hM : 0 < M) :
    ∃ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ (∀ p : ℕ, N < p → ExactRationalGCDGraph.delta 3 M p ≤ 1/4) ∧
    ∀ {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R), thetaMaximal 3 R G.U G.W →
      (∀ p ∈ G.residual, N < p ∧ G.Sharp 3 M p) → ∀ z : ℝ, 1 ≤ z →
      ∃ F ⊆ graphEdges R G.U G.W, ∃ k : ℕ → ℤ,
        (7/8:ℝ)*inducedEdgeMass R G.U G.W ≤ ∑ e ∈ F, pairWeight e ∧
        ∀ e ∈ F, (∀ p ∈ G.residual, valuationCross (k p) (vertexVal p e.1) (vertexVal p e.2)) ∧
          (∑ p ∈ G.residual.filter (fun p : ℕ => z < (p:ℝ) ∧ vertexVal p e.1 ≠ vertexVal p e.2),
            1/(p:ℝ)) ≤ D/z := by
  let C := 4*M / (((1/2:ℝ)-1/3)/40)^3
  let B := (M*C^(2:ℝ))^(1/(3:ℝ))
  let K := C^(4/3:ℝ)+32*B
  have cp : 0 < C := by dsimp [C]; positivity
  have bp : 0 < B := by dsimp [B]; positivity
  obtain ⟨N,tail⟩ := cubic_error_sum_cutoff K
  refine ⟨max (max N 2) ⌈2*C⌉₊,128*B,by positivity,?_,?_⟩
  · intro p hp
    have h := (Nat.le_max_right (max N 2) ⌈2*C⌉₊).trans hp.le
    have h' : 2*C ≤ (p:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have pp : 0 < (p:ℝ) := by linarith
    unfold ExactRationalGCDGraph.delta
    norm_num only [Real.rpow_ofNat]
    dsimp only [C] at h'
    norm_num at h' ⊢
    field_simp
    linarith
  intro R G hm high z hz
  let P := G.residual
  let E := inducedEdgeMass R G.U G.W
  let T := graphEdges R G.U G.W
  let w := fun p : ℕ => if z < (p:ℝ) then 1/(p:ℝ) else 0
  have spec (p) (hp : p ∈ P) := sharp_cubic_edge_bounds G hM.le (zz0a hp) (high p hp).2
    hm cp.le (by dsimp [ExactRationalGCDGraph.delta,C]; norm_num [Real.rpow_ofNat]; ring_nf; rfl)
  choose! k bad rare using spec
  let good := fun p (t : ℝ × ℝ) => valuationCross (k p) (vertexVal p t.1) (vertexVal p t.2)
  let diff := fun (p : ℕ) (t : ℝ × ℝ) => vertexVal p t.1 ≠ vertexVal p t.2
  have err (p) (hp : p∈P) : (∑ t ∈ T.filter (fun t => ¬good p t),pairWeight t) ≤
      K*(1/(p:ℝ)^(4/3:ℝ))*E := by
    apply (bad p hp).trans_eq
    have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (zz0a hp).pos
    have poweq : (p:ℝ)^(4/3:ℝ) = p*(p:ℝ)^(1/3:ℝ) := by
      rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add pp,Real.rpow_one]
    rw [Real.div_rpow cp.le pp.le,poweq]
    dsimp only [K,B,E]
    ring
  have tot : (∑ p ∈ P,K*(1/(p:ℝ)^(4/3:ℝ))*E) ≤ (∑ t ∈ T,pairWeight t)/16 := by
    rw [← Finset.sum_mul,zz1g]
    have H := tail P (fun p hp => lt_of_le_of_lt ((Nat.le_max_left N 2).trans (Nat.le_max_left ..)) (high p hp).1)
    exact (mul_le_mul_of_nonneg_right H G.posE.le).trans_eq (by ring)
  obtain ⟨F,hF,frac,every⟩ := prune_structured_edges T P pairWeight w good diff
    (fun p => K*(1/(p:ℝ)^(4/3:ℝ))*E) (fun p => 4*(B/p)*E)
    (fun t ht => by
      obtain ⟨h,_⟩ := Finset.mem_filter.mp ht
      exact mul_nonneg (one_div_pos.mpr (G.posU _ (Finset.mem_product.mp h).1)).le
        (one_div_pos.mpr (G.posW _ (Finset.mem_product.mp h).2)).le)
    (fun p _ => by dsimp [w]; split <;> positivity) err tot (fun p hp => by simpa only [Finset.sum_filter,T,good,diff,B,E] using rare p hp)
  refine ⟨F,hF,k,by simpa only [T,zz1g] using frac,?_⟩
  intro t ht
  obtain ⟨g,h⟩ := every t ht
  refine ⟨g,?_⟩
  let L := P.filter (fun p : ℕ => z < (p:ℝ))
  have sq := zz25 (S := L) hz (fun p hp => (Finset.mem_filter.mp hp).2)
  have cost : (∑ p ∈ P,w p*(4*(B/p)*E)) = (4*B*E)*∑ p ∈ L, 1/(p:ℝ)^2 := by
    simp only [w,L,Finset.mul_sum,Finset.sum_filter,ite_mul,mul_ite,mul_zero,zero_mul]
    apply Finset.sum_congr rfl
    intro p hp
    split <;> ring
  rw [cost,zz1g] at h
  have hs : (∑ p ∈ P.filter (fun p : ℕ => z < (p:ℝ) ∧ diff p t), 1/(p:ℝ)) =
      ∑ p ∈ P.filter (fun p => diff p t),w p := by
    simp only [w,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs <;> simp_all
  have step : (∑ p ∈ P.filter (fun p => diff p t), w p)*E ≤ 128*B/z*E := by
    apply le_trans _ (show 16*(4*B*E*(∑ p ∈ L, 1/(p:ℝ)^2)) ≤ 128*B/z*E from ?_)
    · convert h using 2 <;> congr
    · have hh := mul_le_mul_of_nonneg_left sq (show 0 ≤ 64*B*E by positivity [G.posE])
      linarith only [hh,show (64*B*E)*(2/z)=128*B/z*E by ring]
  rw [hs]
  exact (le_of_mul_le_mul_right step G.posE)

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

def vertexNum (a : ℝ) := (vertexRat a).num.natAbs
def vertexDen (a : ℝ) := (vertexRat a).den

theorem zz0y (a : ℝ) : (vertexNum a).Coprime (vertexDen a) := (vertexRat a).reduced

/-- Passage from an arbitrary bounded-height representation to its canonical
coprime numerator and denominator preserves the height bound. -/
theorem zz07 {X a : ℝ} (ha : rationalVertex X a) :
    0 < vertexNum a ∧ 0 < vertexDen a ∧ a*(vertexDen a)=vertexNum a ∧
      (vertexNum a:ℝ) ≤ X ∧ (vertexDen a:ℝ) ≤ X := by
  let q := vertexRat a
  have val : (q:ℝ)=a := zz0n ha
  have pos : (0:ℝ)<a := zero_lt_one.trans_le ha.1
  have qp : 0 < q := by exact_mod_cast (show (0:ℝ)<q by rwa [val])
  have np := Rat.num_pos.mpr qp
  have dp : 0 < vertexDen a := q.pos
  have num : (q.num.natAbs:ℤ) = q.num := Int.natAbs_of_nonneg np.le
  have repr : a*(vertexDen a) = vertexNum a := by
    have e : (q:ℝ) = (q.num:ℝ)/q.den := Rat.cast_def q
    have he := (eq_div_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℝ)≠0)).mp e
    change a*(q.den:ℝ) = q.num.natAbs
    rw [← val]
    rw [he]
    simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℝ)) num.symm
  obtain ⟨u,v,hv,e,hbound⟩ := ha.2
  have cross : vertexNum a * v = u*vertexDen a := by
    exact_mod_cast (show (vertexNum a:ℝ)*v=u*(vertexDen a) by rw [← repr,← e]; ring)
  have den_dvd : vertexDen a ∣ v := (zz0y a).symm.dvd_of_dvd_mul_left
    (cross ▸ dvd_mul_left ..)
  have dv : (vertexDen a:ℝ) ≤ v := by exact_mod_cast Nat.le_of_dvd hv den_dvd
  have np' : 0 < vertexNum a := Int.natAbs_pos.mpr np.ne'
  refine ⟨np',dp,repr,?_,dv.trans (le_max_right .. |>.trans hbound)⟩
  rw [← repr]
  exact (mul_le_mul_of_nonneg_left dv pos.le).trans (e ▸ (le_max_left .. |>.trans hbound))

private theorem zz0w {a b : ℕ} (cop : a.Coprime b) (p : ℕ) :
    a.factorization p = 0 ∨ b.factorization p = 0 := by
  by_cases h : p ∈ a.primeFactors
  · right
    have hn := Finset.disjoint_left.mp cop.disjoint_primeFactors h
    exact Finsupp.notMem_support_iff.mp (by simpa using hn)
  · left
    exact Finsupp.notMem_support_iff.mp (by simpa using h)

/-- Positive and negative parts of a signed vertex valuation give the two
nonnegative exponents of its reduced fraction. -/
theorem zz0f (a : ℝ) {p : ℕ} (hp : p.Prime) :
    (vertexVal p a).toNat = (vertexNum a).factorization p ∧
      (-vertexVal p a).toNat = (vertexDen a).factorization p := by
  have eq : vertexVal p a = ((vertexNum a).factorization p:ℤ) - (vertexDen a).factorization p := by
    simp only [vertexVal,vertexNum,vertexDen,padicValRat_def,padicValInt,Nat.factorization_def _ hp]
  rw [eq]
  rcases zz0w (zz0y a) p with h|h <;> omega

private theorem gcd_crossed_products {a b q r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hr : 0 < r) (aq : a.Coprime q) (br : b.Coprime r) :
    (a*r).gcd (b*q) = a.gcd b * q.gcd r := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (mul_pos ha hr).ne')
    (mul_ne_zero (Nat.gcd_ne_zero_left ha.ne') (Nat.gcd_ne_zero_left hq.ne'))
  intro p
  rw [Nat.factorization_gcd (mul_pos ha hr).ne' (mul_pos hb hq).ne',
    Nat.factorization_mul ha.ne' hr.ne',Nat.factorization_mul hb.ne' hq.ne',
    Nat.factorization_mul (Nat.gcd_ne_zero_left ha.ne') (Nat.gcd_ne_zero_left hq.ne'),
    Nat.factorization_gcd ha.ne' hb.ne',Nat.factorization_gcd hq.ne' hr.ne']
  simp only [Finsupp.inf_apply,Finsupp.add_apply]
  rcases zz0w aq p with h|h <;> rcases zz0w br p with j|j <;> omega

theorem reduced_vertex_bracket {X v w : ℝ} (hv : rationalVertex X v) (hw : rationalVertex X w)
    {s t : ℕ} (ht : 0 < t) (st : s.Coprime t) (edge : v*t=w*s) :
    (t:ℝ)/w = ((vertexDen v:ℝ)*vertexDen w)/
      (((vertexNum v).gcd (vertexNum w):ℕ)*((vertexDen v).gcd (vertexDen w):ℕ):ℝ) := by
  obtain ⟨ap,qp,eqv,_,_⟩ := zz07 hv
  obtain ⟨bp,rp,eqw,_,_⟩ := zz07 hw
  let a := vertexNum v
  let b := vertexNum w
  let q := vertexDen v
  let r := vertexDen w
  have natEq : (a*r)*t = (b*q)*s := by
    exact_mod_cast (show ((vertexNum v:ℝ)*vertexDen w)*t=((vertexNum w:ℝ)*vertexDen v)*s by
      rw [← eqv,← eqw]; linear_combination (vertexDen v:ℝ)*(vertexDen w:ℝ)*edge)
  obtain ⟨c,hc⟩ := st.symm.dvd_of_dvd_mul_right (show t ∣ (b*q)*s by rw [← natEq]; exact dvd_mul_left ..)
  have h1 : a*r = s*c := by
    apply Nat.eq_of_mul_eq_mul_right ht
    rw [natEq,hc]; ring
  have eq := gcd_crossed_products ap bp qp rp (zz0y v) (zz0y w)
  change (a*r).gcd (b*q) = a.gcd b*q.gcd r at eq
  rw [h1,hc,Nat.mul_comm s c,Nat.mul_comm t c,Nat.gcd_mul_left,st.gcd_eq_one,mul_one] at eq
  have h2 : (b:ℝ)*q = (t:ℝ)*(a.gcd b*q.gcd r:ℕ) := by exact_mod_cast eq ▸ hc
  have pp : 0 < (a.gcd b*q.gcd r:ℝ) := by positivity [Nat.gcd_pos_of_pos_left b ap,Nat.gcd_pos_of_pos_left r qp]
  apply (div_eq_div_iff (by linarith [hw.1] : w≠0) (ne_of_gt pp)).mpr
  change (t:ℝ)*(↑(a.gcd b)*↑(q.gcd r)) = (q:ℝ)*r*w
  push_cast at h2
  change w*(r:ℝ) = b at eqw
  rw [← h2,← eqw]; ring

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- Large missing Euler factors at the denominator cutoff. Adjoining all
primes up to Z to the modulus lets Mertens' lower estimate remove log Z. -/
theorem modulusRatio_above_cutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (m : ℕ), 3 ≤ x → 0 < m → (m:ℝ) ≤ x^2 →
      let L := Real.sqrt (1+Real.log (Real.log x))
      (∏ p ∈ m.primeFactors.filter (fun p : ℕ => Real.exp L < (p:ℝ)), primeRatio p) ≤ C*L := by
  obtain ⟨A,hA,bound⟩ := modulusRatio_loglog
  refine ⟨8*A,by positivity,?_⟩
  intro x m hx hm hmx
  let u := Real.log (Real.log x)
  let L := Real.sqrt (1+u)
  let Z := Real.exp L
  let n := m * primorial ⌊Z⌋₊
  have xp : 0 < x := by linarith
  have lx : 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt xp).mpr (Real.exp_one_lt_d9.trans_le (by linarith))
  have up : 0 ≤ u := Real.log_nonneg lx.le
  have lp : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have lsq : L^2=1+u := Real.sq_sqrt (by linarith)
  have lsmall : L ≤ 1+u := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [lsq]; nlinarith [sq_nonneg u]
  have zu : Z ≤ 3*Real.log x := by
    apply (Real.exp_le_exp.mpr lsmall).trans
    rw [Real.exp_add,Real.exp_log (by linarith : 0 < Real.log x)]
    exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) (by linarith)
  have hprim : (primorial ⌊Z⌋₊:ℝ) ≤ x^6 := by
    apply (by exact_mod_cast primorial_le_four_pow ⌊Z⌋₊ : (primorial ⌊Z⌋₊:ℝ) ≤ (4:ℝ)^⌊Z⌋₊).trans
    have four : (4:ℝ) ≤ Real.exp 2 := by
      have hh := Real.add_one_le_exp (1:ℝ)
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith [sq_nonneg (Real.exp 1-2)]
    apply (pow_le_pow_left₀ (by norm_num) four _).trans
    rw [← Real.exp_nat_mul,← Real.exp_log xp]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hf := Nat.floor_le (Real.exp_pos L).le
    change (⌊Z⌋₊:ℝ) ≤ Z at hf
    norm_num
    linarith only [hf,zu]
  have npos : 0 < n := Nat.mul_pos hm (primorial_pos _)
  have nx : (n:ℝ) ≤ (x^4)^2 := by
    change ((m*primorial ⌊Z⌋₊:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact (mul_le_mul hmx hprim (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have high := bound (x^4) n (by rw [Real.log_pow]; norm_num; linarith) (pow_pos xp _) npos nx
  have hl : Real.log (Real.log (x^4)) = Real.log 4+u := by
    rw [Real.log_pow,Real.log_mul (by norm_num) (by linarith : Real.log x ≠ 0)]
    norm_num [u]
  rw [hl] at high
  let T := m.primeFactors.filter (fun p : ℕ => Z<(p:ℝ))
  let P := Nat.primesLE ⌊Z⌋₊
  have dis : Disjoint T P := Finset.disjoint_left.mpr fun p ht hp =>
    (not_lt_of_ge ((Nat.le_floor_iff (Real.exp_pos L).le).mp (Nat.le_of_mem_primesLE hp)))
      (Finset.mem_filter.mp ht).2
  have prodle : (∏ p ∈ T,primeRatio p)*primeProduct Z ≤ modulusRatio n := by
    change _*(∏ p ∈ P,primeRatio p) ≤ _
    rw [← Finset.prod_union dis]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · dsimp only [n]
      rw [Nat.primeFactors_mul hm.ne' (primorial_ne_zero _),primeFactors_primorial]
      exact Finset.union_subset_union (Finset.filter_subset ..) (Finset.Subset.refl _)
    · intro p hp
      rcases Finset.mem_union.mp hp with h|h
      · exact zero_le_one.trans (zz00 (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1))
      · exact zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE h))
    · exact fun p hp _ => zz00 (Nat.prime_of_mem_primeFactors hp)
  have hlog := primeProduct_lower (x := Z) (Real.one_le_exp lp.le)
  rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne',Real.log_exp] at hlog
  have non : 0 ≤ ∏ p ∈ T, primeRatio p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (zz00 (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  have tmp := mul_le_mul_of_nonneg_left (show L ≤ 2*primeProduct Z by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]) non
  apply le_of_mul_le_mul_right _ lp
  change (∏ p ∈ T,primeRatio p)*L ≤ 8*A*L*L
  nlinarith only [tmp,prodle,high,mul_nonneg (by linarith : 0 ≤ A) up,
    mul_nonneg (by linarith : 0 ≤ A) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))),
    congrArg (fun e => A*e) lsq]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- The denominator estimate above Z, with the full totient factor restored
at a cost of sqrt(1+log log x). -/
theorem large_denominator_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x z Y : ℝ) (m : ℕ), 3 ≤ x → 1 ≤ z → 0 < m → (m:ℝ) ≤ x^2 →
      let L := Real.sqrt (1+Real.log (Real.log x))
      Real.exp L ≤ Y →
      (∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => n.Coprime m),tailWeight z n) * modulusRatio m ≤ C*Y*L := by
  obtain ⟨A,hA,count⟩ := zz1z
  obtain ⟨B,hB,cut⟩ := modulusRatio_above_cutoff
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro x z Y m hx hz hm hmx L hY
  have Y1 : 1 ≤ Y := (Real.one_le_exp (Real.sqrt_nonneg _)).trans hY
  let P := m.primeFactors
  let small := Nat.primesLE ⌊Y⌋₊ ∩ P
  let big := P \ small
  let S := (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => n.Coprime m)
  have eq : S = (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => Disjoint n.primeFactors P) := by
    ext n
    simp only [S,Finset.mem_filter]
    exact and_congr_right fun hn => (Nat.disjoint_primeFactors (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1) hm.ne').symm
  have price := count P Y z Y1 hz
  rw [← eq] at price
  have sm : (∑ n ∈ S,tailWeight z n)*(∏ p ∈ small,primeRatio p) ≤ A*Y := by
    apply le_trans _ price
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (zz00 (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1)))
    exact Finset.sum_le_sum fun n _ => le_mul_of_one_le_right (zero_le_one.trans (zz05 hz n))
      (Finset.one_le_prod fun p hp => zz00 (Nat.prime_of_mem_primeFactors hp))
  have bg : (∏ p ∈ big,primeRatio p) ≤ B*L := by
    apply le_trans _ (cut x m hx hm hmx)
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
      refine Finset.mem_filter.mpr ⟨hp,lt_of_not_ge (fun h => hn ?_)⟩
      exact Finset.mem_inter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (h.trans hY),Nat.prime_of_mem_primeFactors hp⟩,hp⟩
    · exact fun p hp => zero_le_one.trans (zz00 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
    · exact fun p hp _ => zz00 (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have split : (∏ p ∈ big,primeRatio p)*(∏ p ∈ small,primeRatio p) = modulusRatio m :=
    Finset.prod_sdiff (Finset.inter_subset_right)
  change (∑ n ∈ S,tailWeight z n)*modulusRatio m ≤ A*B*Y*L
  rw [← split,mul_comm (∏ p ∈ big,_),← mul_assoc]
  exact (mul_le_mul sm bg (Finset.prod_nonneg fun _ hp => zero_le_one.trans
    (zz00 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)))
    (mul_nonneg hA (by linarith))).trans_eq (by ring)

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

theorem tailWeight_harmonic_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y z : ℝ), 1 ≤ Y → 1 ≤ z →
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tailWeight z n/n) ≤ C*Real.log (2*Y) := by
  obtain ⟨A,hA,upper⟩ := zz0o
  refine ⟨Real.exp (2*(Real.exp 4-1))*A,by positivity,?_⟩
  intro Y z hY hz
  let P := Nat.primesLE ⌊Y⌋₊
  have nn n := zero_le_one.trans (zz05 hz n)
  have he := zz1d P (tailWeight z) (fun p hp => Nat.prime_of_mem_primesLE hp)
    (fun p _ => nn p) (zz0i P hz (fun _ hp => Nat.prime_of_mem_primesLE hp))
  have H := zz19 (tailWeight z) (fun p _ => nn p) ∅ hY
  simp only [supportWeight,Finset.disjoint_empty_right,if_true,zz21,Finset.notMem_empty,if_false] at H
  exact (H.trans he).trans ((mul_le_mul_of_nonneg_left (upper Y hY) (Real.exp_pos _).le).trans_eq (by ring))

theorem tailWeight_subset_sum (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) {z : ℝ} (hz : 1 ≤ z) :
    (∑ A ∈ P.powerset, ∏ p ∈ A, tailWeight z p/p) ≤ Real.exp (2*(Real.exp 4-1)) *
      ∏ p ∈ P,primeRatio p := by
  rw [← Finset.prod_one_add]
  apply le_trans _ (zz1d P (tailWeight z) pr
    (fun p _ => zero_le_one.trans (zz05 hz p)) (zz0i P hz pr))
  apply Finset.prod_le_prod
  · intro p hp
    exact add_nonneg zero_le_one (div_nonneg (zero_le_one.trans (zz05 hz p)) (Nat.cast_nonneg _))
  · intro p hp
    have h : (1:ℝ)<p := by exact_mod_cast (pr p hp).one_lt
    apply add_le_add_right
    exact div_le_div_of_nonneg_left (zero_le_one.trans (zz05 hz p)) (by linarith) (by linarith)

/-- After summing the small q range in reverse order, the denominator and
its totient correction have a uniform convolution bound. -/
theorem small_denominator_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y Z z : ℝ), 0 ≤ Y → 1 ≤ Z → 1 ≤ z →
      (∑ q ∈ Finset.Icc 1 ⌊Z⌋₊, tailWeight z q *
        ∑ d ∈ Finset.Icc 1 ⌊Y/q⌋₊, tailWeight z d * modulusRatio d) ≤ C*Y*Real.log (2*Z) := by
  obtain ⟨A,hA,count⟩ := zz1z
  obtain ⟨B,hB,harm⟩ := tailWeight_harmonic_bound
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro Y Z z hY hZ hz
  have row (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊Z⌋₊) :
      (∑ d ∈ Finset.Icc 1 ⌊Y/q⌋₊, tailWeight z d * modulusRatio d) ≤ A*(Y/q) := by
    by_cases h : 1 ≤ Y/q
    · simpa only [Finset.disjoint_empty_right,Finset.filter_true,Finset.inter_empty,
        Finset.prod_empty,mul_one] using count ∅ (Y/q) z h hz
    · have hn : ⌊Y/q⌋₊=0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h)
      rw [hn,Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ)<1),Finset.sum_empty]
      exact mul_nonneg hA (div_nonneg hY (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Z⌋₊, A*Y*(tailWeight z q/q) :=
      Finset.sum_le_sum fun q hq => (mul_le_mul_of_nonneg_left (row q hq)
        (zero_le_one.trans (zz05 hz q))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (harm Z z hZ hz) (mul_nonneg hA hY)).trans_eq (by ring)

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private def primeSubsetProduct (D : Finset ℕ) := ∏ p ∈ D, p

private theorem zz04 {P D : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (h : D ⊆ P) :
    0 < primeSubsetProduct D := Finset.prod_pos fun p hp => (pr p (h hp)).pos

private theorem subset_tailWeight (z : ℝ) {D : Finset ℕ} (pr : ∀ p ∈ D, p.Prime) :
    tailWeight z (primeSubsetProduct D) = ∏ p ∈ D,tailWeight z p := by
  rw [← zz21,primeSubsetProduct,Nat.primeFactors_prod pr]

private theorem zz1q {D : Finset ℕ} (pr : ∀ p ∈ D, p.Prime) :
    modulusRatio (primeSubsetProduct D) = ∏ p ∈ D,primeRatio p := by
  rw [modulusRatio,primeSubsetProduct,Nat.primeFactors_prod pr]

/-- The sum left after counting the large denominators has one Euler factor
per prime, whether it belongs to the chosen divisor or its complement. -/
theorem complementary_divisor_sum (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) {z : ℝ} (hz : 1 ≤ z) :
    (∑ D ∈ P.powerset, tailWeight z (primeSubsetProduct D)/
      ((primeSubsetProduct D:ℝ)*modulusRatio (primeSubsetProduct (P \ D)))) ≤ Real.exp (2*(Real.exp 4-1)) := by
  let f := fun p : ℕ => tailWeight z p/p
  let g := fun p : ℕ => (primeRatio p)⁻¹
  have eq (D) (hd : D∈P.powerset) :
      tailWeight z (primeSubsetProduct D)/((primeSubsetProduct D:ℝ)*modulusRatio (primeSubsetProduct (P \ D))) =
      (∏ p ∈ D, f p)*∏ p ∈ P \ D,g p := by
    rw [subset_tailWeight z (fun p hp => pr p (Finset.mem_powerset.mp hd hp)),
      zz1q (fun p hp => pr p (Finset.mem_sdiff.mp hp).1)]
    simp only [primeSubsetProduct,Nat.cast_prod,f,g,Finset.prod_div_distrib,Finset.prod_inv_distrib]
    ring
  rw [Finset.sum_congr rfl eq,← Finset.prod_add]
  have loc p (hp : p ∈ P) : f p+g p ≤ Real.exp ((tailWeight z p-1)/p) := by
    dsimp only [f,g]
    rw [zz1o (pr p hp)]
    exact (by ring : tailWeight z p/p + (1-(p:ℝ)⁻¹) = (tailWeight z p-1)/p+1).le.trans (Real.add_one_le_exp _)
  have h := Finset.prod_le_prod (fun p hp => add_nonneg
    (div_nonneg (zero_le_one.trans (zz05 hz p)) (Nat.cast_nonneg _))
    (inv_nonneg.mpr (zero_le_one.trans (zz00 (pr p hp))))) loc
  rw [← Real.exp_sum] at h
  exact h.trans (Real.exp_le_exp.mpr (zz0i P hz pr))

/-- The denominator convolution in §8. Its squarefree divisor chooses the
minus primes. The complementary modulus has bounded height; the product
of all primes in P need not have bounded height. -/
theorem denominator_convolution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
    ∀ x Y z : ℝ, 3 ≤ x → 1 ≤ Y → 1 ≤ z →
      let d := primeSubsetProduct
      let m := fun D => d (P \ D)
      (∑ D ∈ P.powerset.filter (fun D => (m D:ℝ) ≤ x^2), tailWeight z (d D) *
        ∑ q ∈ (Finset.Icc 1 ⌊Y/(d D:ℝ)⌋₊).filter (fun q => q.Coprime (m D)), tailWeight z q) ≤
        C*Y*Real.sqrt (1+Real.log (Real.log x)) := by
  obtain ⟨A,hA,big⟩ := large_denominator_count
  obtain ⟨B,hB,small⟩ := small_denominator_count
  let H := Real.exp (2*(Real.exp 4-1))
  refine ⟨A*H+2*B,by dsimp [H]; positivity,?_⟩
  intro P pr x Y z hx hY hz
  let d := primeSubsetProduct
  let m := fun D => d (P \ D)
  let T := P.powerset.filter (fun D => (m D:ℝ) ≤ x^2)
  let L := Real.sqrt (1+Real.log (Real.log x))
  let Z := Real.exp L
  have L1 : 1 ≤ L := by
    apply Real.le_sqrt_of_sq_le
    have lx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr
      (Real.exp_one_lt_d9.le.trans (by linarith))
    linarith [Real.log_nonneg lx]
  have Z1 : 1 ≤ Z := Real.one_le_exp (by linarith)
  have nn n := zero_le_one.trans (zz05 hz n)
  have sub D (hD : D ∈ T) := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have dp D (hD : D∈T) : 0 < (d D:ℝ) := Nat.cast_pos.mpr (zz04 pr (sub D hD))
  have mp D : 0 < m D := zz04 pr (Finset.sdiff_subset)
  let I := fun D => (Finset.Icc 1 ⌊Y/(d D:ℝ)⌋₊).filter (fun q => q.Coprime (m D))
  let J := Finset.Icc 1 ⌊Z⌋₊
  let row := fun D => ∑ q ∈ I D,tailWeight z q
  let low := fun (D : Finset ℕ) => ∑ q ∈ J, if (q:ℝ)*(d D:ℝ) ≤ Y then tailWeight z q else 0
  let top := fun D => A*Y*L / ((d D:ℝ)*modulusRatio (m D))
  have maj D (hD : D∈T) : row D ≤ top D + low D := by
    have top0 : 0 ≤ top D := by dsimp [top]; positivity [L1,hY,zz06 (m D)]
    have low0 : 0 ≤ low D := Finset.sum_nonneg fun q _ => by split <;> simp [nn q]
    by_cases hy : Z ≤ Y/(d D:ℝ)
    · have h := big x z _ (m D) hx hz (mp D) (Finset.mem_filter.mp hD).2 hy
      have t := (le_div_iff₀ (zz06 (m D))).mpr h
      apply le_add_of_le_of_nonneg _ low0
      exact t.trans_eq (by dsimp [top]; ring)
    · apply le_add_of_nonneg_of_le top0
      dsimp only [low]
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hq,_⟩ := Finset.mem_filter.mp (show q∈I D from hq)
        obtain ⟨q1,q2⟩ := Finset.mem_Icc.mp hq
        have hq' := (Nat.le_floor_iff (div_nonneg (by linarith) (dp D hD).le)).mp q2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨q1,Nat.le_floor (hq'.trans (lt_of_not_ge hy).le)⟩,
          (le_div_iff₀ (dp D hD)).mp hq'⟩
      · exact fun q _ _ => nn q
  have topSum : (∑ D ∈ T,tailWeight z (d D)*top D) ≤ A*Y*L*H := by
    have bound := (Finset.sum_le_sum_of_subset_of_nonneg (show T ⊆ P.powerset from Finset.filter_subset ..)
      (f := fun D => tailWeight z (d D)/((d D:ℝ)*modulusRatio (m D)))
      (fun D _ _ => div_nonneg (nn _) (mul_nonneg (Nat.cast_nonneg _) (zz06 _).le))).trans (complementary_divisor_sum P pr hz)
    apply le_trans _ (mul_le_mul_of_nonneg_left bound (show 0≤A*Y*L by positivity [hY,L1]))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun D _ => (by dsimp only [top]; ring : _ = _).le
  have lowSum : (∑ D ∈ T,tailWeight z (d D)*low D) ≤ B*Y*Real.log (2*Z) := by
    apply le_trans _ (small Y Z z (by linarith) Z1 hz)
    dsimp only [low,J]
    simp_rw [Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro q hq
    have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    rw [← Finset.sum_filter]
    let Tq := T.filter (fun D => (q:ℝ)*(d D:ℝ) ≤ Y)
    have inj : Set.InjOn d Tq := by
      intro D hD D' hD' he
      have h := congrArg Nat.primeFactors he
      change (∏ p ∈ D,p).primeFactors=(∏ p ∈ D',p).primeFactors at h
      rwa [Nat.primeFactors_prod (fun p hp => pr p (sub D (Finset.mem_filter.mp hD).1 hp)),
        Nat.primeFactors_prod (fun p hp => pr p (sub D' (Finset.mem_filter.mp hD').1 hp))] at h
    have incl : Tq.image d ⊆ Finset.Icc 1 ⌊Y/(q:ℝ)⌋₊ := by
      intro n hn
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hT,hbound⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_Icc.mpr ⟨zz04 pr (sub D hT),
        Nat.le_floor ((le_div_iff₀ qp).mpr (by simpa [mul_comm] using hbound))⟩
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg incl
      (f := fun n => tailWeight z q*(tailWeight z n*modulusRatio n))
      (fun n _ _ => mul_nonneg (nn _) (mul_nonneg (nn _) (zz06 _).le)))
    rw [Finset.sum_image inj]
    apply Finset.sum_le_sum
    intro D hD
    rw [mul_comm (tailWeight z (d D))]
    apply mul_le_mul_of_nonneg_left _ (nn q)
    apply le_mul_of_one_le_right (nn _)
    exact Finset.one_le_prod fun p hp => zz00 (Nat.prime_of_mem_primeFactors hp)
  have sum := Finset.sum_le_sum (fun D (hD:D∈T) => mul_le_mul_of_nonneg_left (maj D hD) (nn (d D)))
  simp_rw [mul_add,Finset.sum_add_distrib] at sum
  have logZ : Real.log (2*Z) ≤ 2*L := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne',Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change (∑ D ∈ T,tailWeight z (d D)*row D) ≤ (A*H+2*B)*Y*L
  nlinarith only [sum,topSum,lowSum,mul_le_mul_of_nonneg_left logZ (show 0≤B*Y by positivity [hY])]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem primitive_weighted_scaled :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z : ℝ, 3 ≤ x → 1 ≤ z → ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x^2 →
    ∀ S : Finset ℕ, (∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ x ∧ a.Coprime m) →
      (∀ a ∈ S, ∀ b ∈ S, a ∣ b → a=b) →
      (∑ a ∈ S,tailWeight z a/a)*modulusRatio m*Real.sqrt (1+Real.log (Real.log x)) ≤ C*Real.log x := by
  obtain ⟨A,hA,bound⟩ := zz2b
  let b := Real.sqrt (Real.log (Real.log 3))
  have h0 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have bp : 0 < b := Real.sqrt_pos.mpr (Real.log_pos h0)
  refine ⟨A*(1+1/b),by positivity,?_⟩
  intro x z hx hz m hm hmx S hs prim
  let u := Real.log (Real.log x)
  have uu : Real.log (Real.log 3) ≤ u :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hx)
  have up : 0 < u := (Real.log_pos h0).trans_le uu
  have root : b ≤ Real.sqrt u := Real.sqrt_le_sqrt uu
  have hroot := Real.sq_sqrt up.le
  have bigroot : Real.sqrt (1+u) ≤ (1+1/b)*Real.sqrt u := by
    have H : Real.sqrt (1+u) ≤ 1+Real.sqrt u := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by linarith)]
      nlinarith [Real.sqrt_nonneg u]
    apply H.trans
    rw [add_mul,one_mul]
    have L := mul_le_mul_of_nonneg_left root (one_div_pos.mpr bp).le
    rw [one_div_mul_cancel bp.ne'] at L
    linarith
  let s := ∑ a ∈ S,tailWeight z a/a
  have nn : 0 ≤ s := Finset.sum_nonneg fun a _ => div_nonneg
    (zero_le_one.trans (zz05 hz a)) (Nat.cast_nonneg _)
  have hh := (le_div_iff₀ (Real.sqrt_pos.mpr up)).mp (bound x z m hx hz hm hmx S hs prim)
  have eq : (m.totient:ℝ)/m * modulusRatio m=1 := by
    rw [div_mul_eq_mul_div,zz1s,div_self (by exact_mod_cast hm.ne')]
  have sm : s*modulusRatio m*Real.sqrt u ≤ A*Real.log x := by
    change s*Real.sqrt u ≤ _ at hh
    have H := mul_le_mul_of_nonneg_right hh (zz06 m).le
    nlinarith only [H,congrArg (A*Real.log x * ·) eq]
  change s*modulusRatio m*Real.sqrt (1+u) ≤ _
  apply (mul_le_mul_of_nonneg_left bigroot (mul_nonneg nn (zz06 m).le)).trans
  nlinarith only [mul_le_mul_of_nonneg_left sm (show 0≤1+1/b by positivity)]

/-- Both S₁ and S₂ of §8, with their individual primitive numerator fibers.
D and A choose the negative and positive offsets among the residual primes.
The coefficients are exactly h(d) h(a)/a, h(q), and h(t)/t. -/
theorem sectionEight_sum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset ℕ), (∀ p ∈ P,p.Prime) →
    ∀ (x Y z : ℝ) (J : ℕ), 3 ≤ x → 1 ≤ Y → 1 ≤ z → 0 < J →
    let d := primeSubsetProduct
    let m := fun D => d (P \ D)
    let T := P.powerset.filter (fun D => (m D:ℝ) ≤ x^2)
    let I := fun D => (Finset.Icc 1 ⌊Y/(d D:ℝ)⌋₊).filter (fun q => q.Coprime (m D))
    ∀ S : Finset ℕ → Finset ℕ → ℕ → Finset ℕ,
      (∀ D ∈ T, (m D).Coprime J) →
      (∀ D ∈ T, ∀ A ∈ (P \ D).powerset, ∀ q ∈ I D, (S D A q).Nonempty → ((m D:ℝ)*J) ≤ x^2) →
      (∀ D ∈ T, ∀ A ∈ (P \ D).powerset, ∀ q ∈ I D,
        (∀ t ∈ S D A q, 0<t ∧ (t:ℝ) ≤ x ∧ t.Coprime (m D*J)) ∧
        (∀ a ∈ S D A q, ∀ b ∈ S D A q, a ∣ b → a=b)) →
      (∑ D ∈ T, tailWeight z (d D)*
        ∑ q ∈ I D,tailWeight z q*∑ A ∈ (P \ D).powerset,(∏ p ∈ A,tailWeight z p/p)*
          ∑ t ∈ S D A q,tailWeight z t/t)*modulusRatio J ≤ C*Y*Real.log x := by
  obtain ⟨K,hK,behr⟩ := primitive_weighted_scaled
  obtain ⟨B,hB,den⟩ := denominator_convolution
  let H := Real.exp (2*(Real.exp 4-1))
  refine ⟨K*H*B,by dsimp [H]; positivity,?_⟩
  intro P pr x Y z J hx hY hz hJ d m T I S cop height family
  let L := Real.sqrt (1+Real.log (Real.log x))
  have lx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have lp : 0 < L := Real.sqrt_pos.mpr (by linarith [Real.log_nonneg lx])
  let scale := modulusRatio J * L
  have sp : 0 < scale := mul_pos (zz06 _) lp
  let u := fun D A q => ∑ t ∈ S D A q,tailWeight z t/t
  let f := fun A : Finset ℕ => ∏ p ∈ A,tailWeight z p/p
  have nn n := zero_le_one.trans (zz05 hz n)
  have fp A : 0 ≤ f A := Finset.prod_nonneg fun p _ => div_nonneg (nn _) (Nat.cast_nonneg _)
  have cell D (hD : D∈T) A (hA : A∈(P \ D).powerset) q (hq : q∈I D) :
      u D A q * scale ≤ K*Real.log x/modulusRatio (m D) := by
    apply (le_div_iff₀ (zz06 _)).mpr
    by_cases ne : (S D A q).Nonempty
    · have mp : 0 < m D := zz04 pr Finset.sdiff_subset
      have H := behr x z hx hz (m D*J) (mul_pos mp hJ) (by exact_mod_cast height D hD A hA q hq ne)
        _ (family D hD A hA q hq).1 (family D hD A hA q hq).2
      have eq : modulusRatio (m D*J) = modulusRatio (m D)*modulusRatio J := by
        rw [modulusRatio,Nat.primeFactors_mul mp.ne' hJ.ne',Finset.prod_union (cop D hD).disjoint_primeFactors]
        rfl
      rw [eq] at H
      simpa only [u,scale,L,mul_assoc,mul_comm,mul_left_comm] using H
    · simp [u,Finset.not_nonempty_iff_eq_empty.mp ne]
      positivity [zero_le_one.trans lx]
  have row D (hD : D∈T) q (hq : q∈I D) :
      (∑ A ∈ (P \ D).powerset, f A*u D A q)*scale ≤ K*Real.log x*H := by
    have h := tailWeight_subset_sum (P \ D) (fun p hp => pr p (Finset.mem_sdiff.mp hp).1) hz
    rw [← zz1q (fun p (hp:p∈P \ D) => pr p (Finset.mem_sdiff.mp hp).1)] at h
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ A ∈ (P \ D).powerset, f A*(K*Real.log x/modulusRatio (m D)) :=
        Finset.sum_le_sum fun A hA => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cell D hD A hA q hq) (fp A)
      _ = (∑ A ∈ (P \ D).powerset,f A)*(K*Real.log x/modulusRatio (m D)) := (Finset.sum_mul ..).symm
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right h (show 0 ≤ K*Real.log x/modulusRatio (m D) by positivity [zz06 (m D),zero_le_one.trans lx])).trans_eq
        change H*modulusRatio (m D)*(K*Real.log x/modulusRatio (m D))=_
        field_simp [(zz06 (m D)).ne']
  have sumrow D (hD : D∈T) :
      (∑ q ∈ I D, tailWeight z q*(∑ A ∈ (P \ D).powerset,f A*u D A q))*scale ≤
        (∑ q ∈ I D,tailWeight z q)*(K*Real.log x*H) := by
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_le_sum fun q hq => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (row D hD q hq) (nn q)
  let sum := ∑ D ∈ T, tailWeight z (d D)*∑ q ∈ I D, tailWeight z q*∑ A ∈ (P \ D).powerset,f A*u D A q
  have bound : sum*scale ≤ (B*Y*L)*(K*Real.log x*H) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (den P pr x Y z hx hY hz)
      (show 0≤K*Real.log x*H by dsimp only [H]; positivity [zero_le_one.trans lx]))
    dsimp only [sum]
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro D hD
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sumrow D hD) (nn _)
  change sum*modulusRatio J ≤ K*H*B*Y*Real.log x
  apply le_of_mul_le_mul_right _ lp
  dsimp only [scale] at bound
  linarith only [bound]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- Natural number specified by its exponents on a finite set of primes. -/
def primeBlock (P : Finset ℕ) (v : ℕ → ℕ) := ∏ p ∈ P, p^(v p)

theorem zz03 (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (v : ℕ → ℕ) : 0 < primeBlock P v :=
  Finset.prod_pos fun p hp => pow_pos (pr p hp).pos _

theorem zz02 (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (v : ℕ → ℕ) (q : ℕ) :
    (primeBlock P v).factorization q = if q∈P then v q else 0 := by
  induction P using Finset.induction_on with
  | empty => simp [primeBlock]
  | @insert p T fresh ih =>
    have pt : p.Prime := pr p (Finset.mem_insert_self ..)
    have primes q (hq : q∈T) := pr q (Finset.mem_insert_of_mem hq)
    rw [primeBlock,Finset.prod_insert fresh]
    change (p^v p*primeBlock T v).factorization q = _
    rw [Nat.factorization_mul (pow_pos pt.pos (v p)).ne'
      (zz03 T primes v).ne',Finsupp.add_apply,pt.factorization_pow]
    change _ + (primeBlock T v).factorization q = _
    rw [ih primes]
    by_cases eq : q=p
    · subst q; simp [fresh]
    · simp [eq]

private theorem block_factors_dvd {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : 0 < n)
    {v : ℕ → ℕ} (le : ∀ p ∈ P, v p ≤ n.factorization p) : primeBlock P v ∣ n := by
  apply (Nat.factorization_le_iff_dvd (zz03 P pr v).ne' hn.ne').mp
  intro p
  rw [zz02 P pr]
  split_ifs with h
  · exact le p h
  · exact Nat.zero_le _

private theorem zz0d {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (q : ℕ) :
    (primeSubsetProduct P).factorization q = if q ∈ P then 1 else 0 := by
  simpa [primeBlock,primeSubsetProduct] using zz02 P pr (fun _ => 1) q

/-- At a positive center, the two squarefree offset divisors recover the
numerator contribution of every prime in the structured set. -/
theorem positive_center_factorization (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime)
    (k : ℕ → ℤ) (hk : ∀ p ∈ P, 0 < k p) (a : ℝ)
    (close : ∀ p ∈ P, (vertexVal p a-k p).natAbs ≤ 1) :
    let Aplus := P.filter (fun p => vertexVal p a = k p+1)
    let Aminus := P.filter (fun p => vertexVal p a = k p-1)
    primeBlock P (vertexNum a).factorization * primeSubsetProduct Aminus =
      primeBlock P (fun p => (k p).toNat)*primeSubsetProduct Aplus := by
  let A := P.filter (fun p => vertexVal p a = k p+1)
  let B := P.filter (fun p => vertexVal p a = k p-1)
  have ap := zz04 pr (show A⊆P from Finset.filter_subset ..)
  have bp := zz04 pr (show B⊆P from Finset.filter_subset ..)
  apply Nat.eq_of_factorization_eq (mul_pos (zz03 _ pr _) bp).ne'
    (mul_pos (zz03 _ pr _) ap).ne'
  intro p
  simp only [Nat.factorization_mul (zz03 _ pr _).ne' bp.ne',
    Nat.factorization_mul (zz03 _ pr _).ne' ap.ne',Finsupp.add_apply,
    zz02 P pr,zz0d (fun q (hq:q∈A) => pr q (Finset.mem_filter.mp hq).1),
    zz0d (fun q (hq:q∈B) => pr q (Finset.mem_filter.mp hq).1),A,B,Finset.mem_filter]
  by_cases h : p∈P
  · have pos := hk p h
    have near := close p h
    have exponent := (zz0f a (pr p h)).1
    simp only [h,if_true,true_and]
    split_ifs <;> omega
  · simp [h]

/-- Extract the outside factor of n after fixing all of its exponents on P.
Its prime factors avoid P. -/
theorem extract_prime_block {n : ℕ} (hn : 0 < n) (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    let b := primeBlock P n.factorization
    ∃ a : ℕ, 0 < a ∧ n=b*a ∧ Disjoint a.primeFactors P := by
  let b := primeBlock P n.factorization
  have d : b ∣ n := block_factors_dvd pr hn (fun _ _ => le_rfl)
  obtain ⟨a,e⟩ := d
  have ap : 0 < a := by
    by_contra! h
    have az : a=0 := by omega
    simp [az] at e
    omega
  refine ⟨a,ap,e,Finset.disjoint_left.mpr ?_⟩
  intro p ha hP
  have H := congrArg (fun i : ℕ => i.factorization p) e
  change n.factorization p = (b*a).factorization p at H
  rw [Nat.factorization_mul (zz03 _ pr _).ne' ap.ne',Finsupp.add_apply] at H
  have hb : b.factorization p = n.factorization p := by rw [zz02 P pr,if_pos hP]
  rw [hb] at H
  have hpos := (Nat.prime_of_mem_primeFactors ha).factorization_pos_of_dvd ap.ne' (Nat.dvd_of_mem_primeFactors ha)
  omega

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- The common positive residual-prime factor of the two numerators on an
edge is N divided by the two disjoint minus corrections. -/
theorem positive_center_gcd (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (k : ℕ → ℤ)
    (hk : ∀ p ∈ P, 0 < k p) (a b : ℝ)
    (cross : ∀ p ∈ P, valuationCross (k p) (vertexVal p a) (vertexVal p b)) :
    let A := P.filter (fun p => vertexVal p a = k p-1)
    let B := P.filter (fun p => vertexVal p b = k p-1)
    Disjoint A B ∧
      ((primeBlock P (vertexNum a).factorization).gcd (primeBlock P (vertexNum b).factorization)) *
        primeSubsetProduct A * primeSubsetProduct B = primeBlock P (fun p => (k p).toNat) := by
  intro A B
  constructor
  · apply Finset.disjoint_left.mpr
    intro p ha hb
    obtain ⟨hp,h⟩ := Finset.mem_filter.mp ha
    have hb' := (Finset.mem_filter.mp hb).2
    rcases cross p hp with h'|h' <;> omega
  · have ap := zz03 P pr (vertexNum a).factorization
    have bp := zz03 P pr (vertexNum b).factorization
    have Apos : 0 < primeSubsetProduct A := zz04 pr (Finset.filter_subset ..)
    have Bpos : 0 < primeSubsetProduct B := zz04 pr (Finset.filter_subset ..)
    have gp := Nat.gcd_pos_of_pos_left (primeBlock P (vertexNum b).factorization) ap
    apply Nat.eq_of_factorization_eq (mul_pos (mul_pos gp Apos) Bpos).ne' (zz03 _ pr _).ne'
    intro p
    rw [Nat.factorization_mul (mul_pos gp Apos).ne' Bpos.ne',Nat.factorization_mul gp.ne' Apos.ne',
      Nat.factorization_gcd ap.ne' bp.ne']
    simp only [Finsupp.add_apply,Finsupp.inf_apply,zz02 P pr,
      zz0d (fun q (hq : q∈A) => pr q (Finset.mem_filter.mp hq).1),
      zz0d (fun q (hq : q∈B) => pr q (Finset.mem_filter.mp hq).1),
      A,B,Finset.mem_filter]
    by_cases hp : p∈P
    · simp only [hp,true_and,if_true]
      have h := hk p hp
      have h1 := (zz0f a (pr p hp)).1
      have h2 := (zz0f b (pr p hp)).1
      rcases cross p hp with h'|h' <;> split_ifs <;> omega
    · simp [hp]

/-- In lowest terms a prime of the ratio is exactly a prime at which the
two rational vertices have different signed valuations. -/
theorem prime_of_vertex_ratio {X a b : ℝ} (ha : rationalVertex X a) (hb : rationalVertex X b)
    {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (cop : s.Coprime t) (eq : a*t=b*s)
    {p : ℕ} (hp : p.Prime) : p ∈ (s*t).primeFactors ↔ vertexVal p a ≠ vertexVal p b := by
  let : Fact p.Prime := ⟨hp⟩
  have ae := zz0n ha
  have be := zz0n hb
  have ap : (vertexRat a : ℝ) ≠ 0 := by rw [ae]; linarith [ha.1]
  have bp : (vertexRat b : ℝ) ≠ 0 := by rw [be]; linarith [hb.1]
  have fieldEq : vertexRat a*(t:ℚ) = vertexRat b*(s:ℚ) := by
    exact_mod_cast (show (vertexRat a:ℝ)*(t:ℝ)=(vertexRat b:ℝ)*(s:ℝ) by rwa [ae,be])
  have h := congrArg (padicValRat p) fieldEq
  simp only [padicValRat.mul (by exact_mod_cast ap : vertexRat a≠0) (Nat.cast_ne_zero.mpr ht.ne'),
    padicValRat.mul (by exact_mod_cast bp : vertexRat b≠0) (Nat.cast_ne_zero.mpr hs.ne')] at h
  have data (n : ℕ) : padicValRat p (n:ℚ) = (n.factorization p:ℤ) := by
    simp [padicValRat_def,padicValInt,Nat.factorization_def n hp]
  rw [data,data] at h
  change vertexVal p a + _ = vertexVal p b + _ at h
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,Nat.factorization_mul hs.ne' ht.ne',
    Finsupp.add_apply]
  rcases zz0w cop p with z|z <;> omega

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- The product of central-rectangle losses differs from the square of
the totient density by an absolute constant. -/
theorem structured_central_product (S : Finset ℕ) (pr : ∀ p ∈ S,p.Prime)
    (large : ∀ p ∈ S,2 < p) :
    (∏ p ∈ S,(1-1/(p:ℝ)))^2 ≤ Real.exp 3 * ∏ p ∈ S,(1-2/(p:ℝ)) := by
  have loc (p) (hp : p ∈ S) : (1-1/(p:ℝ))^2 ≤ Real.exp (3/(p:ℝ)^2)*(1-2/(p:ℝ)) := by
    have pp : (3:ℝ) ≤ p := by exact_mod_cast large p hp
    have pn : 0 < (p:ℝ) := by linarith
    have hp' : 0 ≤ 1-2/(p:ℝ) := sub_nonneg.mpr ((div_le_one pn).mpr (by linarith))
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp')
    field_simp
    nlinarith only [pp]
  rw [← Finset.prod_pow]
  have H := Finset.prod_le_prod (fun p (_ : p∈S) => sq_nonneg (1-1/(p:ℝ))) loc
  rw [Finset.prod_mul_distrib,← Real.exp_sum] at H
  have h : (∑ p ∈ S,3/(p:ℝ)^2) ≤ 3 := by
    have hh := mul_le_mul_of_nonneg_left (zz13 S pr) (by norm_num : (0:ℝ)≤3)
    rw [Finset.mul_sum] at hh
    simpa only [mul_one_div] using hh.trans (by norm_num)
  exact H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h)
    (Finset.prod_nonneg fun p hp => sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (pr p hp).pos)).mpr
      (by exact_mod_cast (large p hp).le))))

theorem zz1m {R : ℝ → ℝ → Prop} {U W : Finset ℝ} {P : Finset ℕ} {p : ℕ}
    (hp : p∈residualPrimes R U W P) {k : ℤ}
    (cross : ∀ a ∈ U, ∀ b ∈ W, R a b → valuationCross k (vertexVal p a) (vertexVal p b)) : k≠0 := by
  intro eq
  subst k
  have pp := zz0a hp
  obtain ⟨⟨a,ha,b,hb,edge,common⟩,_⟩ := mem_residualPrimes.mp hp
  have nozero (v : ℝ) (z : vertexVal p v=0) :
      p∉(vertexNum v).primeFactors ∧ p∉(vertexDen v).primeFactors := by
    obtain ⟨l,r⟩ := zz0f v pp
    rw [z] at l r
    constructor <;> intro h
    · have h' := Finsupp.mem_support_iff.mp (show p∈(vertexNum v).factorization.support by simpa using h)
      omega
    · have h' := Finsupp.mem_support_iff.mp (show p∈(vertexDen v).factorization.support by simpa using h)
      omega
  rcases cross a ha b hb edge with h|h
  · obtain ⟨n,d⟩ := nozero a h.1
    rcases Finset.mem_union.mp common with c|c
    · exact n (Finset.mem_inter.mp c).1
    · exact d (Finset.mem_inter.mp c).1
  · obtain ⟨n,d⟩ := nozero b h.1
    rcases Finset.mem_union.mp common with c|c
    · exact n (Finset.mem_inter.mp c).2
    · exact d (Finset.mem_inter.mp c).2

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- The record at a denominator prime selected in the three-rectangle step.
The central rectangle permits one additional power on at most one side. -/
private def denRecorded (k : ℤ) (j : Fin 3) (left : Bool) : ℕ :=
  if (left && decide (j=1)) || (!left && decide (j=2)) then (-k-1).toNat else (-k).toNat

private theorem den_record_data {k v w : ℤ} (hk : k<0) (j : Fin 3)
    (cross : valuationCross k v w)
    (row : if j=0 then k-v=0 ∨ k-v=1 else if j=1 then k-v= -1 else k-v=0)
    (col : if j=0 then k-w=0 ∨ k-w=1 else if j=1 then k-w=0 else k-w= -1) :
    v.toNat=0 ∧ w.toNat=0 ∧ denRecorded k j true ≤ (-v).toNat ∧
    denRecorded k j false ≤ (-w).toNat ∧
    min (-v).toNat (-w).toNat = min (denRecorded k j true) (denRecorded k j false) ∧
    (if j=0 then 0 else 1) = (denRecorded k j true - denRecorded k j false) +
      (denRecorded k j false - denRecorded k j true) := by
  fin_cases j <;> simp [denRecorded] at row col ⊢ <;> rcases cross with h|h <;> omega

private theorem zz0z (a : ℝ) {p : ℕ} (hp : p.Prime) :
    (vertexNum a).factorization p = (vertexVal p a).toNat := (zz0f a hp).1.symm

private theorem zz10 (a : ℝ) {p : ℕ} (hp : p.Prime) :
    (vertexDen a).factorization p = (-vertexVal p a).toNat := (zz0f a hp).2.symm

/-- Split the reduced numerator into factors supported on two disjoint prime
sets and a remainder coprime to each set. -/
theorem split_numerator_primes (a : ℕ) (ha : 0 < a) (P S : Finset ℕ) (dis : Disjoint P S)
    (pr : ∀ p ∈ P ∪ S,p.Prime) :
    ∃ t : ℕ, 0 < t ∧ a=primeBlock P a.factorization * primeBlock S a.factorization * t ∧
      Disjoint t.primeFactors (P ∪ S) := by
  obtain ⟨t,ht,eq,d⟩ := extract_prime_block ha (P∪S) pr
  exact ⟨t,ht,by simpa only [primeBlock,Finset.prod_union dis] using eq,d⟩

/-- Products of the two common prime parts give the whole gcd when all
common prime factors of the inputs lie in the recorded sets. -/
theorem gcd_blocks {a b : ℕ} (ha : 0<a) (hb : 0<b) (P S : Finset ℕ)
    (dis : Disjoint P S) (pr : ∀ p ∈ P ∪ S,p.Prime)
    (covers : ∀ p ∈ a.primeFactors ∩ b.primeFactors,p∈P∪S) :
    a.gcd b = (primeBlock P a.factorization).gcd (primeBlock P b.factorization) *
      (primeBlock S a.factorization).gcd (primeBlock S b.factorization) := by
  have pP p (hp:p∈P) := pr p (Finset.mem_union_left _ hp)
  have pS p (hp:p∈S) := pr p (Finset.mem_union_right _ hp)
  have Ppos (n:ℕ) := zz03 P pP n.factorization
  have Spos (n:ℕ) := zz03 S pS n.factorization
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne')
    (mul_ne_zero (Nat.gcd_ne_zero_left (Ppos a).ne') (Nat.gcd_ne_zero_left (Spos a).ne'))
  intro p
  rw [Nat.factorization_gcd ha.ne' hb.ne',Nat.factorization_mul (Nat.gcd_ne_zero_left (Ppos a).ne')
    (Nat.gcd_ne_zero_left (Spos a).ne'),Nat.factorization_gcd (Ppos a).ne' (Ppos b).ne',
    Nat.factorization_gcd (Spos a).ne' (Spos b).ne']
  simp only [Finsupp.add_apply,Finsupp.inf_apply,zz02 _ pP,zz02 _ pS]
  by_cases x : p ∈ P
  · simp [x,Finset.disjoint_left.mp dis x]
  by_cases y : p ∈ S
  · simp [x,y]
  have hh : p∉a.primeFactors ∨ p∉b.primeFactors := by
    by_contra! hh
    simpa [x,y] using covers p (Finset.mem_inter.mpr hh)
  rcases hh with z|z
  · have h : a.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using z)
    simp [x,y,h]
  · have h : b.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using z)
    simp [x,y,h]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- Initialize, run the exact-prime iteration, prune the exceptional edges
and maximize once more. All constants are uniform in the initial graph. -/
theorem prepared_structured_graph {M : ℝ} (hM : 0<M) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ C D : ℝ, 0<C ∧ 0≤D ∧
    ∀ {R : ℝ → ℝ → Prop} {U W : Finset ℝ}, (∀ a ∈ U, 0<a) → (∀ b ∈ W, 0<b) →
      0 < inducedEdgeMass R U W → ∀ z : ℝ, 1 ≤ z →
      ∃ R' : ℝ → ℝ → Prop, ∃ G : ExactRationalGCDGraph R', ∃ k : ℕ → ℤ,
        G.U ⊆ U ∧ G.W ⊆ W ∧ (∀ a b, R' a b → R a b) ∧ thetaMaximal 3 R' G.U G.W ∧
        (∀ p ∈ G.residual, N < p ∧ k p ≠ 0) ∧
        (∀ a ∈ G.U, ∀ b ∈ G.W, R' a b → (∀ p ∈ G.residual, valuationCross (k p) (vertexVal p a) (vertexVal p b)) ∧
          (∑ p ∈ G.residual.filter (fun p : ℕ => z < (p:ℝ) ∧ vertexVal p a ≠ vertexVal p b),1/(p:ℝ)) ≤ D/z) ∧
        C*G.bonus N M*gcdQuality 3 (inducedEdgeMass R U W) (reciprocalMass U) (reciprocalMass W) 1 ≤ G.quality 3 := by
  obtain ⟨N,D,hD,cut,structureStep⟩ := cubic_structured_pruning hM
  let N' := max N 2
  let α := ((1/11:ℝ)^(3:ℝ))^(N'+1)
  refine ⟨N',Nat.le_max_right ..,(7/8:ℝ)^3*α,D,by dsimp [α]; positivity,hD,?_⟩
  intro R U W hu hw he z hz
  obtain ⟨H,hU,hW,hm,high,q⟩ := sharp_exact_subgraph (by norm_num : (2:ℝ)<3) le_rfl hM
    N' (fun p hp => cut p ((Nat.le_max_left ..).trans_lt hp)) hu hw he
  obtain ⟨F,hF,k,frac,keep⟩ := structureStep H hm
    (fun p hp => ⟨(Nat.le_max_left ..).trans_lt (high p hp).1,(high p hp).2⟩) z hz
  let R' := fun a b => (a,b)∈F
  have rel (a b) (h:R' a b) : R a b := (Finset.mem_filter.mp (hF h)).2
  have feq : graphEdges R' H.U H.W = F := by
    ext t
    simp only [graphEdges,Finset.mem_filter,R',Prod.mk.eta]
    exact ⟨And.right,fun h => ⟨(Finset.mem_filter.mp (hF h)).1,h⟩⟩
  rw [← feq,zz1g] at frac
  have ep := (mul_pos (by norm_num : (0:ℝ)<7/8) H.posE).trans_le frac
  obtain ⟨V,v,Z,w,e,maximal,q'⟩ := zz16 (by norm_num : (1:ℝ)<3)
    H.factor_pos H.posU H.posW ep
  let G : ExactRationalGCDGraph R' := {
    U := V, W := Z, P := H.P, f := H.f, g := H.g, primes := H.primes,
    levels := fun p hp => ⟨fun a ha => (H.levels p hp).1 a (v ha),fun b hb => (H.levels p hp).2 b (w hb)⟩,
    posU := fun a ha => H.posU a (v ha), posW := fun b hb => H.posW b (w hb), posE := e }
  have rs : G.residual ⊆ H.residual :=
    zz0v v w (fun a _ b _ => rel a b) (Finset.Subset.refl H.P)
  have cross (a) (ha:a∈G.U) (b) (hb:b∈G.W) (edge:R' a b) (p) (hp:p∈G.residual) :
      valuationCross (k p) (vertexVal p a) (vertexVal p b) := (keep (a,b) edge).1 p (rs hp)
  refine ⟨R',G,k,v.trans hU,w.trans hW,rel,maximal,fun p hp =>
    ⟨(high p (rs hp)).1,zz1m hp (fun a ha b hb h => cross a ha b hb h p hp)⟩,
    fun a ha b hb h => ⟨cross a ha b hb h,?_⟩,?_⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ rs)
      (fun p _ _ => by positivity)).trans ((keep (a,b) h).2)
  · apply le_trans _ q'
    have cube := pow_le_pow_left₀ (mul_nonneg (by norm_num) H.posE.le) frac 3
    rw [mul_pow] at cube
    obtain ⟨up,wp⟩ := zz01 H.posU H.posW H.posE
    have leq := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right cube
      (sq_nonneg (reciprocalMass H.U*reciprocalMass H.W))) H.factor_pos.le
    change (7/8:ℝ)^3*α*H.bonus N' M*gcdQuality 3 _ _ _ 1 ≤ _
    change H.bonus N' M*(α*gcdQuality 3 _ _ _ 1) ≤ H.quality 3 at q
    calc
      _ = (7/8:ℝ)^3*(H.bonus N' M*(α*gcdQuality 3 _ _ _ 1)) := by ring
      _ ≤ (7/8:ℝ)^3*H.quality 3 := mul_le_mul_of_nonneg_left q (by norm_num)
      _ ≤ _ := by
        simp only [ExactRationalGCDGraph.quality,gcdQuality,show (3:ℝ)-1=2 by norm_num,Real.rpow_ofNat]
        simpa only [div_eq_mul_inv,mul_assoc] using leq

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- Clear all negative centers, as in the construction of G₃ in §8.
J contains exactly the central-case primes. Its squared totient correction
accounts for all the nonsummable quality losses. -/
theorem clear_negative_centers {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    (maximal : thetaMaximal 3 R G.U G.W) (k : ℕ → ℤ)
    (large : ∀ p ∈ G.residual, 2 < p)
    (cross : ∀ a ∈ G.U, ∀ b ∈ G.W, R a b → ∀ p ∈ G.residual,
      valuationCross (k p) (vertexVal p a) (vertexVal p b)) :
    let T := G.residual.filter (fun p => k p<0)
    ∃ V ⊆ G.U, ∃ W ⊆ G.W, ∃ j : ℕ → Fin 3,
      0 < inducedEdgeMass R V W ∧ thetaMaximal 3 R V W ∧
      (∀ p ∈ residualPrimes R V W (G.P ∪ T), 0 < k p) ∧
      (∀ a ∈ V, ∀ b ∈ W, R a b → ∀ p ∈ T,
        let f := denRecorded (k p) (j p) true
        let g := denRecorded (k p) (j p) false
        (vertexNum a).factorization p=0 ∧ (vertexNum b).factorization p=0 ∧
        f ≤ (vertexDen a).factorization p ∧ g ≤ (vertexDen b).factorization p ∧
        min ((vertexDen a).factorization p) ((vertexDen b).factorization p) = min f g) ∧
      let J := primeSubsetProduct (T.filter (fun p => j p=0))
      G.quality 3 ≤ Real.exp 3*(modulusRatio J)^2 *
        gcdQuality 3 (inducedEdgeMass R V W) (reciprocalMass V) (reciprocalMass W)
          (G.factor * ∏ p ∈ T, if j p=0 then 1 else (p:ℝ)) := by
  intro T
  let r := fun p v => k p-vertexVal p v
  have hp (p) (h:p∈T) := (Finset.mem_filter.mp h).1
  have pr p (h:p∈T) := zz0a (hp p h)
  have step (p) (h:p∈T) (a) (ha:a∈G.U) (b) (hb:b∈G.W) (edge:R a b) :
      (r p a=0 ∧ (r p b= -1 ∨ r p b=0 ∨ r p b=1)) ∨ ((r p a= -1 ∨ r p a=1) ∧ r p b=0) := by
    dsimp only [r]
    rcases cross a ha b hb edge p (hp p h) with h'|h' <;> omega
  obtain ⟨V,hV,W,hW,j,ep,hm,data,gain⟩ := zz2c (by norm_num : (1:ℝ)<3)
    T (fun p h => large p (hp p h)) r G.posU G.posW G.posE maximal G.factor_pos step
  refine ⟨V,hV,W,hW,j,ep,hm,?_,?_,?_⟩
  · intro p h
    have orig := zz0v hV hW (fun _ _ _ _ e => e) Finset.subset_union_left h
    have ne := zz1m orig (fun a ha b hb e => cross a ha b hb e p orig)
    by_contra! hneg
    exact (mem_residualPrimes.mp h).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨orig,lt_of_le_of_ne hneg ne⟩))
  · intro a ha b hb e p h
    have D := den_record_data (Finset.mem_filter.mp h).2 (j p) (cross a (hV ha) b (hW hb) e p (hp p h))
      ((data p h).1 a ha) ((data p h).2 b hb)
    simpa only [zz0z _ (pr p h),zz10 _ (pr p h)] using
      (show _ from And.intro D.1 ⟨D.2.1,D.2.2.1,D.2.2.2.1,D.2.2.2.2.1⟩)
  · let S := T.filter (fun p => j p=0)
    let J := primeSubsetProduct S
    have ps p (h:p∈S) := pr p (Finset.mem_filter.mp h).1
    have euler : (∏ p ∈ S,(1-1/(p:ℝ)))=(modulusRatio J)⁻¹ := by
      rw [zz1q ps,← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p h => by simpa only [one_div] using (zz1o (ps p h)).symm
    have price := structured_central_product S ps (fun p h => large p (hp p (Finset.mem_filter.mp h).1))
    rw [euler,inv_pow,← one_div,div_le_iff₀ (sq_pos_of_pos (zz06 _))] at price
    have loss : (∏ p ∈ T,if j p=0 then 1-2/(p:ℝ) else 1) = (∏ p ∈ S,(1-2/(p:ℝ))) :=
      (Finset.prod_filter ..).symm
    rw [← loss] at price
    obtain ⟨u,w⟩ := zz01 G.posU G.posW G.posE
    have qpos : 0 ≤ G.quality 3 :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg G.posE.le _) (Real.rpow_nonneg (mul_pos u w).le _)) G.factor_pos.le
    have H := mul_le_mul_of_nonneg_right price qpos
    have L := mul_le_mul_of_nonneg_left gain (show 0 ≤ Real.exp 3*(modulusRatio J)^2 by positivity)
    change _ ≤ Real.exp 3*(modulusRatio J)^2*_ 
    dsimp only [ExactRationalGCDGraph.quality] at H ⊢
    linarith only [H,L]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private def primeReciprocalTail (S : Finset ℕ) (z : ℝ) :=
  ∑ p ∈ S.filter (fun p : ℕ => z < (p:ℝ)),1/(p:ℝ)

private theorem primeReciprocalTail_union (S T : Finset ℕ) (z : ℝ) :
    primeReciprocalTail (S∪T) z ≤ primeReciprocalTail S z + primeReciprocalTail T z := by
  unfold primeReciprocalTail
  rw [Finset.filter_union]
  have H := Finset.sum_union_inter (s₁ := S.filter (fun p : ℕ => z<(p:ℝ))) (s₂ := T.filter (fun p : ℕ => z<(p:ℝ))) (f := fun p : ℕ => 1/(p:ℝ))
  have hn := Finset.sum_nonneg (s := (S.filter (fun p : ℕ => z<(p:ℝ))) ∩ (T.filter (fun p : ℕ => z<(p:ℝ)))) (f := fun p : ℕ => 1/(p:ℝ)) (fun _ _ => by positivity)
  linarith only [H,hn]

private theorem primeReciprocalTail_mono {S T : Finset ℕ} (h:S⊆T) (z : ℝ) :
    primeReciprocalTail S z ≤ primeReciprocalTail T z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h) (fun _ _ _ => by positivity)

private theorem zz1v (S : Finset ℕ) {z : ℝ} (zp : 0<z) :
    primeReciprocalTail S z ≤ (S.card:ℝ)/z := by
  let T := S.filter (fun p : ℕ => z<(p:ℝ))
  calc
    _ ≤ ∑ _p ∈ T,1/z := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le zp (Finset.mem_filter.mp hp).2.le
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)) zp.le

private theorem zz0r (z : ℝ) (n : ℕ) :
    Real.exp (4*z*primeReciprocalTail n.primeFactors z)=tailWeight z n := by
  rw [primeReciprocalTail,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  rw [mul_one_div]

/-- Convert the exceptional-edge condition to the four integer weights of
the two outside numerators and denominators. Residual primes are all charged
to the structured tail, including the positive centers. -/
theorem pay_prime_tail {z D : ℝ} (zp : 0 < z) (N : ℕ) (J B : Finset ℕ)
    (s t n q m r : ℕ) (high : 1 < primeTail s t z)
    (cover : (s*t).primeFactors ⊆ Finset.range (N+1) ∪ J ∪ B ∪ n.primeFactors ∪ q.primeFactors ∪ m.primeFactors ∪ r.primeFactors)
    (bad : primeReciprocalTail B z ≤ D/z) :
    Real.exp (4*z) ≤ Real.exp (4*((N:ℝ)+1+D)) * (Real.exp 4)^J.card *
      (tailWeight z n*tailWeight z q)*(tailWeight z m*tailWeight z r) := by
  have hh := (primeReciprocalTail_mono cover z)
  have uni (A C : Finset ℕ) := primeReciprocalTail_union A C z
  have bound (a b c d e f g : Finset ℕ) :
      primeReciprocalTail (a∪b∪c∪d∪e∪f∪g) z ≤
        primeReciprocalTail a z+primeReciprocalTail b z+primeReciprocalTail c z+
        primeReciprocalTail d z+primeReciprocalTail e z+primeReciprocalTail f z+primeReciprocalTail g z := by
    linarith only [uni a b,uni (a∪b) c,uni (a∪b∪c) d,uni (a∪b∪c∪d) e,uni (a∪b∪c∪d∪e) f,uni (a∪b∪c∪d∪e∪f) g]
  have hsum := hh.trans (bound ..)
  change 1 < primeReciprocalTail (s*t).primeFactors z at high
  have small := zz1v (Finset.range (N+1)) zp
  simp only [Finset.card_range,Nat.cast_add,Nat.cast_one] at small
  have e := high.le.trans hsum
  have h : 1 ≤ ((N:ℝ)+1+J.card+D)/z+primeReciprocalTail n.primeFactors z+
      primeReciprocalTail q.primeFactors z+primeReciprocalTail m.primeFactors z+primeReciprocalTail r.primeFactors z := by
    simp only [add_div] at small ⊢
    linarith only [e,small,zz1v J zp,bad]
  rw [← zz0r,← zz0r,← zz0r,← zz0r,
    ← Real.exp_nat_mul]
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*z by positivity)
  field_simp at H
  linarith only [H]

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

/-- Arithmetic data shared by the vertices on one side after removing
the negative residual centers. -/
structure VertexPrimeData where
  P : Finset ℕ
  T : Finset ℕ
  S : Finset ℕ
  primesP : ∀ p ∈ P,p.Prime
  primesT : ∀ p ∈ T,p.Prime
  primesS : ∀ p ∈ S,p.Prime
  disPT : Disjoint P T
  disPS : Disjoint P S
  disTS : Disjoint T S
  f : ℕ → ℤ
  d : ℕ → ℕ
  k : ℕ → ℤ
  kpos : ∀ p ∈ S,0<k p

namespace VertexPrimeData

def dplus (G : VertexPrimeData) := primeBlock G.P (fun p => (G.f p).toNat)
def dminus (G : VertexPrimeData) := primeBlock G.P (fun p => (-G.f p).toNat)*primeBlock G.T G.d
def N (G : VertexPrimeData) := primeBlock G.S (fun p => (G.k p).toNat)
def part (G : VertexPrimeData) (a : ℝ) := primeBlock G.S (vertexNum a).factorization
def minus (G : VertexPrimeData) (a : ℝ) := G.S.filter (fun p => vertexVal p a=G.k p-1)
def plus (G : VertexPrimeData) (a : ℝ) := G.S.filter (fun p => vertexVal p a=G.k p+1)
def numRest (G : VertexPrimeData) (a : ℝ) := vertexNum a/(G.dplus*G.part a)
def denRest (G : VertexPrimeData) (a : ℝ) := vertexDen a/G.dminus

def Fits (G : VertexPrimeData) (a : ℝ) : Prop :=
  (∀ p ∈ G.P,vertexVal p a=G.f p) ∧ (∀ p ∈ G.T,G.d p ≤ (vertexDen a).factorization p) ∧
  (∀ p ∈ G.S,(vertexVal p a-G.k p).natAbs ≤ 1)

theorem positive (G : VertexPrimeData) :
    0 < G.dplus ∧ 0 < G.dminus ∧ 0 < G.N :=
  ⟨zz03 _ G.primesP _,mul_pos (zz03 _ G.primesP _) (zz03 _ G.primesT _),zz03 _ G.primesS _⟩

theorem num_factors {G : VertexPrimeData} {a : ℝ} (ha : 0 < vertexNum a) (h : G.Fits a) :
    vertexNum a = G.dplus * G.part a * G.numRest a ∧ 0 < G.numRest a ∧
      Disjoint (G.numRest a).primeFactors (G.P ∪ G.S) := by
  have primes p (hp : p∈G.P∪G.S) : p.Prime := (Finset.mem_union.mp hp).elim (G.primesP p) (G.primesS p)
  obtain ⟨t,ht,e,dis⟩ := split_numerator_primes (vertexNum a) ha G.P G.S G.disPS primes
  have eq : primeBlock G.P (vertexNum a).factorization = G.dplus :=
    Finset.prod_congr rfl fun p hp => by rw [zz0z _ (G.primesP p hp),h.1 p hp]
  rw [eq] at e
  have base := mul_pos G.positive.1 (zz03 _ G.primesS (vertexNum a).factorization)
  have val : G.numRest a=t := by
    change vertexNum a/(G.dplus*G.part a) = t
    conv_lhs => lhs; rw [e]
    exact Nat.mul_div_cancel_left _ base
  rw [val]
  exact ⟨e,ht,dis⟩

theorem den_factors {G : VertexPrimeData} {a : ℝ} (h : G.Fits a) :
    vertexDen a = G.dminus * G.denRest a ∧ 0 < G.denRest a ∧
      Disjoint (vertexDen a).primeFactors G.S := by
  have hd : 0 < vertexDen a := (vertexRat a).pos
  have d : G.dminus ∣ vertexDen a := by
    apply (Nat.factorization_le_iff_dvd G.positive.2.1.ne' hd.ne').mp
    intro p
    simp only [dminus,Nat.factorization_mul (zz03 _ G.primesP _).ne' (zz03 _ G.primesT _).ne',
      Finsupp.add_apply,zz02 _ G.primesP,zz02 _ G.primesT]
    by_cases hp : p∈G.P
    · simp [hp,Finset.disjoint_left.mp G.disPT hp,zz10 _ (G.primesP p hp),h.1 p hp]
    by_cases ht : p∈G.T
    · simpa [hp,ht] using h.2.1 p ht
    · simp [hp,ht]
  refine ⟨(Nat.mul_div_cancel' d).symm,Nat.div_pos (Nat.le_of_dvd hd d) G.positive.2.1,Finset.disjoint_left.mpr ?_⟩
  intro p hd' hp
  have e := (zz0f a (G.primesS p hp)).2
  have pos := (G.primesS p hp).factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hd')
  have := G.kpos p hp
  have := h.2.2 p hp
  omega

theorem zz15 {G : VertexPrimeData} {a : ℝ} (h : G.Fits a) :
    G.part a * primeSubsetProduct (G.minus a) = G.N * primeSubsetProduct (G.plus a) ∧
    G.plus a ⊆ G.S \ G.minus a ∧ primeSubsetProduct (G.S \ G.minus a) ∣ G.part a := by
  refine ⟨positive_center_factorization _ G.primesS _ G.kpos a h.2.2,?_,?_⟩
  · intro p hp
    obtain ⟨hs,e⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨hs,fun h' => ?_⟩
    have := (Finset.mem_filter.mp (show p∈G.minus a from h')).2
    omega
  · apply (Nat.factorization_le_iff_dvd (zz04 G.primesS Finset.sdiff_subset).ne'
      (zz03 _ G.primesS _).ne').mp
    intro p
    rw [zz0d (fun p (hp:p∈G.S \ G.minus a) => G.primesS p (Finset.mem_sdiff.mp hp).1),
      zz02 _ G.primesS]
    by_cases hp : p∈G.S \ G.minus a
    · obtain ⟨hs,hm⟩ := Finset.mem_sdiff.mp hp
      have neq : vertexVal p a≠G.k p-1 := fun e => hm (Finset.mem_filter.mpr ⟨hs,e⟩)
      have := h.2.2 p hs
      have := G.kpos p hs
      have := (zz0f a (G.primesS p hs)).1
      simp only [if_pos hp,if_pos hs]; omega
    · simp [hp]
end VertexPrimeData
end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

namespace VertexPrimeData

theorem num_identity {G : VertexPrimeData} {a : ℝ} (ha : 0 < vertexNum a) (h : G.Fits a) :
    vertexNum a*primeSubsetProduct (G.minus a) =
      G.dplus*G.N*primeSubsetProduct (G.plus a)*G.numRest a := by
  have e := (G.num_factors ha h).1
  have e' := (G.zz15 h).1
  calc
    _ = G.dplus*(G.part a*primeSubsetProduct (G.minus a))*G.numRest a := by
      conv_lhs => lhs; rw [e]
      ring
    _ = _ := by rw [e']; ring

private theorem same_fiber_factor {G : VertexPrimeData} {a b : ℝ} (ha : G.Fits a) (hb : G.Fits b)
    (sm : G.minus a=G.minus b) (sp : G.plus a=G.plus b) : G.part a=G.part b := by
  have e := (G.zz15 ha).1
  rw [sm,sp,← (G.zz15 hb).1] at e
  exact Nat.eq_of_mul_eq_mul_right (zz04 G.primesS (Finset.filter_subset ..)) e

private theorem same_fiber_primitive {G : VertexPrimeData} {V : Finset ℝ} {x a b : ℝ}
    (prim : primitiveNumerators V) (av : a∈V) (bv : b∈V) (ra : rationalVertex x a)
    (rb : rationalVertex x b) (ha : G.Fits a) (hb : G.Fits b)
    (sm : G.minus a=G.minus b) (sp : G.plus a=G.plus b) (sd : G.denRest a=G.denRest b)
    (dvd : G.numRest a ∣ G.numRest b) : a=b := by
  obtain ⟨ap,aq,eqA,_,_⟩ := zz07 ra
  obtain ⟨bp,bq,eqB,_,_⟩ := zz07 rb
  have eqQ : vertexDen a = vertexDen b := by
    rw [(G.den_factors ha).1,(G.den_factors hb).1,sd]
  have nA := (G.num_factors ap ha).1
  have nB := (G.num_factors bp hb).1
  have e := same_fiber_factor ha hb sm sp
  have d : vertexNum a ∣ vertexNum b := by
    conv_lhs => rw [nA]
    conv_rhs => rw [nB]
    rw [e]
    exact mul_dvd_mul (dvd_refl _) dvd
  rw [eqQ] at eqA
  have dna := zz0y a
  rw [eqQ] at dna
  have denpos : (vertexDen b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bq.ne'
  have A := (eq_div_iff denpos).mpr eqA
  have B := (eq_div_iff denpos).mpr eqB
  have eqN := prim _ _ _ bq dna (zz0y b) (A ▸ av) (B ▸ bv) d
  exact A.trans ((congrArg (fun n : ℕ => (n:ℝ)/(vertexDen b:ℝ)) eqN).trans B.symm)

private theorem coprime_prime_product {n : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P,p.Prime)
    (dis : Disjoint n.primeFactors P) (hn : 0<n) : n.Coprime (primeSubsetProduct P) :=
  (Nat.disjoint_primeFactors hn.ne' (zz04 pr (Finset.Subset.refl P)).ne').mp
    (by simpa only [primeSubsetProduct,Nat.primeFactors_prod pr] using dis)

/-- Sum of the two outside weights over vertices once the product of the
minus offset and the outside denominator has a common upper bound. -/
theorem vertex_weight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : VertexPrimeData) (V : Finset ℝ) (x Y z : ℝ) (J : ℕ),
      3 ≤ x → 1 ≤ Y → 1 ≤ z → 0<J → Disjoint J.primeFactors G.S →
      primitiveNumerators V → (∀ a∈V,rationalVertex x a ∧ G.Fits a ∧ J ∣ vertexDen a ∧
        (primeSubsetProduct (G.minus a):ℝ)*G.denRest a ≤ Y) →
      (∑ a ∈ V,1/a*tailWeight z (G.numRest a)*tailWeight z (G.denRest a)) *
          (G.dplus*G.N*modulusRatio J:ℝ) ≤ C*(G.dminus:ℝ)*Y^2*Real.log x := by
  obtain ⟨C,hC,count⟩ := sectionEight_sum_bound
  refine ⟨C,hC,?_⟩
  intro G V x Y z J hx hY hz hJ disJ prim hyp
  let d := primeSubsetProduct
  let m := fun D => d (G.S \ D)
  let T := G.S.powerset.filter (fun D => (m D:ℝ)≤x^2)
  let I := fun D => (Finset.Icc 1 ⌊Y/(d D:ℝ)⌋₊).filter (fun q => q.Coprime (m D))
  let Vd := fun D => V.filter (fun a => G.minus a=D)
  let Vq := fun D q => (Vd D).filter (fun a => G.denRest a=q)
  let Va := fun D q A => (Vq D q).filter (fun a => G.plus a=A)
  let F := fun D A q => (Va D q A).image G.numRest
  let f := fun A : Finset ℕ => ∏ p ∈ A,tailWeight z p/p
  let g := fun a => 1/a*tailWeight z (G.numRest a)*tailWeight z (G.denRest a)
  let Q := (G.dplus:ℝ)*G.N
  let K := (G.dminus:ℝ)*Y
  have nn n := zero_le_one.trans (zz05 hz n)
  have mp D : 0 < m D := zz04 G.primesS Finset.sdiff_subset
  have vd {a D} (h:a∈Vd D) := Finset.mem_filter.mp h
  have vq {a D q} (h:a∈Vq D q) := Finset.mem_filter.mp h
  have va {a D q A} (h:a∈Va D q A) := Finset.mem_filter.mp h
  have base {a D q A} (h:a∈Va D q A) := (vd (vq (va h).1).1).1
  have hxpos : 0≤x := by linarith
  have kp : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have Qp : 0<Q := mul_pos (Nat.cast_pos.mpr G.positive.1) (Nat.cast_pos.mpr G.positive.2.2)
  have arith a (h:a∈V) :
      (m (G.minus a):ℝ) ≤ x ∧ (G.numRest a:ℝ) ≤ x ∧ 0 < G.numRest a ∧
      (G.numRest a).Coprime (m (G.minus a)*J) ∧ G.denRest a∈I (G.minus a) := by
    obtain ⟨ra,hit,jd,cap⟩ := hyp a h
    obtain ⟨ap,qp,_,height,_⟩ := zz07 ra
    obtain ⟨na,nt,tdis⟩ := G.num_factors ap hit
    obtain ⟨qa,qt,qdis⟩ := G.den_factors hit
    have ndiv : G.numRest a ∣ vertexNum a := ⟨_,by rw [mul_comm (G.numRest a)]; exact na⟩
    have qdiv : G.denRest a ∣ vertexDen a := ⟨_,by rw [mul_comm (G.denRest a)]; exact qa⟩
    have partdiv : G.part a ∣ vertexNum a :=
      (dvd_mul_left ..).trans (show G.dplus*G.part a ∣ vertexNum a from ⟨_,na⟩)
    have mdiv := (G.zz15 hit).2.2.trans partdiv
    have cpr (s : ℕ) (hs : Disjoint s.primeFactors G.S) (pos : 0<s) : s.Coprime (m (G.minus a)) :=
      coprime_prime_product (fun p hp => G.primesS p (Finset.mem_sdiff.mp hp).1)
        (hs.mono_right Finset.sdiff_subset) pos
    have qcop := (cpr _ qdis qp).coprime_dvd_left qdiv
    have tcop := cpr _ (tdis.mono_right Finset.subset_union_right) nt
    have jb := ((zz0y a).coprime_dvd_left ndiv).coprime_dvd_right jd
    have dpos : 0 < (d (G.minus a):ℝ) := Nat.cast_pos.mpr
      (zz04 G.primesS (Finset.filter_subset ..))
    refine ⟨(by exact_mod_cast Nat.le_of_dvd ap mdiv : (m (G.minus a):ℝ)≤vertexNum a).trans height,
      (by exact_mod_cast Nat.le_of_dvd ap ndiv : (G.numRest a:ℝ)≤vertexNum a).trans height,
      nt,tcop.mul_right jb,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨qt,?_⟩,qcop⟩⟩
    exact Nat.le_floor ((le_div_iff₀ dpos).mpr (by simpa [mul_comm] using cap))
  have inT a (h:a∈V) : G.minus a∈T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),
    (arith a h).1.trans (by nlinarith)⟩
  have inA {a D q} (h:a∈Vq D q) : G.plus a∈(G.S \ D).powerset := by
    obtain ⟨v,e⟩ := vd (vq h).1
    rw [← e]
    exact Finset.mem_powerset.mpr (G.zz15 (hyp a v).2.1).2.1
  have cf := count G.S G.primesS x Y z J hx hY hz hJ F
    (fun D _ => (coprime_prime_product (fun p hp => G.primesS p (Finset.mem_sdiff.mp hp).1)
      (disJ.mono_right Finset.sdiff_subset) hJ).symm) (by
      intro D _ A _ q _ ne
      obtain ⟨n,hn⟩ := ne
      obtain ⟨a,ha,_⟩ := Finset.mem_image.mp hn
      have v := base ha
      have r := hyp a v
      have hj := ((by exact_mod_cast Nat.le_of_dvd (zz07 r.1).2.1 r.2.2.1 : (J:ℝ)≤vertexDen a)).trans (zz07 r.1).2.2.2.2
      rw [← (vd (vq (va ha).1).1).2,pow_two]
      exact mul_le_mul (arith a v).1 hj (Nat.cast_nonneg _) hxpos) (by
      intro D _ A _ q _
      constructor
      · intro n hn
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
        have h := arith a (base ha)
        rw [← (vd (vq (va ha).1).1).2]
        exact ⟨h.2.2.1,h.2.1,h.2.2.2.1⟩
      · intro a ha b hb dvd
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
        have rv := hyp v (base hv)
        have rw' := hyp w (base hw)
        exact congrArg G.numRest (same_fiber_primitive prim (base hv) (base hw) rv.1 rw'.1 rv.2.1 rw'.2.1
          ((vd (vq (va hv).1).1).2.trans (vd (vq (va hw).1).1).2.symm)
          ((va hv).2.trans (va hw).2.symm) ((vq (va hv).1).2.trans (vq (va hw).1).2.symm) dvd))
  have point a (h:a∈V) :
      Q*g a ≤ K * (tailWeight z (d (G.minus a)) * (tailWeight z (G.denRest a) *
        (f (G.plus a)*(tailWeight z (G.numRest a)/G.numRest a)))) := by
    obtain ⟨ra,hit,jd,cap⟩ := hyp a h
    obtain ⟨np,dp,repr,_,_⟩ := zz07 ra
    have scale : (G.dplus:ℝ)*G.N*(d (G.plus a):ℝ)*G.numRest a =
        a*((G.dminus:ℝ)*G.denRest a)*(d (G.minus a):ℝ) := by
      have eq := G.num_identity np hit
      have H : (vertexNum a:ℝ)*(d (G.minus a):ℝ) =
          (G.dplus:ℝ)*G.N*(d (G.plus a):ℝ)*G.numRest a := by exact_mod_cast eq
      rw [← H,← repr]
      conv_lhs => rw [(G.den_factors hit).1,Nat.cast_mul]
    have factor : 1/(d (G.plus a):ℝ) ≤ f (G.plus a) := by
      dsimp only [d,f,primeSubsetProduct]
      rw [Nat.cast_prod,Finset.prod_div_distrib]
      exact div_le_div_of_nonneg_right (Finset.one_le_prod fun p _ => zz05 hz p)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    have ap : 0 < a := zero_lt_one.trans_le ra.1
    have fp : 0 < (d (G.plus a):ℝ) := Nat.cast_pos.mpr (zz04 G.primesS (Finset.filter_subset ..))
    have tp : 0 < (G.numRest a:ℝ) := Nat.cast_pos.mpr (arith a h).2.2.1
    have val : Q*(1/a) ≤ K*(1/(d (G.plus a):ℝ))*(1/(G.numRest a:ℝ)) := by
      dsimp only [Q,K]; field_simp
      nlinarith only [scale,mul_le_mul_of_nonneg_left cap (show 0 ≤ a*(G.dminus:ℝ) by positivity)]
    have bound := mul_le_mul_of_nonneg_right val (mul_nonneg (nn (G.numRest a)) (nn (G.denRest a)))
    have fpos : 0 ≤ f (G.plus a) := (one_div_pos.mpr fp).le.trans factor
    have bound' := mul_le_mul_of_nonneg_left factor (show 0 ≤ K*(tailWeight z (G.numRest a)/G.numRest a)*tailWeight z (G.denRest a) by positivity [nn (G.numRest a),nn (G.denRest a)])
    have b' := le_mul_of_one_le_right (show 0 ≤ K*(tailWeight z (G.denRest a)*(f (G.plus a)*(tailWeight z (G.numRest a)/G.numRest a))) by positivity [nn (G.denRest a),nn (G.numRest a),fpos]) (zz05 hz (d (G.minus a)))
    dsimp only [g]
    simp only [div_eq_mul_inv,one_mul] at bound bound' b' ⊢
    linarith only [bound,bound',b']
  let cost := fun D q A n => tailWeight z (d D)*(tailWeight z q*(f A*(tailWeight z n/n)))
  have sumeq : (∑ D ∈ T, ∑ q ∈ I D, ∑ A ∈ (G.S \ D).powerset, ∑ n ∈ F D A q,cost D q A n) =
      ∑ a ∈ V,cost (G.minus a) (G.denRest a) (G.plus a) (G.numRest a) := by
    rw [← Finset.sum_fiberwise_of_maps_to inT]
    apply Finset.sum_congr rfl
    intro D hD
    have hh (a) (h:a∈Vd D) : G.denRest a∈I D := (vd h).2 ▸ (arith a (vd h).1).2.2.2.2
    rw [← Finset.sum_fiberwise_of_maps_to hh]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← Finset.sum_fiberwise_of_maps_to (fun a (ha:a∈Vq D q) => inA ha)]
    apply Finset.sum_congr rfl
    intro A hA
    have inj : Set.InjOn G.numRest (Va D q A) := by
      intro v hv w hw e
      have rv := hyp v (base hv)
      have rw' := hyp w (base hw)
      exact same_fiber_primitive prim (base hv) (base hw) rv.1 rw'.1 rv.2.1 rw'.2.1
        ((vd (vq (va hv).1).1).2.trans (vd (vq (va hw).1).1).2.symm)
        ((va hv).2.trans (va hw).2.symm) ((vq (va hv).1).2.trans (vq (va hw).1).2.symm) (e ▸ dvd_refl _)
    rw [show F D A q=(Va D q A).image G.numRest from rfl,Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(vd (vq (va ha).1).1).2,(vq (va ha).1).2,(va ha).2]
  simp only [cost,← Finset.mul_sum] at sumeq
  have b := Finset.sum_le_sum point
  rw [← Finset.mul_sum,← Finset.mul_sum] at b
  change Q*∑ a ∈ V,g a ≤ K*∑ a ∈ V,cost (G.minus a) (G.denRest a) (G.plus a) (G.numRest a) at b
  rw [← sumeq] at b
  have fin := mul_le_mul_of_nonneg_right b (zz06 J).le
  have cfin := mul_le_mul_of_nonneg_left cf kp
  change (∑ a ∈ V,g a)*(Q*modulusRatio J) ≤ _
  dsimp only [K] at fin cfin
  linarith only [fin,cfin]

end VertexPrimeData
end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

namespace ExactRationalGCDGraph
variable {R : ℝ → ℝ → Prop}

def sideData (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) (left : Bool) : VertexPrimeData where
  P := G.P
  T := G.residual.filter (fun p => k p<0)
  S := G.residual.filter (fun p => 0<k p)
  primesP := G.primes
  primesT := fun _ h => zz0a (Finset.mem_filter.mp h).1
  primesS := fun _ h => zz0a (Finset.mem_filter.mp h).1
  disPT := Finset.disjoint_left.mpr fun _ hp h => (mem_residualPrimes.mp (Finset.mem_filter.mp h).1).2 hp
  disPS := Finset.disjoint_left.mpr fun _ hp h => (mem_residualPrimes.mp (Finset.mem_filter.mp h).1).2 hp
  disTS := Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_filter.mp h).2.not_gt (Finset.mem_filter.mp h').2
  f := if left then G.f else G.g
  d := fun p => denRecorded (k p) (j p) left
  k := k
  kpos := fun _ hp => (Finset.mem_filter.mp hp).2

def offsetSize (A : VertexPrimeData) (a : ℝ) := A.denRest a * primeSubsetProduct (A.minus a)

def commonNum (G : ExactRationalGCDGraph R) :=
  primeBlock G.P (fun p => min (G.f p).toNat (G.g p).toNat)

def commonDen (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) :=
  primeBlock G.P (fun p => min (-G.f p).toNat (-G.g p).toNat) *
    primeBlock (G.residual.filter (fun p => k p<0)) (fun p =>
      min (denRecorded (k p) (j p) true) (denRecorded (k p) (j p) false))

def centralJ (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) :=
  primeSubsetProduct ((G.residual.filter (fun p => k p<0)).filter (fun p => j p=0))

def newFactor (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) :=
  G.factor*∏ p ∈ G.residual.filter (fun p => k p<0), if j p=0 then 1 else (p:ℝ)

private theorem zz2a (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) :
    0<G.commonNum ∧ 0<G.commonDen k j ∧ 0<G.centralJ k j := by
  let A := G.sideData k j true
  exact ⟨zz03 _ G.primes _,mul_pos (zz03 _ G.primes _) (zz03 _ A.primesT _),
    zz04 A.primesT (Finset.filter_subset ..)⟩

theorem centralJ_aux (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) (b : Bool) :
    let A := G.sideData k j b
    G.centralJ k j ∣ A.dminus ∧ Disjoint (G.centralJ k j).primeFactors A.S := by
  intro A
  let T := A.T.filter (fun p => j p=0)
  have pr p (h:p∈T) := A.primesT p (Finset.mem_filter.mp h).1
  constructor
  · apply dvd_trans _ (dvd_mul_left ..)
    apply (Nat.factorization_le_iff_dvd (G.zz2a k j).2.2.ne' (zz03 _ A.primesT A.d).ne').mp
    intro p
    change (primeSubsetProduct T).factorization p ≤ (primeBlock A.T A.d).factorization p
    rw [zz0d pr,zz02 _ A.primesT]
    by_cases h : p∈T
    · obtain ⟨ht,hj⟩ := Finset.mem_filter.mp h
      have hk := (Finset.mem_filter.mp (show p∈G.residual.filter (fun p => k p<0) from ht)).2
      simp only [if_pos h,if_pos ht]
      change 1 ≤ denRecorded (k p) (j p) b
      cases b <;> simp [denRecorded,hj] <;> omega
    · simp [h]
  · change Disjoint (∏ p ∈ T,p).primeFactors A.S
    rw [Nat.primeFactors_prod pr]
    exact A.disTS.mono_left (Finset.filter_subset ..)

theorem factor_identity (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) :
    let A := G.sideData k j true
    let B := G.sideData k j false
    G.newFactor k j*(G.commonNum*G.commonDen k j:ℝ)^2 = (A.dplus*B.dplus*A.dminus*B.dminus:ℝ) := by
  intro A B
  let T := A.T
  have hP : (∏ p ∈ G.P,(p:ℝ)^(G.f p-G.g p).natAbs) *
      (∏ p ∈ G.P,(p:ℝ)^min (G.f p).toNat (G.g p).toNat)^2 *
      (∏ p ∈ G.P,(p:ℝ)^min (-G.f p).toNat (-G.g p).toNat)^2 =
      (∏ p ∈ G.P,(p:ℝ)^(G.f p).toNat)*(∏ p ∈ G.P,(p:ℝ)^(G.g p).toNat)*
      (∏ p ∈ G.P,(p:ℝ)^(-G.f p).toNat)*(∏ p ∈ G.P,(p:ℝ)^(-G.g p).toNat) := by
    simp only [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [← pow_mul,← pow_add]
    congr 1
    omega
  have hT : (∏ p ∈ T,if j p=0 then 1 else (p:ℝ))*
      (∏ p ∈ T,(p:ℝ)^min (A.d p) (B.d p))^2 =
      (∏ p ∈ T,(p:ℝ)^A.d p)*(∏ p ∈ T,(p:ℝ)^B.d p) := by
    simp only [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hk := (Finset.mem_filter.mp (show p∈G.residual.filter (fun p => k p<0) from hp)).2
    have e : (if j p=0 then 1 else (p:ℝ))=(p:ℝ)^(if j p=0 then 0 else 1 : ℕ) := by split <;> simp
    rw [e,← pow_mul,← pow_add,← pow_add]
    congr 1
    dsimp only [A,B,sideData,denRecorded]
    generalize j p = q
    fin_cases q <;> simp <;> omega
  dsimp only [newFactor,factor,commonNum,commonDen,VertexPrimeData.dplus,VertexPrimeData.dminus,primeBlock]
  push_cast
  dsimp only [A,B,T,sideData] at hT ⊢
  simp only [if_true,Bool.false_eq_true,if_false] at hT ⊢
  have eq := congrArg₂ (fun l r : ℝ => l*r) hP hT
  convert eq using 1 <;> ring

end ExactRationalGCDGraph
end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem gcd_primeBlock (P : Finset ℕ) (pr : ∀ p∈P,p.Prime) (f g h : ℕ → ℕ)
    (cell : ∀ p∈P,min (f p) (g p)=h p) :
    (primeBlock P f).gcd (primeBlock P g)=primeBlock P h := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (zz03 _ pr _).ne') (zz03 _ pr _).ne'
  intro p
  rw [Nat.factorization_gcd (zz03 _ pr _).ne' (zz03 _ pr _).ne',Finsupp.inf_apply,
    zz02 P pr,zz02 P pr,zz02 P pr]
  by_cases hp : p∈P <;> simp [hp,cell p]

namespace ExactRationalGCDGraph
variable {R : ℝ → ℝ → Prop}

def DenRecord (G : ExactRationalGCDGraph R) (k : ℕ → ℤ) (j : ℕ → Fin 3) (a b : ℝ) : Prop :=
  ∀ p ∈ G.residual.filter (fun p => k p<0),
    let f := denRecorded (k p) (j p) true
    let g := denRecorded (k p) (j p) false
    (vertexNum a).factorization p=0 ∧ (vertexNum b).factorization p=0 ∧
    f ≤ (vertexDen a).factorization p ∧ g ≤ (vertexDen b).factorization p ∧
    min ((vertexDen a).factorization p) ((vertexDen b).factorization p) = min f g

theorem edge_fits (G : ExactRationalGCDGraph R) {a b : ℝ} (ha : a∈G.U) (hb : b∈G.W)
    {k : ℕ → ℤ} {j : ℕ → Fin 3} (cross : ∀ p∈G.residual,valuationCross (k p) (vertexVal p a) (vertexVal p b))
    (recD : G.DenRecord k j a b) : (G.sideData k j true).Fits a ∧ (G.sideData k j false).Fits b := by
  have near p (hp:p∈G.residual) :
      (vertexVal p a-k p).natAbs ≤ 1 ∧ (vertexVal p b-k p).natAbs ≤ 1 := by
    rcases cross p hp with h|h <;> omega
  exact ⟨⟨fun p hp => (G.levels p hp).1 a ha,fun p hp => (recD p hp).2.2.1,
    fun p hp => (near p (Finset.mem_filter.mp hp).1).1⟩,
    ⟨fun p hp => (G.levels p hp).2 b hb,fun p hp => (recD p hp).2.2.2.1,
    fun p hp => (near p (Finset.mem_filter.mp hp).1).2⟩⟩

/-- The two gcd identities of §8. They determine the bracket on every edge
from its two outside denominators and its two minus corrections. -/
theorem edge_gcd_identities (G : ExactRationalGCDGraph R) {k : ℕ → ℤ} {j : ℕ → Fin 3}
    (nonzero : ∀ p∈G.residual,k p≠0) {x a b : ℝ} (ha : a∈G.U) (hb : b∈G.W) (edge : R a b)
    (ra : rationalVertex x a) (rb : rationalVertex x b)
    (cross : ∀ p∈G.residual,valuationCross (k p) (vertexVal p a) (vertexVal p b))
    (recD : G.DenRecord k j a b) :
    let A := G.sideData k j true
    let B := G.sideData k j false
    (vertexNum a).gcd (vertexNum b)*primeSubsetProduct (A.minus a)*primeSubsetProduct (B.minus b) =
      G.commonNum*A.N ∧ (vertexDen a).gcd (vertexDen b) = G.commonDen k j := by
  intro A B
  obtain ⟨fa,fb⟩ := G.edge_fits ha hb cross recD
  obtain ⟨ap,aq,_,_,_⟩ := zz07 ra
  obtain ⟨bp,bq,_,_,_⟩ := zz07 rb
  have residual {p} (h : p∈commonPrimes a b) (fresh : p∉G.P) : p∈G.residual :=
    mem_residualPrimes.mpr ⟨⟨a,ha,b,hb,edge,h⟩,fresh⟩
  have leftnum p (h:p∈G.P) : (vertexNum a).factorization p=(G.f p).toNat := by
    rw [zz0z _ (G.primes p h),(G.levels p h).1 a ha]
  have rightnum p (h:p∈G.P) : (vertexNum b).factorization p=(G.g p).toNat := by
    rw [zz0z _ (G.primes p h),(G.levels p h).2 b hb]
  have leftden p (h:p∈G.P) : (vertexDen a).factorization p=(-G.f p).toNat := by
    rw [zz10 _ (G.primes p h),(G.levels p h).1 a ha]
  have rightden p (h:p∈G.P) : (vertexDen b).factorization p=(-G.g p).toNat := by
    rw [zz10 _ (G.primes p h),(G.levels p h).2 b hb]
  have coverNum p (hp:p∈(vertexNum a).primeFactors ∩ (vertexNum b).primeFactors) : p∈G.P ∪ A.S := by
    by_cases h:p∈G.P
    · exact Finset.mem_union_left _ h
    have r := residual (Finset.mem_union_left _ hp) h
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨r,?_⟩)
    by_contra! le
    have zero := (recD p (Finset.mem_filter.mpr ⟨r,lt_of_le_of_ne le (nonzero p r)⟩)).1
    exact ((zz0a r).factorization_pos_of_dvd ap.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hp).1)).ne' zero
  have coverDen p (hp:p∈(vertexDen a).primeFactors ∩ (vertexDen b).primeFactors) : p∈G.P ∪ A.T := by
    by_cases h:p∈G.P
    · exact Finset.mem_union_left _ h
    have r := residual (Finset.mem_union_right _ hp) h
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨r,?_⟩)
    by_contra! le
    have ps : p∈A.S := Finset.mem_filter.mpr ⟨r,lt_of_le_of_ne le (nonzero p r).symm⟩
    exact Finset.disjoint_left.mp (A.den_factors fa).2.2 (Finset.mem_inter.mp hp).1 ps
  have n := gcd_blocks ap bp G.P A.S A.disPS
    (fun p hp => (Finset.mem_union.mp hp).elim (G.primes p) (A.primesS p)) coverNum
  have d := gcd_blocks aq bq G.P A.T A.disPT
    (fun p hp => (Finset.mem_union.mp hp).elim (G.primes p) (A.primesT p)) coverDen
  rw [gcd_primeBlock G.P G.primes _ _ _ (fun p hp => congrArg₂ min (leftnum p hp) (rightnum p hp))] at n
  rw [gcd_primeBlock G.P G.primes _ _ _ (fun p hp => congrArg₂ min (leftden p hp) (rightden p hp)),
    gcd_primeBlock A.T A.primesT _ _ _ (fun p hp => (recD p hp).2.2.2.2)] at d
  refine ⟨?_,d⟩
  have H := positive_center_gcd A.S A.primesS k A.kpos a b (fun p hp => cross p (Finset.mem_filter.mp hp).1)
  change _ ∧ _ * primeSubsetProduct (A.minus a)*primeSubsetProduct (B.minus b) = A.N at H
  rw [n,mul_assoc,mul_assoc,← mul_assoc _ (primeSubsetProduct (A.minus a)),H.2]
  rfl

theorem edge_offset_bracket (G : ExactRationalGCDGraph R) {k : ℕ → ℤ} {j : ℕ → Fin 3}
    (nonzero : ∀ p∈G.residual,k p≠0) {x a b : ℝ} (ha : a∈G.U) (hb : b∈G.W) (e : R a b)
    (ra : rationalVertex x a) (rb : rationalVertex x b)
    (cross : ∀ p∈G.residual,valuationCross (k p) (vertexVal p a) (vertexVal p b))
    (recD : G.DenRecord k j a b) {s t : ℕ} (ht : 0<t) (cop : s.Coprime t) (eq : a*t=b*s) :
    let A := G.sideData k j true
    let B := G.sideData k j false
    (t:ℝ)/b * (G.commonNum*G.commonDen k j:ℝ) * A.N =
       (A.dminus:ℝ)*B.dminus*(offsetSize A a:ℝ)*offsetSize B b := by
  intro A B
  obtain ⟨num,den⟩ := G.edge_gcd_identities nonzero ha hb e ra rb cross recD
  obtain ⟨fa,fb⟩ := G.edge_fits ha hb cross recD
  have bracket := reduced_vertex_bracket ra rb ht cop eq
  have nd : (0:ℝ) < ↑((vertexNum a).gcd (vertexNum b)) := Nat.cast_pos.mpr
    (Nat.gcd_pos_of_pos_left _ (zz07 ra).1)
  have dd : (0:ℝ) < ↑(G.commonDen k j) := Nat.cast_pos.mpr (G.zz2a k j).2.1
  rw [den] at bracket
  have br := (div_eq_iff (by positivity : (↑((vertexNum a).gcd (vertexNum b)):ℝ)*G.commonDen k j ≠ 0)).mp bracket.symm
  have n : (↑((vertexNum a).gcd (vertexNum b)):ℝ)*primeSubsetProduct (A.minus a)*primeSubsetProduct (B.minus b)=
      G.commonNum*(A.N:ℝ) := by exact_mod_cast num
  have dA : (vertexDen a:ℝ)=(A.dminus:ℝ)*A.denRest a := by exact_mod_cast (A.den_factors fa).1
  have dB : (vertexDen b:ℝ)=(B.dminus:ℝ)*B.denRest b := by exact_mod_cast (B.den_factors fb).1
  rw [dA,dB] at br
  dsimp only [offsetSize]; push_cast
  linear_combination -(t/b)*(G.commonDen k j:ℝ)*n -
    (primeSubsetProduct (A.minus a):ℝ)*(primeSubsetProduct (B.minus b):ℝ)*br

end ExactRationalGCDGraph
end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem outside_exponents (A : VertexPrimeData) {x v : ℝ} (rv : rationalVertex x v)
    (fit : A.Fits v) {p : ℕ} (hp : p∉A.P) (ht : p∉A.T) (hs : p∉A.S) :
    (vertexNum v).factorization p = (A.numRest v).factorization p ∧
      (vertexDen v).factorization p = (A.denRest v).factorization p := by
  have ⟨e,nt,_⟩ := A.num_factors (zz07 rv).1 fit
  obtain ⟨d,qt,_⟩ := A.den_factors fit
  have ep := congrArg (fun n : ℕ => n.factorization p) e
  have dp := congrArg (fun n : ℕ => n.factorization p) d
  change (vertexNum v).factorization p = (A.dplus*A.part v*A.numRest v).factorization p at ep
  change (vertexDen v).factorization p = (A.dminus*A.denRest v).factorization p at dp
  have ap := zz03 _ A.primesP (fun p => (A.f p).toNat)
  have bp := zz03 _ A.primesS (vertexNum v).factorization
  simp only [VertexPrimeData.dplus,VertexPrimeData.part,Nat.factorization_mul (mul_pos ap bp).ne' nt.ne',
    Nat.factorization_mul ap.ne' bp.ne',Finsupp.add_apply,zz02 _ A.primesP,
    zz02 _ A.primesS,if_neg hp,if_neg hs,zero_add] at ep
  rw [Nat.factorization_mul A.positive.2.1.ne' qt.ne',Finsupp.add_apply] at dp
  simp only [VertexPrimeData.dminus,Nat.factorization_mul (zz03 _ A.primesP _).ne' (zz03 _ A.primesT _).ne',
    Finsupp.add_apply,zz02 _ A.primesP,zz02 _ A.primesT,if_neg hp,if_neg ht,zero_add] at dp
  exact ⟨ep,dp⟩

private theorem pay_vertex_edge {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    (k : ℕ → ℤ) (j : ℕ → Fin 3) (N : ℕ) {x a b z D : ℝ} (hz : 1 ≤ z)
    (ha : a∈G.U) (hb : b∈G.W) (ra : rationalVertex x a) (rb : rationalVertex x b)
    (fitA : (G.sideData k j true).Fits a) (fitB : (G.sideData k j false).Fits b)
    (tail : (∑ p ∈ G.residual.filter (fun p : ℕ => z<(p:ℝ) ∧ vertexVal p a≠vertexVal p b),1/(p:ℝ)) ≤ D/z)
    {s t : ℕ} (hs : 0<s) (ht : 0<t) (cop : s.Coprime t) (eq : a*t=b*s) (high : 1<primeTail s t z) :
    let A := G.sideData k j true
    let B := G.sideData k j false
    Real.exp (4*z) ≤ Real.exp (4*((N:ℝ)+1+D))*G.bonus N (Real.exp 4)*
      (tailWeight z (A.numRest a)*tailWeight z (A.denRest a))*
      (tailWeight z (B.numRest b)*tailWeight z (B.denRest b)) := by
  intro A B
  let J := G.P.filter (fun p => N<p ∧ G.f p≠G.g p)
  let F := G.residual.filter (fun p => vertexVal p a≠vertexVal p b)
  have bonus : G.bonus N (Real.exp 4)=(Real.exp 4)^J.card := by
    simp only [ExactRationalGCDGraph.bonus,J,← Finset.prod_filter,Finset.prod_const]
  rw [bonus]
  apply pay_prime_tail (by linarith) N J F s t _ _ _ _ high
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have diff := (prime_of_vertex_ratio ra rb hs ht cop eq pp).mp hp
    by_contra! fail
    simp only [Finset.mem_union,not_or,Finset.mem_range,not_lt] at fail
    rcases fail with ⟨⟨⟨⟨⟨⟨low,nJ⟩,nF⟩,na⟩,qa⟩,nb⟩,qb⟩
    have nP : p∉G.P := fun h => nJ (Finset.mem_filter.mpr ⟨h,by omega,by
      simpa only [← (G.levels p h).1 a ha,← (G.levels p h).2 b hb] using diff⟩)
    have nR : p∉G.residual := fun h => nF (Finset.mem_filter.mpr ⟨h,diff⟩)
    have nT : p∉A.T := fun h => nR (Finset.mem_filter.mp h).1
    have nS : p∉A.S := fun h => nR (Finset.mem_filter.mp h).1
    have zero {n : ℕ} (h:p∉n.primeFactors) : n.factorization p=0 :=
      Finsupp.notMem_support_iff.mp (by simpa using h)
    have e1 := outside_exponents A ra fitA nP nT nS
    have e2 := outside_exponents B rb fitB nP nT nS
    obtain ⟨x1,y1⟩ := zz0f a pp
    obtain ⟨x2,y2⟩ := zz0f b pp
    simp only [zero na,zero qa,zero nb,zero qb] at e1 e2
    omega
  · simpa only [primeReciprocalTail,F,Finset.filter_filter,and_comm] using tail

private theorem scalar_edge_estimate {C K H J F E q α β δ ε n g Y X y l z b L W : ℝ}
    (cpos : 0<C) (bpos : 0<b) (apos : 0<α) (bep : 0<β) (dp : 0<δ) (ep : 0<ε) (np : 0<n)
    (jp : 0<J) (fp : 0<F) (hp : 0≤H) (kp : 0≤K) (lp : 0≤l) (right : 0≤W)
    (initial : C*b*q ≤ (Real.exp 3*J^2)*((3/2)*E*F))
    (charge : Real.exp (4*z)*E ≤ H*b*L*W)
    (vl : L*(α*n*J) ≤ K*δ*X^2*l) (vw : W*(β*n*J) ≤ K*ε*Y^2*l)
    (factor : F*g^2=α*β*δ*ε) (size : X*Y*δ*ε=4*y*g*n) :
    q ≤ (24*Real.exp 3*H*K^2/C)*(y*l)^2*Real.exp (-4*z) := by
  have w := mul_le_mul vl vw (mul_nonneg right (by positivity)) (by positivity)
  have i := mul_le_mul_of_nonneg_left initial (Real.exp_pos (4*z)).le
  have e := mul_le_mul_of_nonneg_left charge (show 0≤(3/2:ℝ)*Real.exp 3*J^2*F by positivity)
  have wbound : L*W*(J^2*F) ≤ 16*K^2*(y*l)^2 := by
    apply le_of_mul_le_mul_right (a := (α*β*δ*ε)*n^2) _ (by positivity)
    have ww := mul_le_mul_of_nonneg_right w (show 0≤δ*ε*F by positivity)
    have si := congrArg (fun x : ℝ => x^2) size
    nlinarith only [ww,congrArg (fun u => K^2*l^2*F*u) si,
      congrArg (fun u => 16*K^2*l^2*y^2*n^2*u) factor]
  have final : C*b*q*Real.exp (4*z) ≤ 24*Real.exp 3*H*K^2*b*(y*l)^2 := by
    nlinarith only [i,e,mul_le_mul_of_nonneg_left wbound (show 0≤(3/2)*Real.exp 3*H*b by positivity)]
  calc
    _ = (C*b*q*Real.exp (4*z))/(C*b*Real.exp (4*z)) := by field_simp
    _ ≤ (24*Real.exp 3*H*K^2*b*(y*l)^2)/(C*b*Real.exp (4*z)) :=
      div_le_div_of_nonneg_right final (by positivity)
    _ = _ := by rw [show -4*z= -(4*z) by ring,Real.exp_neg]; field_simp

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

private theorem terminal_cubic_bound {R : ℝ → ℝ → Prop} (G : ExactRationalGCDGraph R)
    {N : ℕ} (large : ∀ p∈G.residual, 2<p) {C D q x y z K : ℝ}
    (cp : 0<C) (hK : 0≤K) (hx : 3≤x) (hy : 1≤y) (hz : 1≤z)
    (vc : ∀ (A : VertexPrimeData) (V : Finset ℝ) (x Y z : ℝ) (J : ℕ),
      3≤x → 1≤Y → 1≤z → 0<J → Disjoint J.primeFactors A.S → primitiveNumerators V →
      (∀ a∈V,rationalVertex x a ∧ A.Fits a ∧ J ∣ vertexDen a ∧ (primeSubsetProduct (A.minus a):ℝ)*A.denRest a ≤ Y) →
      (∑ a∈V,1/a*tailWeight z (A.numRest a)*tailWeight z (A.denRest a))*(A.dplus*A.N*modulusRatio J:ℝ) ≤
        K*(A.dminus:ℝ)*Y^2*Real.log x)
    (q0 : C*G.bonus N (Real.exp 4)*q ≤ G.quality 3) (hm : thetaMaximal 3 R G.U G.W)
    (k : ℕ → ℤ) (hk : ∀ p∈G.residual,k p≠0)
    (struct : ∀ a∈G.U, ∀ b∈G.W, R a b → (∀ p∈G.residual,valuationCross (k p) (vertexVal p a) (vertexVal p b)) ∧
      (∑ p ∈ G.residual.filter (fun p : ℕ => z<(p:ℝ) ∧ vertexVal p a≠vertexVal p b),1/(p:ℝ)) ≤ D/z)
    (ratU : ∀ a∈G.U,rationalVertex x a) (ratW : ∀ b∈G.W,rationalVertex x b)
    (primU : primitiveNumerators G.U) (primW : primitiveNumerators G.W)
    (edge : ∀ a∈G.U, ∀ b∈G.W, R a b → ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ a*t=b*s ∧
      y<t/b ∧ (t:ℝ)/b≤2*y ∧ 1<primeTail s t z) :
    q ≤ (24*Real.exp 3*Real.exp (4*((N:ℝ)+1+D))*K^2/C)*(y*Real.log x)^2*Real.exp (-4*z) := by
  obtain ⟨V,hV,W,hW,j,ep,maximal,_,record,quality⟩ := clear_negative_centers G hm k large
    (fun a ha b hb e => (struct a ha b hb e).1)
  let A := G.sideData k j true
  let B := G.sideData k j false
  let J := G.centralJ k j
  let F := G.newFactor k j
  let M := G.bonus N (Real.exp 4)
  let H := Real.exp (4*((N:ℝ)+1+D))
  let g := (G.commonNum:ℝ)*G.commonDen k j
  let f := fun v => (ExactRationalGCDGraph.offsetSize A v:ℝ)
  let h := fun v => (ExactRationalGCDGraph.offsetSize B v:ℝ)
  let wA := fun a => tailWeight z (A.numRest a)*tailWeight z (A.denRest a)
  let wB := fun b => tailWeight z (B.numRest b)*tailWeight z (B.denRest b)
  let Z := y*g*A.N/((A.dminus:ℝ)*B.dminus)
  have hpA := A.positive
  have hpB := B.positive
  have pp := G.zz2a k j
  have gp : 0<g := mul_pos (Nat.cast_pos.mpr pp.1) (Nat.cast_pos.mpr pp.2.1)
  have mpos : 0<M := G.bonus_pos N (Real.exp_pos _)
  have jp : 0<J := pp.2.2
  have total : 0 < (A.dminus:ℝ)*B.dminus := by positivity [hpA.2.1,hpB.2.1]
  have zp : 0<Z := by dsimp [Z]; positivity [hpA.2.2,hy]
  have fp : 0<F := mul_pos G.factor_pos (Finset.prod_pos fun p hp => by
    have ppos := (zz0a (Finset.mem_filter.mp hp).1).pos
    split <;> positivity)
  have info a (ha:a∈V) b (hb:b∈W) (e:R a b) :
      A.Fits a ∧ B.Fits b ∧ 1≤f a ∧ 1≤h b ∧ Z<f a*h b ∧ f a*h b≤2*Z ∧
      Real.exp (4*z) ≤ H*M*wA a*wB b := by
    obtain ⟨cr,tail⟩ := struct a (hV ha) b (hW hb) e
    have recD : G.DenRecord k j a b := record a ha b hb e
    obtain ⟨fa,fb⟩ := G.edge_fits (hV ha) (hW hb) cr recD
    obtain ⟨s,t,sp,tp,cp,eq,bl,bu,exceptional⟩ := edge a (hV ha) b (hW hb) e
    have ra := ratU a (hV ha)
    have rb := ratW b (hW hb)
    have bracket := G.edge_offset_bracket hk (hV ha) (hW hb) e ra rb cr recD tp cp eq
    change (t:ℝ)/b*g*A.N = (A.dminus:ℝ)*B.dminus*f a*h b at bracket
    have offset {L : VertexPrimeData} {v} (fit : L.Fits v) : 0 < ExactRationalGCDGraph.offsetSize L v :=
      Nat.mul_pos (L.den_factors fit).2.1 (zz04 L.primesS (Finset.filter_subset ..))
    have factor : 0<g*(A.N:ℝ) := by positivity [hpA.2.2]
    have oneA : (1:ℝ) ≤ (ExactRationalGCDGraph.offsetSize A a:ℝ) := by exact_mod_cast (show 1 ≤ ExactRationalGCDGraph.offsetSize A a from offset fa)
    have oneB : (1:ℝ) ≤ (ExactRationalGCDGraph.offsetSize B b:ℝ) := by exact_mod_cast (show 1 ≤ ExactRationalGCDGraph.offsetSize B b from offset fb)
    refine ⟨fa,fb,oneA,oneB,?_,?_,
      pay_vertex_edge G k j N hz (hV ha) (hW hb) ra rb fa fb tail sp tp cp eq exceptional⟩
    · apply (div_lt_iff₀ total).mpr
      linarith only [bracket,mul_lt_mul_of_pos_right bl factor]
    · dsimp only [Z]
      rw [← mul_div_assoc,le_div_iff₀ total]
      linarith only [bracket,mul_le_mul_of_nonneg_right bu factor.le]
  obtain ⟨b₀,hb₀,U,u,T,t,root,meet,cube⟩ := cubic_common_neighbor (fun a ha => G.posU a (hV ha))
    (fun b hb => G.posW b (hW hb)) ep maximal
  obtain ⟨vpos,wpos⟩ := zz01 (fun a ha => G.posU a (hV ha)) (fun b hb => G.posW b (hW hb)) ep
  have baseQ : 0 < gcdQuality 3 (inducedEdgeMass R V W) (reciprocalMass V) (reciprocalMass W) 1 :=
    mul_pos (div_pos (Real.rpow_pos_of_pos ep _) (Real.rpow_pos_of_pos (mul_pos vpos wpos) _)) zero_lt_one
  have rootU : U.Nonempty := by
    by_contra! H0
    have ez : inducedEdgeMass R U T=0 := by simp [H0,inducedEdgeMass]
    rw [ez,mul_zero] at cube
    exact baseQ.not_ge cube
  obtain ⟨a₀,ha₀⟩ := rootU
  have rootInfo a (ha:a∈U) := info a (u ha) b₀ hb₀ (root a ha)
  have bh1 := (rootInfo a₀ ha₀).2.2.2.1
  have bhp : 0 < h b₀ := by linarith
  let X := 2*Z/h b₀
  let Y := 2*h b₀
  have ax a (ha:a∈U) : f a ≤ X := (le_div_iff₀ bhp).mpr (rootInfo a ha).2.2.2.2.2.1
  have X1 : 1≤X := (rootInfo a₀ ha₀).2.2.1.trans (ax a₀ ha₀)
  have Y1 : 1≤Y := by dsimp [Y]; linarith
  have by' b (hb:b∈T) : B.Fits b ∧ h b ≤ Y := by
    obtain ⟨a,ha,e⟩ := meet b hb
    have I := info a (u ha) b (t hb) e
    have I' := (rootInfo a ha).2.2.2.2.1
    refine ⟨I.2.1,?_⟩
    dsimp only [Y]
    apply le_of_mul_le_mul_left (a := f a) _ (by linarith only [I.2.2.1])
    linarith only [I',I.2.2.2.2.2.1]
  let L := ∑ a∈U,1/a*tailWeight z (A.numRest a)*tailWeight z (A.denRest a)
  let W' := ∑ b∈T,1/b*tailWeight z (B.numRest b)*tailWeight z (B.denRest b)
  have restrict {U V : Finset ℝ} (hh:U⊆V) (pp:primitiveNumerators V) : primitiveNumerators U :=
    fun m n q hq hm hn h1 h2 => pp m n q hq hm hn (hh h1) (hh h2)
  have ctx {V : Finset ℝ} (S : VertexPrimeData) (Y : ℝ) (sub : ∀ v∈V,rationalVertex x v)
      (jden : J ∣ S.dminus) (h : ∀ v∈V,S.Fits v ∧ (ExactRationalGCDGraph.offsetSize S v:ℝ)≤Y) v (hv:v∈V) :
      rationalVertex x v ∧ S.Fits v ∧ J∣vertexDen v ∧ (primeSubsetProduct (S.minus v):ℝ)*S.denRest v≤Y := by
    obtain ⟨fit,cap⟩ := h v hv
    exact ⟨sub v hv,fit,jden.trans ⟨_,(S.den_factors fit).1⟩,
      by simpa only [ExactRationalGCDGraph.offsetSize,Nat.cast_mul,mul_comm] using cap⟩
  have left := vc A U x X z J hx X1 hz jp (G.centralJ_aux k j true).2 (restrict (u.trans hV) primU)
    (ctx A X (fun a ha => ratU a (hV (u ha))) (G.centralJ_aux k j true).1 (fun a ha => ⟨(rootInfo a ha).1,ax a ha⟩))
  have right := vc B T x Y z J hx Y1 hz jp (G.centralJ_aux k j false).2 (restrict (t.trans hW) primW)
    (ctx B Y (fun b hb => ratW b (hW (t hb))) (G.centralJ_aux k j false).1 by')
  have Wnon : 0≤W' := Finset.sum_nonneg fun b hb => by
    positivity [G.posW b (hW (t hb)),zz05 hz (B.numRest b),zz05 hz (B.denRest b)]
  have charge : Real.exp (4*z)*inducedEdgeMass R U T ≤ H*M*L*W' := by
    dsimp only [inducedEdgeMass,L,W']
    simp only [Finset.mul_sum,Finset.sum_mul,mul_ite,mul_zero]
    rw [Finset.sum_comm (s := T) (t := U)]
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    have ap := G.posU a (hV (u ha))
    have bp := G.posW b (hW (t hb))
    split_ifs with e
    · have pay := (info a (u ha) b (t hb) e).2.2.2.2.2.2
      simpa only [wA,wB,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_right pay (show 0≤1/a*(1/b) by positivity)
    · have hh : 0 ≤ H := (Real.exp_pos _).le
      positivity [zz05 hz (A.numRest a),zz05 hz (A.denRest a),
        zz05 hz (B.numRest b),zz05 hz (B.denRest b)]
  have qsum : C*M*q ≤ (Real.exp 3*(modulusRatio J)^2)*((3/2)*inducedEdgeMass R U T*F) := by
    apply (q0.trans quality).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have H := mul_le_mul_of_nonneg_right cube fp.le
    simpa only [F,ExactRationalGCDGraph.newFactor,gcdQuality,mul_one] using H
  have size : X*Y*(A.dminus:ℝ)*B.dminus=4*y*g*A.N := by
    dsimp only [X,Y,Z]
    field_simp [bhp.ne',(Nat.cast_ne_zero.mpr hpA.2.1.ne' : (A.dminus:ℝ)≠0),(Nat.cast_ne_zero.mpr hpB.2.1.ne' : (B.dminus:ℝ)≠0)]
    ring
  exact scalar_edge_estimate cp mpos (Nat.cast_pos.mpr hpA.1) (Nat.cast_pos.mpr hpB.1) (Nat.cast_pos.mpr hpA.2.1)
    (Nat.cast_pos.mpr hpB.2.1) (Nat.cast_pos.mpr hpA.2.2) (zz06 J) fp (Real.exp_pos _).le hK
    (Real.log_nonneg (by linarith)) Wnon
    qsum charge left right (G.factor_identity k j) size

end
end OMA.KLL

namespace OMA.KLL
open scoped BigOperators Classical
noncomputable section

theorem rationalThirdWeightEstimate : RationalThirdWeightEstimate := by
  obtain ⟨K,hK,vc⟩ := VertexPrimeData.vertex_weight_bound
  obtain ⟨N,N2,C,D,cp,_,prep⟩ := prepared_structured_graph (Real.exp_pos 4)
  let B := 24*Real.exp 3*Real.exp (4*((N:ℝ)+1+D))*K^2/C
  have bn : 0≤B := by dsimp [B]; positivity
  refine ⟨B,bn,?_⟩
  intro x y z hx hy hz U W ru rw pu pw R edge
  have hu a (h:a∈U) := zero_lt_one.trans_le (ru a h).1
  have hw b (h:b∈W) := zero_lt_one.trans_le (rw b h).1
  have E := zz08 R hu hw
  rcases eq_or_lt_of_le E with zero|ep
  · rw [← zero,zero_pow (by decide : 3≠0)]
    positivity
  obtain ⟨R',G,k,v,w,sub,maximal,large,regular,q⟩ := prep hu hw ep z hz
  have bound := terminal_cubic_bound G (N := N) (fun p hp => N2.trans_lt (large p hp).1)
    cp hK hx hy hz vc q maximal k (fun p hp => (large p hp).2) regular
    (fun a ha => ru a (v ha)) (fun b hb => rw b (w hb))
    (fun m n q hq hm hn ha hb => pu m n q hq hm hn (v ha) (v hb))
    (fun m n q hq hm hn ha hb => pw m n q hq hm hn (w ha) (w hb))
    (fun a ha b hb e => edge a (v ha) b (w hb) (sub a b e))
  obtain ⟨up,wp⟩ := zz01 hu hw ep
  simp only [gcdQuality,show (3:ℝ)-1=2 by norm_num,Real.rpow_ofNat,mul_one] at bound
  exact (div_le_iff₀ (sq_pos_of_pos (mul_pos up wp))).mp bound

end
end OMA.KLL

theorem OMA.solution : type_of% @Erdos143.erdos_143.parts.i :=
  OMA.zz0x OMA.KLL.rationalThirdWeightEstimate
