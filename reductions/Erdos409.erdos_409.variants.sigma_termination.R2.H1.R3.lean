import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H1.R3 of step Erdos409.erdos_409.variants.sigma_termination.R2.H1
-- Credit: @SeokhunEom

/-!
Two conditional bounds imply the trapped orbit claim. One is on weighted
prime visits. The other counts occupied time blocks at a given height.

For each term x put p = minFac x and g = x/p - p with natural subtraction.
Call an index wide if g^496 > x^149. The main unconditional estimate is

  N ≤ 9600008 (1 + number of occupied blocks before N) R^191990

where R = ⌊x(N)^(1/991984)⌋. A block is occupied when at least one
index in it is wide. The blocks are given by ⌊i/d⌋ for any integer d
in [1, 2400002 R^191990]. This holds for all sufficiently large N along a strictly increasing composite orbit
(see packed_frequency). Here is the argument for the bound on runs.

* A sufficiently large run with no wide indices consists of balanced
  semiprimes. After two steps these products are 23 modulo 24. Put
  k = ⌊√x⌋ at that point, and X = ⌊k^(1/495992)⌋. The centers of the
  prime pairs are k+i+e(i). Their half-gaps h(i) satisfy
    h(i)^2 + w(i) = 2(k+i)e(i) + e(i)^2,
    w(i+1) + 1 = w(i) + 2e(i),   w(i) = x(i) - (k+i)^2.
  The assumption bounds the increments by ⌊X^100000/100⌋.
* A fourth derivative estimate with two Weyl differencings and a
  trigonometric majorant restricts the possible offsets. For large
  offsets the ordered pair of two successive offsets determines their
  position. A common-neighbor bound for clustered starting values
  yields a further saving over counting all pairs. It uses small integer
  coefficients satisfying six moment equations, polynomial interpolation and
  the sign of a divided difference. Small offsets use a time partition.
* The centers are multiples of 12, so we can sample a pair of distinct
  offsets both at least 3 in each 12-term block. The pair count then forces
  too many large increments for a run of length 2400000 X^191990.

For p^62 ≤ x^19 the integer ⌊124 x^(19/62)⌋ increases by at least one
at the next step. For the remaining wide splits with x ≤ Y^62, H2 bounds
the number of occupied blocks of length Y^11 by B Y^19. This follows
from the same bound on individual indices (count_to_packing). Take
Y = 2⌊x(N)^(1/62)⌋. For large N this length fits within the window in
packed_frequency, so x(N) grows at least like N^(61503008/30751076).

The least prime divisors p satisfy ∑ 1/p ≤ 2 in every dyadic band
2^k ≤ x < 2^(k+1), independently of H2. Except at the last index
in the band we can charge 2^k/p to the next increment. On each wide
row retain just prime divisors q ≤ p·ω(x)·u(k), where ω counts distinct
prime factors. The omitted terms 1/(q-1) total at most 1/(p·u(k)).
Summing over bands costs at most twice the sum of the reciprocals
of u(k). On each narrow row all prime divisors q satisfy x ≤ 100 q²,
so the growth exponent above 2 makes the entire narrow cost finite.

The factors above N contribute at most log x(N)/log N in total over
the first N steps. Consequently the logarithmic weights retained in
H1 must sum to at least (61503008/30751076) log N minus a constant.
H1 requires unbounded deficits from that exact coefficient.

The exponential sum lemmas use results of @carterleffen as credited below.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R3

open Finset
open scoped ArithmeticFunction.sigma

/-- On wide splits, the logarithmic deficit is unbounded for some summable
choice of reciprocal cutoffs. The choice u(k)=(k+1)^2 is an example. -/
def H1 : Prop := ∀ n : ℕ, n%3=2 ∨ n%4=3 →
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  ∃ u : ℕ → ℕ, (∀ k, 0<u k) ∧ Summable (fun k => (u k:ℝ)⁻¹) ∧
  let b := fun i => if (x i)^149 < ((x i/(x i).minFac-(x i).minFac)^248)^2 then
    (x i).minFac*(x i).primeFactors.card*u (Nat.log 2 (x i)) else 0
  ∀ T : ℕ, ∃ N ≥ T,
    (T:ℝ)+(∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p≤b i).card:ℝ) *
      Real.log (1+((p:ℝ)-1)⁻¹)) <
        (61503008/30751076)*Real.log N

/-- Count blocks containing wide gaps with a large least prime at each height scale. -/
def H2 : Prop := ∀ n : ℕ, n%3=2 ∨ n%4=3 →
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  ∃ B : ℕ, ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
    (x i)^149 < ((x i/(x i).minFac-(x i).minFac)^248)^2).image (fun i => i/Y^11)).card≤B*Y^19

section
open Real Complex

-- Credit: @carterleffen. Adapted the discrete estimates for this argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a304916.R2.H2.lean#L31-L534 (via LTS Wiki)

lemma e_norm {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    (x : ℝ) : ‖e x‖ = 1 := by
  simpa [hchar] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma e_add {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [hchar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  simp only [hchar, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma e_sub {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add hchar, e_neg hchar]

lemma cotPi_add_one {cotPi : ℝ → ℝ} (hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
    (x : ℝ) : cotPi (x + 1) = cotPi x := by
  simp only [hcot, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

lemma cotPi_add_int {cotPi : ℝ → ℝ} (hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
    (x : ℝ) (k : ℤ) : cotPi (x + (k : ℝ)) = cotPi x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, cotPi_add_one hcot]
    simpa using ih
  | pred n ih =>
    have h1 : cotPi (x - (n : ℝ) - 1 + 1) = cotPi (x - (n : ℝ) - 1) := cotPi_add_one hcot _
    have h2 : x - (n : ℝ) - 1 + 1 = x - (n : ℝ) := by ring
    rw [h2] at h1
    push_cast
    rw [show x + (-(n : ℝ) - 1) = x - (n : ℝ) - 1 by ring, ← h1]
    simpa [sub_eq_add_neg] using ih

lemma sin_pi_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
    (by nlinarith [Real.pi_pos])

lemma sin_pi_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [hpi]
  linarith

lemma cotPi_antitone {cotPi : ℝ → ℝ} (hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
    {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    cotPi y ≤ cotPi x := by
  have hsx : 0 < Real.sin (Real.pi * x) := sin_pi_pos hx0 (lt_of_le_of_lt hxy hy1)
  have hsy : 0 < Real.sin (Real.pi * y) := sin_pi_pos (lt_of_lt_of_le hx0 hxy) hy1
  rw [hcot, hcot, div_le_div_iff₀ hsy hsx]
  have hsub : Real.sin (Real.pi * (y - x)) =
      Real.sin (Real.pi * y) * Real.cos (Real.pi * x) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) := by
    rw [mul_sub, Real.sin_sub]
  have hnn : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hxy))
      (by nlinarith [Real.pi_pos])
  linarith

lemma cotPi_one_sub {cotPi : ℝ → ℝ} (hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
    (x : ℝ) : cotPi (1 - x) = -cotPi x := by
  simp only [hcot, mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

lemma abs_cotPi_le {cotPi : ℝ → ℝ} (hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
    {x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hxlo : δ ≤ x) (hxhi : x ≤ 1 - δ) : |cotPi x| ≤ 1 / (2 * δ) := by
  have hlo : -cotPi δ ≤ cotPi x := by
    rw [← cotPi_one_sub hcot]
    exact cotPi_antitone hcot (lt_of_lt_of_le hδ0 hxlo) hxhi (by linarith)
  have hhi : cotPi x ≤ cotPi δ :=
    cotPi_antitone hcot hδ0 hxlo (by linarith)
  have hsin : 2 * δ ≤ Real.sin (Real.pi * δ) := sin_pi_ge_two_mul hδ0.le hδ1
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := by linarith
  have hbound : cotPi δ ≤ 1 / (2 * δ) := by
    rw [hcot, div_le_div_iff₀ hsin_pos (by positivity)]
    nlinarith [Real.cos_le_one (Real.pi * δ)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma e_add_one_eq_neg_I_cotPi {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {cotPi : ℝ → ℝ} (hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
    {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    e θ + 1 = -(Complex.I * ((cotPi θ : ℝ) : ℂ)) * (e θ - 1) := by
  have h2 : e θ = Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    simp only [hchar]
    congr 1
    push_cast
    ring
  set z := Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)
  set w := Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I))
  have hzw : z * w = 1 := by
    simp only [z, w, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hz_add : z + w = 2 * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    have hz : z = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi * θ)
    have hw : w = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have hz_sub : z - w = 2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    have hz : z = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi * θ)
    have hw : w = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have he1 : e θ + 1 = z * (z + w) := by rw [h2, mul_add, hzw]
  have he2 : e θ - 1 = z * (z - w) := by rw [h2, mul_sub, hzw]
  rw [he1, he2, hz_add, hz_sub, hcot, Complex.ofReal_div]
  have hsinC : ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hsinC]
  ring_nf
  simp [Complex.I_sq]

lemma e_pair_eq_cotPi {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {cotPi : ℝ → ℝ} (hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
    {u : ℕ → ℝ} {n : ℕ}
    (hsin : Real.sin (Real.pi * (u (n + 1) - u n)) ≠ 0) :
    e (u (n + 1)) + e (u n) =
      -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) * (e (u (n + 1)) - e (u n)) := by
  have hstep : e (u (n + 1)) = e (u (n + 1) - u n) * e (u n) := by
    rw [← e_add hchar, sub_add_cancel]
  rw [hstep]
  calc
    e (u (n + 1) - u n) * e (u n) + e (u n)
        = (e (u (n + 1) - u n) + 1) * e (u n) := by ring
    _ = -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) *
          (e (u (n + 1) - u n) - 1) * e (u n) := by rw [e_add_one_eq_neg_I_cotPi hchar hcot hsin]
    _ = -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) *
          (e (u (n + 1) - u n) * e (u n) - e (u n)) := by ring

-- ### Section 2: Summation by parts and Kusmin-Landau inequality

lemma abel_sum_diff (c : ℕ → ℝ) (f : ℕ → ℂ) {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Ico a b, (c n : ℂ) * (f (n + 1) - f n) =
      (c (b - 1) : ℂ) * f b - (c a : ℂ) * f a -
        ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * f (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    have h1 : a + (k + 1) + 1 - 1 = a + k + 1 := by omega
    have h2 : a + k + 1 - 1 = a + k := by omega
    rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k + 1), ih (by omega),
      show a + k + 1 + 1 - 1 = a + k + 1 by omega, h2,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k)]
    push_cast
    ring

lemma sum_Ico_sub_telescope (c : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (c n - c (n + 1)) = c a - c b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k), ih (by omega)]
    ring

open Real Complex

-- Credit: @carterleffen. Adapted the discrete estimates for this argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a304916.R2.H2.lean#L31-L534 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a304916.R2.H2.lean#L207-L322 (via LTS Wiki)
set_option maxHeartbeats 3500000 in
lemma kusmin_landau {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {u : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {k : ℤ}
    (hrange : ∀ n ∈ Ico a b, (k : ℝ) + δ ≤ u (n + 1) - u n ∧ u (n + 1) - u n ≤ (k : ℝ) + 1 - δ)
    (hmono : ∀ n ∈ Ico a (b - 1), u (n + 1) - u n ≤ u (n + 2) - u (n + 1)) :
    ‖∑ n ∈ Icc a b, e (u n)‖ ≤ 1 + 1 / δ := by
  let cotPi := fun x : ℝ => Real.cos (Real.pi * x) / Real.sin (Real.pi * x)
  have hcot : ∀ x, cotPi x = Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := fun _ => rfl
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [e_norm hchar]
    positivity
  · let c : ℕ → ℝ := fun n => cotPi (u (n + 1) - u n)
    have hshift : ∀ n ∈ Ico a b, δ ≤ (u (n + 1) - u n) - (k : ℝ) ∧
        (u (n + 1) - u n) - (k : ℝ) ≤ 1 - δ := by
      intro n hn
      have h := hrange n hn
      constructor <;> linarith
    have hc_eq : ∀ n ∈ Ico a b, c n = cotPi ((u (n + 1) - u n) - (k : ℝ)) := by
      intro n _
      dsimp only [c]
      rw [← cotPi_add_int hcot ((u (n + 1) - u n) - (k : ℝ)) k, sub_add_cancel]
    have hsin : ∀ n ∈ Ico a b, Real.sin (Real.pi * (u (n + 1) - u n)) ≠ 0 := by
      intro n hn
      have hsh := hshift n hn
      have hpos : 0 < Real.sin (Real.pi * ((u (n + 1) - u n) - (k : ℝ))) :=
        sin_pi_pos (by linarith) (by linarith)
      intro hz
      have hper : Real.sin (Real.pi * ((u (n + 1) - u n) - (k : ℝ))) = 0 := by
        have hrew : Real.pi * ((u (n + 1) - u n) - (k : ℝ)) =
            Real.pi * (u (n + 1) - u n) + (-k : ℤ) * Real.pi := by push_cast; ring
        rw [hrew, Real.sin_add_int_mul_pi, hz]
        simp
      linarith
    have hc_bound : ∀ n ∈ Ico a b, |c n| ≤ 1 / (2 * δ) := by
      intro n hn
      rw [hc_eq n hn]
      exact abs_cotPi_le hcot hδ0 hδ1 (hshift n hn).1 (hshift n hn).2
    have hc_anti : ∀ n ∈ Ico a (b - 1), c (n + 1) ≤ c n := by
      intro n hn
      have hn1 : n ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      have hn2 : n + 1 ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      rw [hc_eq n hn1, hc_eq (n + 1) hn2]
      have hm := hmono n hn
      exact cotPi_antitone hcot (by linarith [(hshift n hn1).1]) (by linarith)
        (by linarith [(hshift (n + 1) hn2).2])
    have hdouble : (2 : ℂ) * ∑ n ∈ Icc a b, e (u n) =
        e (u a) + e (u b) + ∑ n ∈ Ico a b, (e (u (n + 1)) + e (u n)) := by
      have h1 : ∑ n ∈ Icc a b, e (u n) = (∑ n ∈ Ico a b, e (u n)) + e (u b) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have h2 : ∑ n ∈ Icc a b, e (u n) = e (u a) + ∑ n ∈ Ico a b, e (u (n + 1)) := by
        have hI : Icc a b = insert a (Ioc a b) := by
          ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
        rw [hI, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Ioc, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Ioc] at hx₁ hx₂; omega
        · intro y hy
          refine ⟨y + 1, ?_, by omega⟩
          simp only [mem_Ico, mem_Ioc] at hy ⊢; omega
        · intro x hx; simp only [mem_Ioc] at hx; congr 2; omega
      rw [Finset.sum_add_distrib]
      linear_combination h1 + h2
    have hpair : ∑ n ∈ Ico a b, (e (u (n + 1)) + e (u n)) =
        -Complex.I * ∑ n ∈ Ico a b, (c n : ℂ) * (e (u (n + 1)) - e (u n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [e_pair_eq_cotPi hchar hcot (hsin n hn)]
      dsimp only [c]
      ring
    rw [hpair, abel_sum_diff c (fun n => e (u n)) hlt] at hdouble
    have hnorm_double : ‖(2 : ℂ) * ∑ n ∈ Icc a b, e (u n)‖ ≤
        1 + 1 + (|c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n|) := by
      rw [hdouble]
      have htr1 := norm_add_le (e (u a) + e (u b))
        (-Complex.I * ((c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
          ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))))
      have htr2 := norm_add_le (e (u a)) (e (u b))
      rw [e_norm hchar, e_norm hchar] at htr2
      have hnormI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
      have hpart : ‖-Complex.I * ((c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
          ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1)))‖ ≤
          |c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| := by
        rw [norm_mul, hnormI, one_mul]
        calc
          ‖(c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
              ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖
              ≤ ‖(c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a)‖ +
                ‖∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖ :=
            norm_sub_le _ _
          _ ≤ (‖(c (b - 1) : ℂ) * e (u b)‖ + ‖(c a : ℂ) * e (u a)‖) +
                ∑ n ∈ Ico a (b - 1), ‖((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖ := by
            gcongr
            · exact norm_sub_le _ _
            · exact norm_sum_le _ _
          _ = |c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, e_norm hchar, mul_one]
      linarith
    have htele : ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| = c a - c (b - 1) := by
      have hcongr : ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| =
          ∑ n ∈ Ico a (b - 1), (c n - c (n + 1)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle := hc_anti n hn
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      rw [hcongr, sum_Ico_sub_telescope c (by omega)]
    have ha_mem : a ∈ Ico a b := by simp [hlt]
    have hb_mem : b - 1 ∈ Ico a b := by simp; omega
    have hca := hc_bound a ha_mem
    have hcb := hc_bound (b - 1) hb_mem
    have hca_le : c a ≤ 1 / (2 * δ) := (abs_le.mp hca).2
    have hcb_ge : -(1 / (2 * δ)) ≤ c (b - 1) := (abs_le.mp hcb).1
    have hnorm2 : ‖(2 : ℂ) * ∑ n ∈ Icc a b, e (u n)‖ = 2 * ‖∑ n ∈ Icc a b, e (u n)‖ := by
      rw [norm_mul]; simp
    have h4 : 4 * (1 / (2 * δ)) = 2 / δ := by ring
    have h2d : 2 * (1 / δ) = 2 / δ := by ring
    linarith

-- ### Section 3: Van der Corput second-difference test and reciprocal phase bound

lemma diff_step_lower {θ : ℕ → ℝ} {a b : ℕ} {lam : ℝ}
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n)
    {x y : ℕ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y < b) :
    ((y - x : ℕ) : ℝ) * lam ≤ θ y - θ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : x + k ∈ Ico a (b - 1) := by simp only [mem_Ico]; omega
    have h1 := hstep (x + k) hk
    have h2 := ih (by omega) (by omega)
    have hsub1 : x + (k + 1) - x = (x + k - x) + 1 := by omega
    rw [hsub1, show x + (k + 1) = x + k + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

lemma card_filter_theta_le {θ : ℕ → ℝ} {a b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n)
    {lo hi : ℝ} (hlo : lo ≤ hi) (s : Finset ℕ) (hs : s ⊆ Ico a b)
    (hval : ∀ n ∈ s, lo ≤ θ n ∧ θ n ≤ hi) :
    (s.card : ℝ) ≤ (hi - lo) / lam + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  · let m := s.min' hne
    let M := s.max' hne
    have hm_mem : m ∈ s := s.min'_mem hne
    have hM_mem : M ∈ s := s.max'_mem hne
    have hm_Ico := mem_Ico.mp (hs hm_mem)
    have hM_Ico := mem_Ico.mp (hs hM_mem)
    have hmM : m ≤ M := s.min'_le M hM_mem
    have hsub : s ⊆ Icc m M := fun n hn =>
      mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
    have hcard : s.card ≤ M - m + 1 := by
      calc s.card ≤ (Icc m M).card := Finset.card_le_card hsub
        _ = M - m + 1 := by rw [Nat.card_Icc]; omega
    have hdiff := diff_step_lower hstep hm_Ico.1 hmM hM_Ico.2
    have hbound : ((M - m : ℕ) : ℝ) * lam ≤ hi - lo := by
      linarith [(hval m hm_mem).1, (hval M hM_mem).2]
    have hdiv : ((M - m : ℕ) : ℝ) ≤ (hi - lo) / lam :=
      (le_div_iff₀ hlam).mpr hbound
    have hcardR : (s.card : ℝ) ≤ ((M - m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith

open Real Complex

-- Credit: @carterleffen. Adapted the discrete estimates for this argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a304916.R2.H2.lean#L31-L534 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a304916.R2.H2.lean#L369-L534 (via LTS Wiki)
set_option maxHeartbeats 3500000 in
lemma vdc_second_diff {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {u : ℕ → ℝ} {a b : ℕ} (hab : a < b) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4)
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ (u (n + 2) - u (n + 1)) - (u (n + 1) - u n)) :
    ‖∑ n ∈ Ico a b, e (u n)‖ ≤
      (((u b - u (b - 1)) - (u (a + 1) - u a)) + 2) * (5 / Real.sqrt lam) := by
  let θ : ℕ → ℝ := fun n => u (n + 1) - u n
  have hθstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n := hstep
  have hθmono : ∀ {x y : ℕ}, a ≤ x → x ≤ y → y < b → θ x ≤ θ y := by
    intro x y hx hxy hy
    have h := diff_step_lower hθstep hx hxy hy
    have hnn : 0 ≤ ((y - x : ℕ) : ℝ) * lam := by positivity
    linarith
  let δ : ℝ := Real.sqrt lam
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hlam0
  have hδ1 : δ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
    exact Real.sqrt_le_sqrt hlam1
  have hδsq : δ * δ = lam := Real.mul_self_sqrt hlam0.le
  have hdivδ : δ / lam = 1 / δ := by
    field_simp [hδ0.ne', hlam0.ne']
    linarith
  let K : Finset ℤ := Finset.Icc ⌊θ a⌋ ⌊θ (b - 1)⌋
  have hmaps : ∀ n ∈ Ico a b, ⌊θ n⌋ ∈ K := by
    intro n hn
    rw [mem_Ico] at hn
    rw [mem_Icc]
    exact ⟨Int.floor_mono (hθmono le_rfl hn.1 (by omega)),
      Int.floor_mono (hθmono (by omega) (by omega) (by omega))⟩
  have hpart : ∑ n ∈ Ico a b, e (u n) =
      ∑ k ∈ K, ∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hper_k : ∀ k ∈ K,
      ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ ≤ 5 / δ := by
    intro k _
    let Sk := (Ico a b).filter (fun n => ⌊θ n⌋ = k)
    let Sleft := Sk.filter (fun n => θ n < (k : ℝ) + δ)
    let Smid := Sk.filter (fun n => (k : ℝ) + δ ≤ θ n ∧ θ n ≤ (k : ℝ) + 1 - δ)
    let Sright := Sk.filter (fun n => (k : ℝ) + 1 - δ < θ n)
    have hsplit : ∑ n ∈ Sk, e (u n) =
        (∑ n ∈ Sleft, e (u n)) + (∑ n ∈ Smid, e (u n)) + (∑ n ∈ Sright, e (u n)) := by
      have hunion : Sk = (Sleft ∪ Smid) ∪ Sright := by
        ext n
        simp only [Sleft, Smid, Sright, mem_union, mem_filter]
        constructor
        · intro hn
          by_cases h1 : θ n < (k : ℝ) + δ
          · exact Or.inl (Or.inl ⟨hn, h1⟩)
          · by_cases h2 : θ n ≤ (k : ℝ) + 1 - δ
            · exact Or.inl (Or.inr ⟨hn, not_lt.mp h1, h2⟩)
            · exact Or.inr ⟨hn, not_le.mp h2⟩
        · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
      have hd1 : Disjoint Sleft Smid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      have hd2 : Disjoint (Sleft ∪ Smid) Sright := by
        rw [Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith⟩
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hleft : ‖∑ n ∈ Sleft, e (u n)‖ ≤ 1 / δ + 1 := by
      calc ‖∑ n ∈ Sleft, e (u n)‖
          ≤ ∑ n ∈ Sleft, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sleft.card : ℝ) := by simp [e_norm hchar]
        _ ≤ (((k : ℝ) + δ) - (k : ℝ)) / lam + 1 := by
          apply card_filter_theta_le hlam0 hθstep (by linarith) Sleft
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sleft, Sk, mem_filter] at hn
            exact ⟨by rw [← hn.1.2]; exact Int.floor_le (θ n), hn.2.le⟩
        _ = 1 / δ + 1 := by rw [add_sub_cancel_left, hdivδ]
    have hright : ‖∑ n ∈ Sright, e (u n)‖ ≤ 1 / δ + 1 := by
      calc ‖∑ n ∈ Sright, e (u n)‖
          ≤ ∑ n ∈ Sright, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sright.card : ℝ) := by simp [e_norm hchar]
        _ ≤ (((k : ℝ) + 1) - ((k : ℝ) + 1 - δ)) / lam + 1 := by
          apply card_filter_theta_le hlam0 hθstep (by linarith) Sright
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sright, Sk, mem_filter] at hn
            have hlt : θ n < (k : ℝ) + 1 := by
              rw [← hn.1.2]; exact Int.lt_floor_add_one (θ n)
            exact ⟨hn.2.le, hlt.le⟩
        _ = 1 / δ + 1 := by rw [show (k : ℝ) + 1 - ((k : ℝ) + 1 - δ) = δ by ring, hdivδ]
    have hmid : ‖∑ n ∈ Smid, e (u n)‖ ≤ 2 + 1 / δ := by
      rcases Smid.eq_empty_or_nonempty with hempty | hne
      · rw [hempty, Finset.sum_empty, norm_zero]
        positivity
      · let p := Smid.min' hne
        let q := Smid.max' hne
        have hp_mem : p ∈ Smid := Smid.min'_mem hne
        have hq_mem : q ∈ Smid := Smid.max'_mem hne
        have hp_flt := mem_filter.mp hp_mem
        have hq_flt := mem_filter.mp hq_mem
        have hp_Ico := mem_Ico.mp (mem_filter.mp hp_flt.1).1
        have hq_Ico := mem_Ico.mp (mem_filter.mp hq_flt.1).1
        have hpq : p ≤ q := Smid.min'_le q hq_mem
        have hSmid_eq : Smid = Icc p q := by
          ext n
          constructor
          · intro hn
            exact mem_Icc.mpr ⟨Smid.min'_le n hn, Smid.le_max' n hn⟩
          · intro hn
            rw [mem_Icc] at hn
            have hn_Ico : n ∈ Ico a b := mem_Ico.mpr ⟨le_trans hp_Ico.1 hn.1, lt_of_le_of_lt hn.2 hq_Ico.2⟩
            have hθlo : (k : ℝ) + δ ≤ θ n :=
              le_trans hp_flt.2.1 (hθmono hp_Ico.1 hn.1 (lt_of_le_of_lt hn.2 hq_Ico.2))
            have hθhi : θ n ≤ (k : ℝ) + 1 - δ :=
              le_trans (hθmono (le_trans hp_Ico.1 hn.1) hn.2 hq_Ico.2) hq_flt.2.2
            have hfl : ⌊θ n⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            simp only [Smid, Sk, mem_filter]
            exact ⟨⟨hn_Ico, hfl⟩, hθlo, hθhi⟩
        rw [hSmid_eq]
        have hkl : ‖∑ n ∈ Icc p (q + 1), e (u n)‖ ≤ 1 + 1 / δ := by
          apply kusmin_landau hchar (by omega : p ≤ q + 1) hδ0 hδ1 (k := k)
          · intro n hn
            rw [mem_Ico] at hn
            have hn_mem : n ∈ Smid := by rw [hSmid_eq, mem_Icc]; omega
            exact (mem_filter.mp hn_mem).2
          · intro n hn
            rw [mem_Ico] at hn
            exact hθmono (by omega) (by omega) (by omega)
        have hsplit1 : ∑ n ∈ Icc p (q + 1), e (u n) =
            (∑ n ∈ Icc p q, e (u n)) + e (u (q + 1)) := by
          rw [show Icc p (q + 1) = insert (q + 1) (Icc p q) by
            ext x; simp only [mem_Icc, mem_insert]; omega]
          rw [Finset.sum_insert (by simp), add_comm]
        have htri : ‖∑ n ∈ Icc p q, e (u n)‖ ≤
            ‖∑ n ∈ Icc p (q + 1), e (u n)‖ + ‖e (u (q + 1))‖ := by
          have heq : ∑ n ∈ Icc p q, e (u n) =
              (∑ n ∈ Icc p (q + 1), e (u n)) - e (u (q + 1)) := by rw [hsplit1]; ring
          rw [heq]
          exact norm_sub_le _ _
        rw [e_norm hchar] at htri
        linarith
    have h4le : (4 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h5d : 1 / δ + 1 / δ + 1 / δ + 2 / δ = 5 / δ := by ring
    have htr_sk : ‖∑ n ∈ Sk, e (u n)‖ ≤
        ‖∑ n ∈ Sleft, e (u n)‖ + ‖∑ n ∈ Smid, e (u n)‖ + ‖∑ n ∈ Sright, e (u n)‖ := by
      rw [hsplit]
      have h1 := norm_add_le ((∑ n ∈ Sleft, e (u n)) + (∑ n ∈ Smid, e (u n))) (∑ n ∈ Sright, e (u n))
      have h2 := norm_add_le (∑ n ∈ Sleft, e (u n)) (∑ n ∈ Smid, e (u n))
      linarith
    linarith
  have hKcard : (K.card : ℝ) ≤ (θ (b - 1) - θ a) + 2 := by
    have hfl_le : ⌊θ a⌋ ≤ ⌊θ (b - 1)⌋ :=
      Int.floor_mono (hθmono le_rfl (by omega) (by omega))
    have hc : (K.card : ℤ) = ⌊θ (b - 1)⌋ + 1 - ⌊θ a⌋ := by
      dsimp only [K]
      rw [Int.card_Icc]
      omega
    have hcR : (K.card : ℝ) = (⌊θ (b - 1)⌋ : ℝ) + 1 - (⌊θ a⌋ : ℝ) := by exact_mod_cast hc
    have h1 : (⌊θ (b - 1)⌋ : ℝ) ≤ θ (b - 1) := Int.floor_le _
    have h2 : θ a - 1 < (⌊θ a⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hθb : θ (b - 1) = u b - u (b - 1) := by
    dsimp only [θ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  calc ‖∑ n ∈ Ico a b, e (u n)‖
      ≤ ∑ k ∈ K, ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ := by
        rw [hpart]; exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ K, (5 / δ) := Finset.sum_le_sum hper_k
    _ = (K.card : ℝ) * (5 / δ) := by simp
    _ ≤ ((θ (b - 1) - θ a) + 2) * (5 / δ) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = (((u b - u (b - 1)) - (u (a + 1) - u a)) + 2) * (5 / Real.sqrt lam) := by
        rw [hθb]

open Real Complex

-- Credit: @carterleffen. Adapted the discrete estimates for this argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a304916.R2.H2.lean#L31-L534 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a304916.R2.H2.lean#L1189-L1456 (via LTS Wiki)
set_option maxHeartbeats 3500000 in
lemma weyl_van_der_corput {L₁ L₂ H : ℕ} (hH : 1 ≤ H) (f : ℕ → ℂ) :
    ‖∑ n ∈ Icc L₁ L₂, f n‖ ^ 2 ≤
      (((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ) *
        (∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) *
            (∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
              f n * starRingEnd ℂ (f (n + r))).re) := by
  by_cases hle : L₁ ≤ L₂
  · let Sidx : Finset ℕ := Icc L₁ (L₂ + H - 1)
    let g : ℕ → ℕ → ℂ := fun s j => if L₁ + j ≤ s ∧ s ≤ L₂ + j then f (s - j) else 0
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hsum_id : ∑ s ∈ Sidx, ∑ j ∈ range H, g s j = (H : ℂ) * ∑ n ∈ Icc L₁ L₂, f n := by
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ range H, ∑ s ∈ Sidx, g s j = ∑ n ∈ Icc L₁ L₂, f n := by
        intro j hj
        rw [mem_range] at hj
        dsimp only [g]
        rw [← Finset.sum_filter]
        have hflt : Sidx.filter (fun s => L₁ + j ≤ s ∧ s ≤ L₂ + j) = Icc (L₁ + j) (L₂ + j) := by
          ext s; simp only [Sidx, mem_filter, mem_Icc]; omega
        rw [hflt]
        refine Finset.sum_bij (fun s _ => s - j) ?_ ?_ ?_ ?_
        · intro s hs; simp only [mem_Icc] at hs ⊢; omega
        · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
        · intro n hn
          refine ⟨n + j, ?_, by omega⟩
          simp only [mem_Icc] at hn ⊢; omega
        · intro s _; rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcs : ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2 ≤
        (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := by
      have h1 : (H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖ = ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ := by
        rw [hsum_id, norm_mul, Complex.norm_natCast]
      have h2 : ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ ≤ ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ :=
        norm_sum_le _ _
      have h3 : (∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖) ^ 2 ≤
          (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Sidx (fun _ => (1 : ℝ))
          (fun s => ‖∑ j ∈ range H, g s j‖)
      calc ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2
          = ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ ^ 2 := by rw [h1]
        _ ≤ (∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := h3
    have hnorm_sq : ∀ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, (g s j₁ * starRingEnd ℂ (g s j₂)).re := by
      intro s _
      have hmc : ((∑ j ∈ range H, g s j) * starRingEnd ℂ (∑ j ∈ range H, g s j)).re =
          ‖∑ j ∈ range H, g s j‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [← hmc, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    have hswap : ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ∑ s ∈ Sidx, (g s j₁ * starRingEnd ℂ (g s j₂)).re := by
      rw [Finset.sum_congr rfl hnorm_sq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    let T : ℕ → ℝ := fun r =>
      (∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
        f n * starRingEnd ℂ (f (n + r))).re
    have hdiag : ∀ j ∈ range H,
        ∑ s ∈ Sidx, (g s j * starRingEnd ℂ (g s j)).re = ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 := by
      intro j hj
      rw [mem_range] at hj
      have hre : ∀ s, (g s j * starRingEnd ℂ (g s j)).re =
          if L₁ + j ≤ s ∧ s ≤ L₂ + j then ‖f (s - j)‖ ^ 2 else 0 := by
        intro s
        dsimp only [g]
        split_ifs
        · rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        · simp
      simp_rw [hre, ← Finset.sum_filter]
      have hflt : Sidx.filter (fun s => L₁ + j ≤ s ∧ s ≤ L₂ + j) = Icc (L₁ + j) (L₂ + j) := by
        ext s; simp only [Sidx, mem_filter, mem_Icc]; omega
      rw [hflt]
      refine Finset.sum_bij (fun s _ => s - j) ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
      · intro n hn
        refine ⟨n + j, ?_, by omega⟩
        simp only [mem_Icc] at hn ⊢; omega
      · intro s _; rfl
    have hoff_lt : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H, j₁ < j₂ →
        ∑ s ∈ Sidx, (g s j₁ * starRingEnd ℂ (g s j₂)).re = T (j₂ - j₁) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [mem_range] at hj₁ hj₂
      have hterm : ∀ s, (g s j₁ * starRingEnd ℂ (g s j₂)).re =
          if L₁ + j₂ ≤ s ∧ s ≤ L₂ + j₁ then
            (f (s - j₂) * starRingEnd ℂ (f (s - j₁))).re else 0 := by
        intro s
        dsimp only [g]
        by_cases hcond : L₁ + j₂ ≤ s ∧ s ≤ L₂ + j₁
        · rw [if_pos (by omega), if_pos (by omega), if_pos hcond]
          have hconj : (f (s - j₁) * starRingEnd ℂ (f (s - j₂))).re =
              (starRingEnd ℂ (f (s - j₁) * starRingEnd ℂ (f (s - j₂)))).re := by
            rw [Complex.conj_re]
          rw [hconj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          simp [mul_comm]
        · rw [if_neg hcond]
          by_cases h1 : L₁ + j₁ ≤ s ∧ s ≤ L₂ + j₁
          · rw [if_pos h1, if_neg (by omega)]; simp
          · rw [if_neg h1]; simp
      simp_rw [hterm, ← Finset.sum_filter]
      have hflt : Sidx.filter (fun s => L₁ + j₂ ≤ s ∧ s ≤ L₂ + j₁) = Icc (L₁ + j₂) (L₂ + j₁) := by
        ext s; simp only [Sidx, mem_filter, mem_Icc]; omega
      rw [hflt]
      dsimp only [T]
      rw [Complex.re_sum]
      refine Finset.sum_bij (fun s _ => s - j₂) ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_Icc, mem_filter] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn
        refine ⟨n + j₂, ?_, by omega⟩
        simp only [mem_Icc]; omega
      · intro s hs
        simp only [mem_Icc] at hs
        have heq : s - j₁ = s - j₂ + (j₂ - j₁) := by omega
        rw [heq]
    have hoff_gt : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H, j₂ < j₁ →
        ∑ s ∈ Sidx, (g s j₁ * starRingEnd ℂ (g s j₂)).re = T (j₁ - j₂) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [← hoff_lt j₂ hj₂ j₁ hj₁ hlt]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hconj : (g s j₁ * starRingEnd ℂ (g s j₂)).re =
          (starRingEnd ℂ (g s j₁ * starRingEnd ℂ (g s j₂))).re := by rw [Complex.conj_re]
      rw [hconj, map_mul]
      simp [mul_comm]
    let F : ℕ × ℕ → ℝ := fun p => ∑ s ∈ Sidx, (g s p.1 * starRingEnd ℂ (g s p.2)).re
    have hpair_sum : ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, F (j₁, j₂) =
        (H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r := by
      rw [← Finset.sum_product']
      let P := range H ×ˢ range H
      let P_eq := P.filter (fun p => p.1 = p.2)
      let P_lt := P.filter (fun p => p.1 < p.2)
      let P_gt := P.filter (fun p => p.2 < p.1)
      have hunion : P = (P_eq ∪ P_lt) ∪ P_gt := by
        ext ⟨j₁, j₂⟩
        simp only [P, P_eq, P_lt, P_gt, mem_union, mem_filter]
        constructor
        · intro h
          rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
          · exact Or.inl (Or.inr ⟨h, hlt⟩)
          · exact Or.inl (Or.inl ⟨h, heq⟩)
          · exact Or.inr ⟨h, hgt⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint P_eq P_lt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd2 : Disjoint (P_eq ∪ P_lt) P_gt := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have hPe : ∑ p ∈ P_eq, F p = (H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 := by
        have hbij : ∑ p ∈ P_eq, F p = ∑ j ∈ range H, F (j, j) := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro ⟨j₁, j₂⟩ hp; simp only [P_eq, P, mem_filter, mem_product] at hp; exact hp.1.1
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [P_eq, mem_filter] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq, by omega⟩
          · intro j hj
            refine ⟨(j, j), ?_, rfl⟩
            simp only [P_eq, P, mem_filter, mem_product]; exact ⟨⟨hj, hj⟩, trivial⟩
          · intro ⟨j₁, j₂⟩ hp
            simp only [P_eq, mem_filter] at hp
            rw [hp.2]
        rw [hbij]
        have hcongr : ∑ j ∈ range H, F (j, j) = ∑ _j ∈ range H, ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 :=
          Finset.sum_congr rfl fun j hj => hdiag j hj
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hPlt : ∑ p ∈ P_lt, F p = ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r := by
        have hmaps : ∀ p ∈ P_lt, p.2 - p.1 ∈ Icc 1 (H - 1) := by
          intro ⟨j₁, j₂⟩ hp
          simp only [P_lt, P, mem_filter, mem_product, mem_range, mem_Icc] at hp ⊢; omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mem_Icc] at hr
        have hcongr : ∑ p ∈ P_lt.filter (fun p => p.2 - p.1 = r), F p =
            ∑ _p ∈ P_lt.filter (fun p => p.2 - p.1 = r), T r := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases p with ⟨j₁, j₂⟩
          simp only [P_lt, P, mem_filter, mem_product] at hp
          rw [← hp.2]
          exact hoff_lt j₁ hp.1.1.1 j₂ hp.1.1.2 hp.1.2
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (P_lt.filter (fun p => p.2 - p.1 = r)).card = H - r := by
          rw [← Finset.card_range (H - r)]
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro ⟨j₁, j₂⟩ hp
            simp only [P_lt, P, mem_filter, mem_product, mem_range] at hp ⊢; omega
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [P_lt, mem_filter] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq, by omega⟩
          · intro j₁ hj₁
            rw [mem_range] at hj₁
            refine ⟨(j₁, j₁ + r), ?_, rfl⟩
            simp only [P_lt, P, mem_filter, mem_product, mem_range]; omega
        rw [hcard]
      have hPgt : ∑ p ∈ P_gt, F p = ∑ p ∈ P_lt, F p := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨j₁, j₂⟩ hp; simp only [P_gt, P_lt, P, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
        · intro ⟨j₁, j₂⟩ hp
          simp only [P_lt, P, mem_filter, mem_product] at hp
          refine ⟨(j₂, j₁), ?_, rfl⟩
          simp only [P_gt, P, mem_filter, mem_product]
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨j₁, j₂⟩ hp
          simp only [P_gt, P, mem_filter, mem_product] at hp
          dsimp only [F]
          rw [hoff_gt j₁ hp.1.1 j₂ hp.1.2 hp.2, hoff_lt j₂ hp.1.2 j₁ hp.1.1 hp.2]
      calc ∑ p ∈ P, F p
          = (∑ p ∈ P_eq, F p) + (∑ p ∈ P_lt, F p) + ∑ p ∈ P_gt, F p := by
            rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
        _ = (H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
              2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r := by
            rw [hPe, hPgt, hPlt]; ring
    have hnn_sum : 0 ≤ ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hScard_le : (Sidx.card : ℝ) ≤ (((Icc L₁ L₂).card + H : ℕ) : ℝ) := by
      have hc : Sidx.card ≤ (Icc L₁ L₂).card + H := by
        dsimp only [Sidx]
        rw [Nat.card_Icc, Nat.card_Icc]
        omega
      exact_mod_cast hc
    have hstep1 : ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2 ≤
        (((Icc L₁ L₂).card + H : ℕ) : ℝ) *
          ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) := by
      calc ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2
          ≤ (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := hcs
        _ ≤ (((Icc L₁ L₂).card + H : ℕ) : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hScard_le hnn_sum
        _ = (((Icc L₁ L₂).card + H : ℕ) : ℝ) *
              ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
                2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) := by
            rw [hswap]; exact congrArg _ hpair_sum
    have hdiv_eq :
        ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) / (H : ℝ) =
        ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) * T r := by
      rw [add_div, mul_div_cancel_left₀ _ hHpos.ne', mul_div_assoc, Finset.sum_div]
      congr 2
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [mem_Icc] at hr
      have hcast : ((H - r : ℕ) : ℝ) = (H : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
      rw [hcast, mul_div_right_comm]
      congr 1
      field_simp [hHpos.ne']
    have hH2pos : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos hHpos
    rw [mul_pow] at hstep1
    have hstep2 := (le_div_iff₀' hH2pos).mpr hstep1
    have hrew : (((Icc L₁ L₂).card + H : ℕ) : ℝ) *
        ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) / (H : ℝ) ^ 2 =
        (((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ) *
          (((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) / (H : ℝ)) := by
      field_simp [hHpos.ne']
    rw [hrew, hdiv_eq] at hstep2
    simpa only [T] using hstep2
  · have hemp : Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hle
    simp [hemp]

open Real

lemma e_nat {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    (m : ℕ) : e (m:ℝ)=1 := by
  rw [hchar]
  push_cast
  convert Complex.exp_nat_mul_two_pi_mul_I m using 2
  ring

lemma small_re {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {x : ℝ} (t : 6*|x|≤1) : 1/2 ≤ (e x).re := by
  rw [hchar]
  rw [Complex.exp_ofReal_mul_I_re,← cos_abs,abs_mul,abs_of_pos (by positivity : 0<2*π)]
  have b : 2*π*|x| ≤ π/3 := by nlinarith only [mul_le_mul_of_nonneg_left t pi_pos.le]
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) b

lemma close_re {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {x : ℝ} {m H h : ℕ} (t : 6*H*|x-m|≤1) (u : h≤H) :
    1/2 ≤ (e ((h:ℝ)*x)).re := by
  rw [show (h:ℝ)*x = (h:ℝ)*(x-m)+(↑(h*m:ℕ):ℝ) by push_cast; ring,e_add hchar,e_nat hchar,mul_one]
  apply small_re hchar
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← mul_assoc]
  exact le_trans (by gcongr) t

lemma close_major {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {x : ℝ} {m H : ℕ} (t : 6*H*|x-m|≤1) :
    (H:ℝ)^2/4 ≤ ‖∑ h∈range H, e ((h:ℝ)*x)‖^2 := by
  have s : (H:ℝ)/2 ≤ (∑ h∈range H, e ((h:ℝ)*x)).re := by
    rw [Complex.re_sum]
    calc (H:ℝ)/2 = ∑ _h∈range H, (1/2:ℝ) := by simp; ring
         _ ≤ _ := sum_le_sum (fun _ hh => close_re hchar t (mem_range.mp hh).le)
  have u := s.trans (Complex.re_le_norm _)
  nlinarith only [pow_le_pow_left₀ (by positivity) u 2]

lemma kernel_expand {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    (x : ℝ) (H : ℕ) :
    ‖∑ h∈range H, e ((h:ℝ)*x)‖^2 =
      ∑ i∈range H, ∑ j∈range H, (e ((i:ℝ)*x-(j:ℝ)*x)).re := by
  have u (z : ℂ) : ‖z‖^2=(z*starRingEnd ℂ z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [u,map_sum,sum_mul_sum]
  simp only [Complex.re_sum,e_sub hchar]

lemma re_flip {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    (u v : ℝ) : (e (u-v)).re=(e (v-u)).re := by
  rw [show u-v= -(v-u) by ring,e_neg hchar,Complex.conj_re]

lemma freq_sum {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {s : Finset ℕ} {H i j : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (bp : 0≤B) (hi : i<H) (hj : j<H)
    (h : ∀ m : ℕ, 1 ≤ m → m≤H → ‖∑ n∈s, e (-(m:ℝ)*f n)‖≤B) :
    (∑ n∈s, (e (i*f n-j*f n)).re) ≤ (if i=j then (s.card:ℝ) else 0)+B := by
  have aux (a b : ℕ) (lt : a<b) (bH : b<H) :
      (∑ n∈s, (e (a*f n-b*f n)).re)≤B := by
    have e' (n) : (a:ℝ)*f n-b*f n= -(↑(b-a:ℕ):ℝ)*f n := by
      rw [Nat.cast_sub lt.le]
      ring
    simp only [e',← Complex.re_sum]
    exact (Complex.re_le_norm _).trans (h _ (by omega) (by omega))
  by_cases eq : i=j
  · subst j
    have eq0 : e 0=1 := by simpa using e_nat hchar 0
    simpa [eq0] using bp
  rw [if_neg eq,zero_add]
  rcases lt_or_gt_of_ne eq with lt|lt
  · exact aux i j lt hj
  simpa only [re_flip hchar (j*_) (i*_)] using aux j i lt hi

lemma count_near {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {s t : Finset ℕ} {H : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hp : 0<H) (bp : 0≤B) (sub : t⊆s)
    (near : ∀ n∈t, ∃ z : ℕ, 6*H*|f n-z|≤1)
    (h : ∀ m : ℕ, 1 ≤ m → m≤H → ‖∑ n∈s, e (-(m:ℝ)*f n)‖≤B) :
    t.card*(H:ℝ) ≤ 4*((s.card:ℝ)+H*B) := by
  let K (n : ℕ) := ‖∑ i∈range H, e (i*f n)‖^2
  have p : (t.card:ℝ)*((H:ℝ)^2/4)≤∑ n∈s, K n := by
    calc
      _ = ∑ _n∈t, (H:ℝ)^2/4 := by simp
      _ ≤ ∑ n∈t, K n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨z,e'⟩ := near n hn
        exact close_major hchar e'
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => by unfold K; positivity)
  have q : (∑ n∈s, K n) ≤ (H:ℝ)*(s.card+H*B) := by
    unfold K
    simp only [kernel_expand hchar]
    rw [sum_comm]
    calc
      _ ≤ ∑ i∈range H, ((s.card:ℝ)+H*B) := by
        apply sum_le_sum
        intro i hi
        rw [sum_comm]
        apply (sum_le_sum (fun j hj => freq_sum hchar bp (mem_range.mp hi) (mem_range.mp hj) h)).trans
        simp [sum_add_distrib,hi]
      _ = _ := by simp [mul_add]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<H by exact_mod_cast hp)
  linarith only [p,q]

lemma diff_weight {x : ℂ} {B : ℝ} {r H : ℕ} (hp : 0<H) (h : r≤H) (c : ‖x‖≤B) :
    (1-(r:ℝ)/H)*x.re ≤ B := by
  have p : (0:ℝ)<H := by exact_mod_cast hp
  have lo : 0≤(r:ℝ)/H := by positivity
  have hi : (r:ℝ)/H≤1 := (div_le_one p).mpr (by exact_mod_cast h)
  exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm x).trans c) (sub_nonneg.mpr hi)).trans
    (mul_le_of_le_one_left ((norm_nonneg _).trans c) (by linarith))

lemma diff_interval {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {a b H : ℕ} {B : ℝ} (u : ℕ → ℝ) (hp : 1≤H) (bp : 0≤B)
    (corr : ∀ r : ℕ, 1≤r → r≤H → ‖∑ n∈Ico a (b-r), e (u n-u (n+r))‖≤B) :
    let N : ℝ := ↑(b-a:ℕ)
    (H:ℝ)*‖∑ n∈Ico a b, e (u n)‖^2 ≤ (N+H)*(N+2*H*B) := by
  intro N
  by_cases h : b=0
  · rw [h,show Ico a 0=∅ from Ico_eq_empty_of_le (Nat.zero_le _),sum_empty,norm_zero,
        zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    unfold N
    positivity
  let f := fun n => e (u n)
  have u1 (r : ℕ) (hr : r∈Icc 1 (H-1)) :
      (1-(r:ℝ)/H)*(∑ n∈(Icc a (b-1)).filter (fun n => n+r≤b-1),
        f n*starRingEnd ℂ (f (n+r))).re ≤ B := by
    have z : (Icc a (b-1)).filter (fun n => n+r≤b-1) = Ico a (b-r) := by
      ext n
      simp only [mem_filter,mem_Icc,mem_Ico]
      omega
    obtain ⟨rp,rs⟩ := mem_Icc.mp hr
    apply diff_weight hp (by omega : r≤H)
    rw [z]
    simp only [f,← e_sub hchar]
    exact corr r rp (by omega)
  have w := sum_le_sum u1
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul] at w
  have t := weyl_van_der_corput (L₁:=a) (L₂:=b-1) hp f
  have l : (∑ n∈Icc a (b-1), ‖f n‖^2) = N := by
    simp only [f,e_norm hchar,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    unfold N
    congr 1
    omega
  have y : (↑(#(Icc a (b-1))+H:ℕ):ℝ) = N+H := by
    rw [Nat.cast_add,Nat.card_Icc,show b-1+1=b by omega]
  rw [l,y,div_mul_eq_mul_div] at t
  have s := (le_div_iff₀' (by positivity : (0:ℝ)<H)).mp t
  rw [show Icc a (b-1)=Ico a b by ext; simp; omega] at s w
  have w' := w.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show H-1+1-1≤H by omega) : (↑(H-1+1-1:ℕ):ℝ)≤H) bp)
  apply s.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold N; positivity)
  rw [mul_assoc 2 (H:ℝ) B]
  exact add_le_add_right (mul_le_mul_of_nonneg_left w' (by norm_num : (0:ℝ)≤2)) N

lemma step_scale {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {a b U d j l : ℕ} {C T : ℝ} (u : ℕ → ℝ) (up : 1≤U)
    (len : b-a≤U^50) (dh : d≤50) (hd : d+j=50) (hl : 2*l+d=100)
    (cp : 0≤C) (tp : 0≤T) (num : 2*(1+2*C)≤T^2)
    (corr : ∀ r : ℕ, 1≤r → r≤U^d →
      ‖∑ n∈Ico a (b-r), e (u n-u (n+r))‖ ≤ C*(U:ℝ)^j) :
    ‖∑ n∈Ico a b, e (u n)‖≤T*(U:ℝ)^l := by
  have N : (↑(b-a:ℕ):ℝ)≤(U:ℝ)^50 := by exact_mod_cast len
  have p : (0:ℝ)<U := by exact_mod_cast up
  have g : (U:ℝ)^d≤(U:ℝ)^50 := by exact_mod_cast Nat.pow_le_pow_right up dh
  have s := diff_interval hchar (a:=a) (b:=b) (H:=U^d) (B:=C*(U:ℝ)^j) u
    (Nat.one_le_pow d U up) (by positivity) corr
  simp only [Nat.cast_pow] at s
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(U:ℝ)^d)
  apply s.trans
  calc
    _ ≤ ((U:ℝ)^50+(U:ℝ)^50)*((U:ℝ)^50+2*(U:ℝ)^d*(C*(U:ℝ)^j)) := by gcongr
    _ = (U:ℝ)^100*(2*(1+2*C)) := by
      rw [show 2*(U:ℝ)^d*(C*(U:ℝ)^j) = 2*C*(U:ℝ)^(d+j) by rw [pow_add]; ring,hd]
      ring
    _ ≤ (U:ℝ)^100*T^2 := by gcongr
    _ = _ := by rw [←hl,pow_add,pow_mul',mul_pow]; ring

theorem two_steps {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {a b U : ℕ} (u : ℕ → ℝ) (up : 1≤U) (len : b-a≤U^50)
    (corr : ∀ r : ℕ, 1≤r → r≤U^4 → ∀ s : ℕ, 1 ≤ s → s≤U^8 →
      ‖∑ n∈Ico a (b-r-s), e ((u n-u (n+r))-(u (n+s)-u (n+s+r)))‖ ≤ (U:ℝ)^42) :
    ‖∑ n∈Ico a b, e (u n)‖ ≤ 4*(U:ℝ)^48 := by
  apply step_scale hchar (d:=4) (j:=46) (C:=3) u up len (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  intro r rp rt
  apply step_scale hchar (d:=8) (j:=42) (C:=1) _ up (show b-r-a≤U^50 by omega)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  intro s sp st
  rw [one_mul]
  exact corr r rp rt s sp st

open Real

lemma scale_root {U lam : ℝ} (up : 100≤U) (lp : 0<lam)
    (lo : 1≤U^51*lam) (hi : U^37*lam≤1) :
    lam≤1/4 ∧ (U^50*(U^9*lam)+2)*(5/√lam) ≤ U^42 := by
  have u : 1≤U := by linarith
  have g : U^36*lam≤1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u (by decide : 36≤37)) lp.le).trans hi
  have e : 1≤U^52*lam :=
    lo.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u (by decide)) lp.le)
  have p := sqrt_pos.mpr lp
  have l : U^18*√lam≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt lp.le,← pow_mul,one_pow]
    exact g
  have h : 1≤U^26*√lam := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt lp.le,← pow_mul,one_pow]
    exact e
  constructor
  · have v : 4≤U^37 := (by linarith : (4:ℝ)≤U).trans (le_self_pow₀ u (by decide))
    linarith only [hi,mul_le_mul_of_nonneg_right v lp.le]
  rw [← mul_div_assoc,div_le_iff₀ p]
  have w := mul_le_mul_of_nonneg_right l (by positivity : 0≤U^41*√lam)
  have r := mul_le_mul_of_nonneg_right (show (15:ℝ)≤U by linarith) (by positivity : 0≤U^41*√lam)
  have t : 1≤U^41*√lam := h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ u (by decide)) p.le)
  have wx := mul_le_mul_of_nonneg_left (sq_sqrt lp.le).le (by positivity : 0≤U^59)
  have rr := mul_le_mul_of_nonneg_left (sq_sqrt lp.le).ge (by positivity : 0≤U^59)
  linarith only [w,r,t,wx,rr]

lemma convex_sum {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {a b : ℕ} (v : ℕ → ℝ) {U lam : ℝ} (up : 100≤U)
    (length : (↑(b-a:ℕ):ℝ)≤U^50) (lp : 0<lam)
    (lo : 1≤U^51*lam) (hi : U^37*lam≤1)
    (dh : ∀ n∈Ico a (b-1), lam ≤ (v (n+2)-v (n+1))-(v (n+1)-v n) ∧
      (v (n+2)-v (n+1))-(v (n+1)-v n) ≤ U^9*lam) :
    ‖∑ n∈Ico a b, e (v n)‖ ≤ U^42 := by
  by_cases h : a<b
  · have r := scale_root up lp lo hi
    have q := vdc_second_diff hchar (u:=v) h lp r.1 (fun n hn => (dh n hn).1)
    have z := diff_step_lower (θ:=fun n => v n-v (n+1)) (lam:=-(U^9*lam))
      (a:=a) (b:=b) (fun n hn => by linarith only [(dh n hn).2]) (le_refl a)
      (show a≤b-1 by omega) (show b-1<b by omega)
    have f := (show (↑(b-1-a:ℕ):ℝ)≤(↑(b-a:ℕ):ℝ) by exact_mod_cast (by omega : b-1-a≤b-a)).trans length
    have u := mul_le_mul_of_nonneg_right f (by positivity : 0≤U^9*lam)
    rw [show b-1+1=b by omega] at z
    exact q.trans ((mul_le_mul_of_nonneg_right (by linarith only [z,u]) (by positivity)).trans r.2)
  rw [Ico_eq_empty_of_le (le_of_not_gt h),sum_empty,norm_zero]
  positivity

lemma increment {a b x t L H : ℝ} {f g : ℝ → ℝ}
    (der : ∀ y : ℝ, a≤y → y≤b → HasDerivAt f (g y) y)
    (bounds : ∀ y : ℝ, a≤y → y≤b → L≤g y ∧ g y≤H)
    (p : 0<t) (l : a≤x) (r : x+t≤b) : L*t ≤ f (x+t)-f x ∧ f (x+t)-f x ≤ H*t := by
  have v (y : ℝ) (hy : y∈Set.Icc x (x+t)) := der y (l.trans hy.1) (hy.2.trans r)
  obtain ⟨y,hy,e'⟩ := exists_hasDerivAt_eq_slope f g (by linarith : x<x+t)
    (fun z hz => (v z hz).continuousAt.continuousWithinAt)
    (fun z hz => v z (Set.Ioo_subset_Icc_self hz))
  rw [add_sub_cancel_left] at e'
  have u := bounds y (l.trans hy.1.le) (hy.2.le.trans r)
  rw [e'] at u
  exact ⟨(le_div_iff₀ p).mp u.1,(div_le_iff₀ p).mp u.2⟩

lemma shift_deriv {a b t : ℝ} {f g : ℝ → ℝ}
    (der : ∀ y : ℝ, a≤y → y≤b → HasDerivAt f (g y) y) (p : 0<t) :
    ∀ y : ℝ, a≤y → y≤b-t →
      HasDerivAt (fun z => f (z+t)-f z) (g (y+t)-g y) y := by
  intro y l r
  exact ((der (y+t) (by linarith) (by linarith)).comp_add_const y t).fun_sub
    (der y l (by linarith))

lemma mixed_second {a b x r s L H : ℝ} {f g h : ℝ → ℝ}
    (df : ∀ y : ℝ, a≤y → y≤b → HasDerivAt f (g y) y)
    (dg : ∀ y : ℝ, a≤y → y≤b → HasDerivAt g (h y) y)
    (bounds : ∀ y : ℝ, a≤y → y≤b → L≤h y ∧ h y≤H)
    (rp : 0<r) (sp : 0 < s) (l : a≤x) (u : x+s+r≤b) :
    L*r*s ≤ (f (x+s+r)-f (x+s))-(f (x+r)-f x) ∧
      (f (x+s+r)-f (x+s))-(f (x+r)-f x) ≤ H*r*s :=
  increment (shift_deriv df rp)
    (fun _ l' r' => increment dg bounds rp l' (by linarith)) sp l (by linarith)

lemma mixed_four {a b x r s L H : ℝ} {f g h j k : ℝ → ℝ}
    (df : ∀ y : ℝ, a≤y → y≤b → HasDerivAt f (g y) y)
    (dg : ∀ y : ℝ, a≤y → y≤b → HasDerivAt g (h y) y)
    (dh : ∀ y : ℝ, a≤y → y≤b → HasDerivAt h (j y) y)
    (dj : ∀ y : ℝ, a≤y → y≤b → HasDerivAt j (k y) y)
    (bounds : ∀ y : ℝ, a≤y → y≤b → L≤k y ∧ k y≤H)
    (rp : 0<r) (sp : 0 < s) (l : a≤x) (u : x+2+s+r≤b) :
    let v := fun t => (f t-f (t+r))-(f (t+s)-f (t+s+r))
    L*r*s ≤ (v (x+2)-v (x+1))-(v (x+1)-v x) ∧
      (v (x+2)-v (x+1))-(v (x+1)-v x) ≤ H*r*s := by
  intro v
  have z := mixed_second (shift_deriv (shift_deriv df rp) sp)
    (shift_deriv (shift_deriv dg rp) sp)
    (fun _ l' r' => mixed_second dh dj bounds rp sp l' (by linarith))
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) l (by linarith)
  rw [show x+1+1=x+2 by ring] at z
  unfold v
  constructor <;> linarith only [z.1,z.2]

lemma strides {U m r s : ℝ} (up : 100≤U) (mp : 1 ≤ m) (mt : m≤U^2)
    (rp : 1≤r) (rt : r≤U^4) (sp : 1 ≤ s) (st : s≤U^8) :
    let lam := m*(1/U^51*r*s)
    0<lam ∧ 1≤U^51*lam ∧ U^37*lam≤1 := by
  intro lam
  have u : 0<U := by linarith
  have low : 1 ≤ m*r*s := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le mp rp) sp
  have high : m*r*s≤U^2*U^4*U^8 := by gcongr
  unfold lam
  refine ⟨by positivity,?_,?_⟩
  · calc
      1 ≤ m*r*s := low
      _ = _ := by field_simp
  calc
    _ = m*r*s/U^14 := by field_simp
    _ ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact high.trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem fourth_sum {e : ℝ → ℂ} (hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
    {a b m U : ℕ} (f g h j k : ℝ → ℝ) (up : 100≤U)
    (len : b-a≤U^50) (mp : 1 ≤ m) (mt : m≤U^2)
    (df : ∀ y : ℝ, a≤y → y≤b → HasDerivAt (fun z => -f z) (g y) y)
    (dg : ∀ y : ℝ, a≤y → y≤b → HasDerivAt g (h y) y)
    (dh : ∀ y : ℝ, a≤y → y≤b → HasDerivAt h (j y) y)
    (dj : ∀ y : ℝ, a≤y → y≤b → HasDerivAt j (k y) y)
    (bounds : ∀ y : ℝ, a≤y → y≤b → 1/(U:ℝ)^51≤k y ∧ k y≤(U:ℝ)^9*(1/(U:ℝ)^51)) :
    ‖∑ n∈Ico a b, e (-(m:ℝ)*f n)‖ ≤ 4*(U:ℝ)^48 := by
  apply two_steps hchar (fun n => -(m:ℝ)*f n) (by omega) len
  intro r rp rt s sp st
  have pu : (100:ℝ)≤U := by exact_mod_cast up
  have pm : (1:ℝ) ≤ m := by exact_mod_cast mp
  have pr : (1:ℝ)≤r := by exact_mod_cast rp
  have ps : (1:ℝ) ≤ s := by exact_mod_cast sp
  obtain ⟨lp,lo,hi⟩ := strides pu pm (by exact_mod_cast mt) pr (by exact_mod_cast rt)
    ps (by exact_mod_cast st)
  apply convex_sum hchar (fun n => (-(m:ℝ)*f n- -(m:ℝ)*f ↑(n+r))-
    (-(m:ℝ)*f ↑(n+s)- -(m:ℝ)*f ↑(n+s+r))) pu
    (by exact_mod_cast (by omega : b-r-s-a≤U^50)) lp lo hi
  intro n hn
  obtain ⟨nl,nr⟩ := mem_Ico.mp hn
  have t := mixed_four (x:=(n:ℝ)) (r:=(r:ℝ)) (s:=(s:ℝ)) df dg dh dj bounds
    (by linarith) (by linarith) (by exact_mod_cast nl)
    (by exact_mod_cast (by omega : n+2+s+r≤b))
  dsimp at t ⊢
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left t.1 (by positivity : (0:ℝ) ≤ m)]
  · linarith only [mul_le_mul_of_nonneg_left t.2 (by positivity : (0:ℝ) ≤ m)]

theorem sparse {a b U : ℕ} {t : Finset ℕ} (f g h j k : ℝ → ℝ) (up : 100≤U)
    (len : b-a≤U^50) (sub : t⊆Ico a b)
    (near : ∀ n∈t, ∃ z : ℕ, 6*(U:ℝ)^2*|f n-z|≤1)
    (df : ∀ y : ℝ, a≤y → y≤b → HasDerivAt (fun z => -f z) (g y) y)
    (dg : ∀ y : ℝ, a≤y → y≤b → HasDerivAt g (h y) y)
    (dh : ∀ y : ℝ, a≤y → y≤b → HasDerivAt h (j y) y)
    (dj : ∀ y : ℝ, a≤y → y≤b → HasDerivAt j (k y) y)
    (bounds : ∀ y : ℝ, a≤y → y≤b → 1/(U:ℝ)^51≤k y ∧ k y≤(U:ℝ)^9*(1/(U:ℝ)^51)) :
    t.card≤20*U^48 := by
  let e := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  have hchar : ∀ x, e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := fun _ => rfl
  have up' : 0<U := by omega
  have q := count_near hchar (f:=fun n => f n) (H:=U^2) (by positivity)
    (show 0≤4*(U:ℝ)^48 by positivity) sub (by simpa only [Nat.cast_pow] using near)
    (fun m mp mt => fourth_sum hchar f g h j k up len mp mt df dg dh dj bounds)
  rw [Nat.card_Ico,Nat.cast_pow] at q
  have t' : (↑(b-a:ℕ):ℝ)≤(U:ℝ)^50 := by exact_mod_cast len
  suffices (t.card:ℝ)≤20*(U:ℝ)^48 by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<(U:ℝ)^2 by positivity)
  linarith only [q,t']

open Real

lemma radical_slope {x k d : ℝ} (p : 0<(x+k)^2-d) :
    HasDerivAt (fun y => √((y+k)^2-d)) ((x+k)/√((x+k)^2-d)) x := by
  have v : HasDerivAt (fun y => y+k) 1 x := (hasDerivAt_id' x).add_const k
  apply (((v.fun_pow 2).sub_const d).sqrt p.ne').congr_deriv
  norm_num
  ring

lemma radical_second {x k d : ℝ} (p : 0<(x+k)^2-d) :
    HasDerivAt (fun y => -((y+k)/√((y+k)^2-d))) (d/√((x+k)^2-d)^3) x := by
  have q := sqrt_pos.mpr p
  have v : HasDerivAt (fun y => y+k) 1 x := (hasDerivAt_id' x).add_const k
  apply ((v.fun_div (radical_slope p) q.ne').fun_neg).congr_deriv
  field_simp
  linarith only [sq_sqrt p.le]

lemma radical_third {x k d : ℝ} (p : 0<(x+k)^2-d) :
    HasDerivAt (fun y => d/√((y+k)^2-d)^3)
      (-3*d*(x+k)/√((x+k)^2-d)^5) x := by
  have q := sqrt_pos.mpr p
  apply ((hasDerivAt_const x d).fun_div ((radical_slope p).fun_pow 3)
    (pow_ne_zero _ q.ne')).congr_deriv
  norm_num
  field_simp

lemma radical_fourth {x k d : ℝ} (p : 0<(x+k)^2-d) :
    HasDerivAt (fun y => -3*d*(y+k)/√((y+k)^2-d)^5)
      (3*d*(4*(x+k)^2+d)/√((x+k)^2-d)^7) x := by
  have q := sqrt_pos.mpr p
  have v : HasDerivAt (fun y => y+k) 1 x := (hasDerivAt_id' x).add_const k
  apply ((v.const_mul (-3*d)).fun_div ((radical_slope p).fun_pow 5)
    (pow_ne_zero _ q.ne')).congr_deriv
  norm_num
  field_simp
  linear_combination -d * sq_sqrt p.le

end

lemma small_code {U a c : ℕ} (hu : 0<U) (hp : 0<a) (ha : a≤100*U^2)
    (hc : c*a.sqrt≤U) :
    a.sqrt<11*U ∧ a-a.sqrt^2+(2*a.sqrt+1)*c<26*U := by
  have lo := Nat.sqrt_le' a
  have hi := Nat.lt_succ_sqrt' a
  have m : a.sqrt≤10*U := by
    by_contra! bad
    nlinarith only [lo,ha,Nat.pow_le_pow_left (show 10*U+1≤a.sqrt from bad) 2,Nat.zero_le U]
  have cp : 1≤a.sqrt := Nat.le_sqrt'.mpr (by simpa)
  have cb : c≤U := (by simpa using Nat.mul_le_mul_left c cp : c≤c*a.sqrt).trans hc
  have r : a-a.sqrt^2<2*a.sqrt+1 := by
    rw [Nat.succ_eq_add_one] at hi
    nlinarith only [Nat.sub_add_cancel lo,hi]
  constructor
  · omega
  · nlinarith only [cb,hc,r,m,hu]

lemma small_decode {a a' c c' : ℕ} (sq : a.sqrt=a'.sqrt)
    (v : a-a.sqrt^2+(2*a.sqrt+1)*c=a'-a'.sqrt^2+(2*a'.sqrt+1)*c') :
    a=a' ∧ c=c' := by
  have b (x : ℕ) : x-x.sqrt^2<2*x.sqrt+1 := by
    have hi := Nat.lt_succ_sqrt' x
    rw [Nat.succ_eq_add_one] at hi
    nlinarith only [Nat.sub_add_cancel (Nat.sqrt_le' x),hi]
  have l := Nat.sqrt_le' a
  have l' := Nat.sqrt_le' a'
  have r := b a
  have r' := b a'
  rw [←sq] at l' r' v
  have eq : c=c' := by
    rcases lt_trichotomy c c' with h|h|h
    · have t := Nat.mul_le_mul_left (2*a.sqrt+1) (show c+1≤c' from h)
      rw [mul_add,mul_one] at t
      omega
    · exact h
    · have t := Nat.mul_le_mul_left (2*a.sqrt+1) (show c'+1≤c from h)
      rw [mul_add,mul_one] at t
      omega
  rw [eq] at v
  exact ⟨by omega,eq⟩

lemma height_from_offset {i k e h w T s : ℕ}
    (big : T^2≤k) (up : w≤3*k)
    (sq : h^2+w=2*(k+i)*e+e^2)
    (lo : 3≤e) (sb : s^2≤e) :
    T*s≤h := by
  have kp := Nat.mul_le_mul_left k lo
  have z := Nat.mul_le_mul big sb
  have t : (T*s)^2 ≤ h^2 := by
    nlinarith only [z,kp,up,sq,Nat.zero_le (i*e),Nat.zero_le (e^2)]
  simpa using Nat.sqrt_le_sqrt t

lemma same_gap {h v i j k e w y D H : ℕ}
    (lo : D≤h) (p : i≤j) (a : w≤y) (eb : 2*e≤H)
    (x : h^2+w=2*(k+i)*e+e^2) (u : v^2+y=2*(k+j)*e+e^2)
    (near : H*j+y<H*i+w+D) :
    h=v := by
  have dt : 2*e*j+H*i≤2*e*i+H*j := by
    have t := Nat.mul_le_mul_right (j-i) eb
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at t
    have t₁ := Nat.mul_le_mul_left (2*e) p
    have t₂ := Nat.mul_le_mul_left H p
    omega
  have low := Nat.mul_le_mul_left (2*e) p
  have z := Nat.mul_le_mul_left H p
  rcases lt_trichotomy h v with less|eq|gt
  · have q := Nat.pow_le_pow_left (show h+1≤v from less) 2
    nlinarith only [dt,a,x,u,q,near,lo,Nat.zero_le h]
  · exact eq
  · have q := Nat.mul_le_mul_right h (show v+1≤h from gt)
    have q' := Nat.mul_le_mul_left v gt.le
    nlinarith only [q,q',x,u,low,z,near,lo]

lemma clock_close {i j B D H w y : ℕ} (pp : 0<D) (b : B≤H*i+w)
    (c : (H*i+w-B)/D=(H*j+y-B)/D) :
    H*j+y < H*i+w+D := by
  have v := Nat.div_mul_le_self (H*i+w-B) D
  have l := Nat.mod_lt (H*j+y-B) pp
  have m := Nat.mod_add_div (H*j+y-B) D
  rw [c,mul_comm] at v
  omega

lemma pair_order {i j k H T s : ℕ} {e w h : ℕ → ℕ}
    (p : i≤j)
    (we : w i≤w j)
    (big : T^2≤k) (w₀ : w i≤3*k) (w₁ : w (i+1)≤3*k)
    (near : H*j+w j<H*i+w i+T*s)
    (a : e i=e j) (b : e (i+1)=e (j+1))
    (lo : 3≤e i) (lo' : 3≤e (i+1)) (c : 2*e i≤H) (c' : 2*e (i+1)≤H)
    (t : s^2≤e i) (t' : s^2≤e (i+1)) (ne : e i≠e (i+1))
    (x : (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (x' : (h (i+1))^2+w (i+1)=2*(k+(i+1))*e (i+1)+(e (i+1))^2)
    (y : (h j)^2+w j=2*(k+j)*e j+(e j)^2)
    (y' : (h (j+1))^2+w (j+1)=2*(k+(j+1))*e (j+1)+(e (j+1))^2)
    (r : w (i+1)+1=w i+2*e i) (q : w (j+1)+1=w j+2*e j) :
    i=j := by
  rw [←a] at y q
  rw [←b] at y'
  have near' : H*(j+1)+w (j+1)<H*(i+1)+w (i+1)+T*s := by
    rw [mul_add,mul_add]; omega
  have f := same_gap (height_from_offset big w₀ x lo t) p we c x y near
  have g := same_gap (height_from_offset big w₁ x' lo' t') (Nat.succ_le_succ p)
    (by omega) c' x' y' near'
  rw [←f] at y
  rw [←g] at y'
  by_contra bad
  apply mul_ne_zero (sub_ne_zero.mpr (show (i:ℤ)≠↑j by exact_mod_cast bad))
    (sub_ne_zero.mpr (show (e i:ℤ)≠↑(e (i+1)) by exact_mod_cast ne))
  zify at x x' y y' r q
  linarith only [x,x',y,y',r,q]

section
lemma pow_strict_nat {n : ℕ} (hx : 1<n) {i j : ℕ} (h : i < j) : n^i < n^j :=
  Nat.pow_lt_pow_right hx h

lemma pow_mono_nat {n : ℕ} (hx : n > 0) {i j : ℕ} (h : i ≤ j) : n^i ≤ n^j :=
  Nat.pow_le_pow_right hx h

lemma pow_grows_nat {n : ℕ} (hn : n ≠ 0) (a : ℕ) : a ≤ a ^ n := Nat.le_self_pow hn a

lemma pow_left_nat {n m : ℕ} (h : n ≤ m) (i : ℕ) : n^i ≤ m^i := Nat.pow_le_pow_left h i

/- Leibniz rule for divided differences on a grid, in recurrence form. -/
lemma square_diff {x : ℕ → ℝ} {d s : ℕ → ℕ → ℝ}
    (hs : ∀ i n : ℕ, s i n = ∑ j∈range (n+1), d i j * d (i+j) (n-j))
    (hd : ∀ i n : ℕ, i+n<4 → (x (i+n+1)-x i)*d i (n+1)=d (i+1) n-d i n) :
    ∀ i n : ℕ, i+n<4 → (x (i+n+1)-x i)*s i (n+1)=s (i+1) n-s i n := by
  intro i n lt
  rw [hs,hs,hs,mul_sum]
  let f (j : ℕ) := (x (i+j)-x i)*(d i j*d (i+j) (n+1-j))
  let g (j : ℕ) := (x (i+n+1)-x (i+j))*(d i j*d (i+j) (n+1-j))
  have a (j : ℕ) : (x (i+n+1)-x i)*(d i j*d (i+j) (n+1-j))=f j+g j := by
    unfold f g
    ring
  simp only [a,sum_add_distrib]
  have z : f 0=0 := by simp [f]
  have w : g (n+1)=0 := by simp [g,Nat.add_assoc]
  rw [sum_range_succ' f, sum_range_succ g,z,w,add_zero,add_zero,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j hj
  have q := mem_range.mp hj
  unfold f g
  rw [show n+1-(j+1)=n-j by omega,show n+1-j=n-j+1 by omega,
    show i+(j+1)=i+j+1 by omega,show i+1+j=i+j+1 by omega]
  have h := hd i j (by omega)
  have k := hd (i+j) (n-j) (by omega)
  rw [show i+j+(n-j)+1=i+n+1 by omega] at k
  linear_combination d (i+j+1) (n-j)*h + d i j*k

/- The sign of the fourth divided difference is stable under a small perturbation of the square. -/
lemma first_box {x v s : ℝ} (vl : 2≤v) (vu : v≤6) (lo : 1 ≤ s) (hi : s≤3) (e : v*x=s) :
    1/6≤x ∧ x≤2 := by
  have xp : 0<x := pos_of_mul_pos_right (by linarith : 0<v*x) (by linarith)
  constructor <;> nlinarith

lemma second_box {x v s y z : ℝ} (vl : 2≤v) (vu : v≤6)
    (lo : -1/10000000 ≤ s) (hi : s≤1/10000000)
    (u : 1/6≤y ∧ y≤2) (w : 1/6≤z ∧ z≤2) (e : v*x+y*z=s) :
    -3≤x ∧ x≤ -1/300 := by
  have h : 1/6*(1/6)≤y*z := by gcongr <;> linarith
  have t : y*z≤2*2 := by gcongr <;> linarith
  have xn : x<0 := neg_of_mul_neg_right (by linarith : v*x<0) (by linarith)
  constructor <;> nlinarith only [vl,vu,lo,hi,h,t,xn,e]

lemma third_box {x v s y z u w : ℝ} (vl : 2≤v) (vu : v≤6)
    (lo : -1/10000000 ≤ s) (hi : s≤1/10000000)
    (a : 1/6≤y ∧ y≤2) (b : -3≤z ∧ z≤ -1/300)
    (c : -3≤u ∧ u≤ -1/300) (d : 1/6≤w ∧ w≤2) (e : v*x+y*z+u*w=s) :
    1/10000≤x ∧ x≤10 := by
  have h : 1/6*(1/300)≤y*(-z) := by gcongr <;> linarith
  have t : y*(-z)≤2*3 := by gcongr <;> linarith
  have p : 1/300*(1/6)≤(-u)*w := by gcongr <;> linarith
  have q : (-u)*w≤3*2 := by gcongr <;> linarith
  have xp : 0<x := pos_of_mul_pos_right (by linarith : 0<v*x) (by linarith)
  constructor <;> nlinarith only [vl,vu,lo,hi,h,t,p,q,xp,e]

lemma fourth_box {x v s y z u w a b : ℝ} (vl : 2≤v)
    (lo : -1/10000000 ≤ s) (hi : s≤1/10000000)
    (c : 1/6≤y ∧ y≤2) (d : 1/10000≤z ∧ z≤10)
    (f : -3≤u ∧ u≤ -1/300) (g : -3≤w ∧ w≤ -1/300)
    (j : 1/10000≤a ∧ a≤10) (k : 1/6≤b ∧ b≤2) (e : v*x+y*z+u*w+a*b=s) :
    -100≤x ∧ x<0 := by
  have l : 1/6*(1/10000)≤y*z := by gcongr <;> linarith
  have t : y*z≤2*10 := by gcongr <;> linarith
  have p : 0≤(-u)*(-w) := mul_nonneg (by linarith) (by linarith)
  have q : (-u)*(-w)≤3*3 := by gcongr <;> linarith
  have r : 0≤a*b := mul_nonneg (by linarith) (by linarith)
  have m : a*b≤10*2 := by gcongr <;> linarith
  have xn : x<0 := neg_of_mul_neg_right (by linarith : v*x<0) (by linarith)
  exact ⟨by nlinarith only [vl,lo,hi,l,t,p,q,r,m,xn,e],xn⟩

/- Assemble estimates for four successive differences from estimates on the square. -/
lemma control {d s : ℕ → ℕ → ℝ}
    (hs : ∀ i n : ℕ, s i n = ∑ j∈range (n+1), d i j * d (i+j) (n-j))
    (zero : ∀ i≤4, 1≤d i 0 ∧ d i 0≤3)
    (one : ∀ i≤3, 1 ≤ s i 1 ∧ s i 1≤3)
    (small : ∀ i n : ℕ, 2≤n → i+n≤4 → -1/10000000 ≤ s i n ∧ s i n≤1/10000000) :
    -100≤d 0 4 ∧ d 0 4<0 := by
  have l (i j : ℕ) (hi : i≤4) (hj : j≤4) : 2≤d i 0+d j 0 ∧ d i 0+d j 0≤6 :=
    ⟨by linarith only [zero i hi,zero j hj],by linarith only [zero i hi,zero j hj]⟩
  have a (i : ℕ) (hi : i≤3) : 1/6≤d i 1 ∧ d i 1≤2 := by
    have h := hs i 1
    norm_num [sum_range_succ] at h
    have p := l i (i+1) (by omega) (by omega)
    exact first_box p.1 p.2 (one i hi).1 (one i hi).2 (by linarith only [h])
  have b (i : ℕ) (hi : i≤2) : -3≤d i 2 ∧ d i 2≤ -1/300 := by
    have h := hs i 2
    norm_num [sum_range_succ] at h
    have p := l i (i+2) (by omega) (by omega)
    have g := small i 2 le_rfl (by omega)
    exact second_box p.1 p.2 g.1 g.2 (a i (by omega)) (a (i+1) (by omega)) (by linarith only [h])
  have c (i : ℕ) (hi : i≤1) : 1/10000≤d i 3 ∧ d i 3≤10 := by
    have h := hs i 3
    norm_num [sum_range_succ] at h
    have p := l i (i+3) (by omega) (by omega)
    have g := small i 3 (by decide) (by omega)
    exact third_box p.1 p.2 g.1 g.2 (a i (by omega)) (b (i+1) (by omega))
      (b i (by omega)) (a (i+2) (by omega)) (by linarith only [h])
  have h := hs 0 4
  norm_num [sum_range_succ] at h
  have p := l 0 4 (by decide) le_rfl
  have g := small 0 4 (by decide) le_rfl
  exact fourth_box p.1 g.1 g.2 (a 0 (by decide)) (c 1 le_rfl) (b 0 (by decide)) (b 2 le_rfl)
    (c 0 (by decide)) (a 3 le_rfl) (by linarith only [h])

/- A uniform perturbation estimate up to order four on separated nodes. -/
lemma propagated {x : ℕ → ℝ} {s t : ℕ → ℕ → ℝ} {g E : ℝ}
    (gp : 0<g) (gu : g≤1) (lim : 1600000000*E≤g^4) (ep : 0≤E)
    (sep : ∀ i n : ℕ, i+n<4 → g≤x (i+n+1)-x i)
    (hs : ∀ i n : ℕ, i+n<4 → (x (i+n+1)-x i)*s i (n+1)=s (i+1) n-s i n)
    (ht : ∀ i n : ℕ, i+n<4 → (x (i+n+1)-x i)*t i (n+1)=t (i+1) n-t i n)
    (base : ∀ i≤4, |s i 0-t i 0|≤E) :
    ∀ i n : ℕ, i+n≤4 → |s i n-t i n|≤1/100000000 := by
  have grow (n i : ℕ) (h : i+n≤4) : |s i n-t i n| *g^n≤2^n*E := by
    induction n generalizing i with
    | zero => simpa using base i h
    | succ n ih =>
      have l := sep i n (by omega)
      have e : (x (i+n+1)-x i)*(s i (n+1)-t i (n+1)) =
          (s (i+1) n-t (i+1) n)-(s i n-t i n) := by
        rw [mul_sub,hs _ _ (by omega),ht _ _ (by omega)]
        ring
      rw [pow_succ',←mul_assoc,mul_comm _ g,pow_succ (2:ℝ) n]
      calc
        _ ≤ (x (i+n+1)-x i)*|s i (n+1)-t i (n+1)| *g^n := by gcongr
        _ = |(s (i+1) n-t (i+1) n)-(s i n-t i n)| *g^n := by
          rw [←e,abs_mul,abs_of_pos (gp.trans_le l)]
        _ ≤ (|s (i+1) n-t (i+1) n|+|s i n-t i n|)*g^n :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ ≤ _ := by rw [add_mul]; linarith only [ih (i+1) (by omega),ih i (by omega)]
  intro i n h
  have gg : g^4≤g^n := pow_le_pow_of_le_one gp.le gu (by omega)
  have two : (2:ℝ)^n≤16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (show n≤4 by omega)).trans_eq (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0<g^n by positivity)
  linarith only [grow n i h,lim,gg,mul_le_mul_of_nonneg_right two ep]

lemma quadratic {x : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {g E a c : ℝ}
    (gp : 0<g) (gu : g≤1) (lim : 1600000000*E≤g^4) (ep : 0≤E)
    (ap : 0≤a) (au : a≤1/100000000)
    (rg : ∀ i≤4, 1≤x i ∧ x i≤2)
    (sep : ∀ i n : ℕ, i+n<4 → g≤x (i+n+1)-x i)
    (hs : ∀ i n : ℕ, i+n<4 → (x (i+n+1)-x i)*s i (n+1)=s (i+1) n-s i n)
    (base : ∀ i≤4, |s i 0-(a*(x i)^2+2*x i+c)|≤E) :
    (∀ i≤3, 1 ≤ s i 1 ∧ s i 1≤3) ∧
    ∀ i n : ℕ, 2≤n → i+n≤4 → -1/10000000 ≤ s i n ∧ s i n≤1/10000000 := by
  let t := fun (i n : ℕ) => if n=0 then a*(x i)^2+2*x i+c else if n=1 then
    a*(x (i+1)+x i)+2 else if n=2 then a else 0
  have ht (i n : ℕ) (h : i+n<4) : (x (i+n+1)-x i)*t i (n+1)=t (i+1) n-t i n := by
    have : n≤3 := by omega
    interval_cases n <;> norm_num [t,←Nat.add_assoc] <;> ring
  have u := propagated gp gu lim ep sep hs ht base
  constructor
  · intro i hi
    have b := abs_le.mp (u i 1 (by omega))
    norm_num [t] at b
    have d := rg i (by omega)
    have f := rg (i+1) (by omega)
    constructor <;> nlinarith
  intro i n nl nt
  have b := abs_le.mp (u i n nt)
  simp only [t,if_neg (show n≠0 by omega),if_neg (show n≠1 by omega)] at b
  split_ifs at b <;> constructor <;> linarith

/- Clear the denominators of a divided difference with each node difference used once. -/
lemma vand_left {b : ℕ → ℤ} {v : ℕ → ℕ → ℤ} (base : ∀ i, v i 0=1)
    (right : ∀ i n, v i (n+1)=v i n * ∏ j∈range (n+1), (b (i+n+1)-b (i+j))) :
    ∀ i n, v i (n+1)=v (i+1) n * ∏ j∈range (n+1), (b (i+j+1)-b i) := by
  intro i n
  induction n with
  | zero => simp [right,base]
  | succ n ih =>
    rw [right i (n+1),ih,prod_range_succ' (fun j => b (i+(n+1)+1)-b (i+j)),
      right (i+1) n,prod_range_succ (fun j => b (i+j+1)-b i) (n+1)]
    have p : (∏ j∈range (n+1), (b (i+(n+1)+1)-b (i+(j+1)))) =
        ∏ j∈range (n+1), (b (i+1+n+1)-b (i+1+j)) := by
      refine prod_congr rfl ?_
      intro j _
      rw [show i+(n+1)+1=i+1+n+1 by omega,show i+(j+1)=i+1+j by omega]
    rw [p]
    ac_rfl

lemma clear {b : ℕ → ℤ} {g : ℕ → ℕ → ℝ} {v : ℕ → ℕ → ℤ}
    (base : ∀ i, v i 0=1)
    (right : ∀ i n, v i (n+1)=v i n * ∏ j∈range (n+1), (b (i+n+1)-b (i+j)))
    (z : ∀ i≤4, ∃ u : ℤ, (u:ℝ)=g i 0)
    (eq : ∀ i n : ℕ, i+n<4 → ((b (i+n+1):ℝ)-b i)*g i (n+1)=g (i+1) n-g i n) :
    ∀ i n : ℕ, i+n≤4 → ∃ u : ℤ, (u:ℝ)=(v i n:ℝ)*g i n := by
  have left := vand_left base right
  intro i n
  induction n generalizing i with
  | zero => intro h; simpa [base] using z i h
  | succ n ih =>
    intro h
    obtain ⟨l,hl⟩ := ih i (by omega)
    obtain ⟨r,hr⟩ := ih (i+1) (by omega)
    let A := ∏ j∈range n, (b (i+j+1)-b i)
    let B := ∏ j∈range n, (b (i+n+1)-b (i+(j+1)))
    have a : v i (n+1)=v (i+1) n*A*(b (i+n+1)-b i) := by
      rw [left,prod_range_succ]; dsimp [A]; ring
    have b' : v i (n+1)=v i n*B*(b (i+n+1)-b i) := by
      rw [right,prod_range_succ']; dsimp [B]; ring
    by_cases same : b (i+n+1)=b i
    · refine ⟨0,?_⟩
      simp [a,same]
    have m : v (i+1) n*A=v i n*B := mul_right_cancel₀ (sub_ne_zero.mpr same) (a.symm.trans b')
    have mr := congrArg (fun u : ℤ => (u:ℝ)) m
    simp only [Int.cast_mul] at mr
    refine ⟨r*A-l*B,?_⟩
    rw [a, Int.cast_sub, Int.cast_mul, Int.cast_mul, hr,hl]
    push_cast
    rw [mul_assoc ((v (i+1) n:ℝ)*A),eq i n (by omega)]
    linear_combination g i n*mr

/- A nonzero fourth divided difference on five integral points is large after clearing the ten differences. -/
lemma nonzero_size {b : ℕ → ℤ} {g : ℕ → ℕ → ℝ} {L : ℝ}
    (size : ∀ i j : ℕ, i<j → j≤4 → 0<(b j:ℝ)-b i ∧ (b j:ℝ)-b i≤L)
    (z : ∀ i≤4, ∃ u : ℤ, (u:ℝ)=g i 0)
    (eq : ∀ i n : ℕ, i+n<4 → ((b (i+n+1):ℝ)-b i)*g i (n+1)=g (i+1) n-g i n)
    (neg : g 0 4<0) : 1≤L^10*(-g 0 4) := by
  let v (i n : ℕ) := ∏ t∈range n, ∏ j∈range (t+1), (b (i+t+1)-b (i+j))
  have base (i : ℕ) : v i 0=1 := by simp [v]
  have right (i n : ℕ) : v i (n+1)=v i n*∏ j∈range (n+1), (b (i+n+1)-b (i+j)) := by
    dsimp [v]; rw [prod_range_succ]
  obtain ⟨a,ha⟩ := clear base right z eq 0 4 le_rfl
  have bounds : 0<(v 0 4:ℝ) ∧ (v 0 4:ℝ)≤L^10 := by
    dsimp [v]
    push_cast
    constructor
    · refine prod_pos ?_
      intro i hi
      refine prod_pos ?_
      intro j hj
      exact (size _ _ (by have := mem_range.mp hj; omega) (by have := mem_range.mp hi; omega)).1
    calc
      _ ≤ ∏ i∈range 4, ∏ _j∈range (i+1), L := by
        refine prod_le_prod ?_ ?_
        · intro i hi
          refine prod_nonneg ?_
          intro j hj
          exact (size _ _ (by have := mem_range.mp hj; omega) (by have := mem_range.mp hi; omega)).1.le
        intro i hi
        refine prod_le_prod ?_ ?_
        · intro j hj
          exact (size _ _ (by have := mem_range.mp hj; omega) (by have := mem_range.mp hi; omega)).1.le
        intro j hj
        exact (size _ _ (by have := mem_range.mp hj; omega) (by have := mem_range.mp hi; omega)).2
      _ = L^10 := by simp [prod_range_succ]; ring
  have an : a<0 := by exact_mod_cast (show (a:ℝ)<0 from ha.trans_lt (mul_neg_of_pos_of_neg bounds.1 neg))
  have q : 1≤ -(a:ℝ) := by exact_mod_cast (by omega : 1≤ -a)
  rw [ha,←mul_neg] at q
  exact q.trans (mul_le_mul_of_nonneg_right bounds.2 (by linarith))

lemma no_small {b : ℕ → ℤ} {d : ℕ → ℕ → ℝ} {L H B : ℝ}
    (hp : 0<H) (bp : 0<B) (tiny : L^10*H*100<B^4)
    (size : ∀ i j : ℕ, i<j → j≤4 → 0<(b j:ℝ)-b i ∧ (b j:ℝ)-b i≤L)
    (base : ∀ i≤4, ∃ u : ℤ, (u:ℝ)=H*d i 0)
    (eq : ∀ i n : ℕ, i+n<4 → ((b (i+n+1):ℝ)/B-b i/B)*d i (n+1)=d (i+1) n-d i n)
    (band : -100≤d 0 4 ∧ d 0 4<0) : False := by
  let f (i n : ℕ) := H*d i n/B^n
  have z (i : ℕ) (hi : i≤4) : ∃ u : ℤ, (u:ℝ)=f i 0 := by simpa [f] using base i hi
  have e (i n : ℕ) (hi : i+n<4) : ((b (i+n+1):ℝ)-b i)*f i (n+1)=f (i+1) n-f i n := by
    have a := eq i n hi
    dsimp [f]
    rw [pow_succ,←sub_div,←mul_sub,←a]
    field_simp
  have n : f 0 4<0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp band.2) (by positivity)
  have h := nonzero_size size z e n
  dsimp [f] at h
  rw [←neg_div,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
  linarith only [tiny,h,mul_le_mul_of_nonneg_left band.1 (by positivity : 0≤L^10*H)]

/- An integer obstruction from five approximate square roots on an irregular grid. -/
theorem five {b h : ℕ → ℤ} {R L H B a c E : ℝ}
    (hp : 0<H) (bp : 0<B) (rp : 0<R) (rt : R≤B)
    (tiny : L^10*H*100<B^4) (lim : 1600000000*E≤(R/B)^4) (ep : 0≤E)
    (ap : 0≤a) (au : a≤1/100000000)
    (rg : ∀ i≤4, 1≤(b i:ℝ)/B ∧ (b i:ℝ)/B≤2)
    (hg : ∀ i≤4, 1≤(h i:ℝ)/H ∧ (h i:ℝ)/H≤3)
    (size : ∀ i j : ℕ, i<j → j≤4 → R≤(b j:ℝ)-b i ∧ (b j:ℝ)-b i≤L)
    (base : ∀ i≤4, |((h i:ℝ)/H)^2-(a*((b i:ℝ)/B)^2+2*((b i:ℝ)/B)+c)|≤E) :
    False := by
  let x (i : ℕ) := (b i:ℝ)/B
  have sep (i n : ℕ) (t : i+n<4) : R/B≤x (i+n+1)-x i := by
    dsimp [x]
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (size _ _ (by omega) t).1 bp.le
  let u : ℕ → ℕ → ℝ := Nat.rec (motive:=fun _ => ℕ → ℝ) (fun i => (h i:ℝ)/H)
    (fun n r i => (r (i+1)-r i)/(x (i+n+1)-x i))
  let d (i n : ℕ) := u n i
  have start (i : ℕ) : d i 0 = (h i:ℝ)/H := rfl
  have hd (i n : ℕ) (t : i+n<4) : (x (i+n+1)-x i)*d i (n+1)=d (i+1) n-d i n := by
    change _*((d (i+1) n-d i n)/_)=_
    exact mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by positivity) (sep i n t)))
  let s (i n : ℕ) := ∑ j∈range (n+1), d i j*d (i+j) (n-j)
  have hs (i n : ℕ) : s i n = ∑ j∈range (n+1), d i j*d (i+j) (n-j) := rfl
  have hz (i : ℕ) : s i 0=((h i:ℝ)/H)^2 := by simp [s,start,sq]
  have p := quadratic (c:=c) (by positivity) ((div_le_one bp).mpr rt) lim ep ap au rg sep
    (square_diff hs hd) (fun i hi => by rw [hz]; exact base i hi)
  have band := control hs hg p.1 p.2
  apply no_small hp bp tiny _ _ hd band
  · intro i j l t
    exact ⟨rp.trans_le (size _ _ l t).1,(size _ _ l t).2⟩
  intro i _
  exact ⟨h i,(mul_div_cancel₀ _ hp.ne').symm⟩

/- Scale comparisons for the five-point obstruction. -/
open Real

lemma five_scales {U B k : ℝ} (up : 10^10≤U) (bl : U^940≤B) (bt : B≤U^1000)
    (kl : U^4950≤k) (kt : k≤U^5000) :
    let H := √(k*B)
    (U^77)^10*H*100<B^4 ∧ 1600000000*(U^2000/(k*B))≤(U^22/B)^4 ∧ B/k≤1/100000000 := by
  intro H
  have u : 1<U := by linarith
  have bp : 0<B := lt_of_lt_of_le (by positivity) bl
  have kp : 0<k := lt_of_lt_of_le (by positivity) kl
  have h : H^2=k*B := sq_sqrt (by positivity)
  refine ⟨?_,?_,?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,h]
    calc
      _ = 10000*U^1540*k*B := by ring
      _ ≤ U*U^1540*U^5000*B := by gcongr; linarith
      _ = U^6541*B := by ring
      _ < U^6580*B := by gcongr; norm_num
      _ = (U^940)^7*B := by ring
      _ ≤ B^7*B := by gcongr
      _ = (B^4)^2 := by ring
  · field_simp
    calc
      _ ≤ U*U^1912*(U^1000)^3 := by gcongr; linarith
      _ = U^4913 := by ring
      _ ≤ k := (pow_le_pow_right₀ u.le (by decide)).trans kl
  rw [div_le_div_iff₀ kp (by norm_num),one_mul]
  calc
    _ ≤ U^1000*U := by gcongr; linarith
    _ = U^1001 := by ring
    _ ≤ k := (pow_le_pow_right₀ u.le (by decide)).trans kl

lemma gap_size {k B H b h C w : ℝ} (kp : 0<k) (bl : 4≤B) (bk : B≤k)
    (coef : H^2=k*B) (hp : 0<H) (bg : B≤b) (bt : b≤2*B) (hg : 0≤h)
    (abs : |C|≤k) (wp : 0≤w) (wt : w≤2*k) (sq : h^2=b^2+2*k*b-w-C) :
    1≤h/H ∧ h/H≤3 := by
  have c := abs_le.mp abs
  rw [le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ hg
    nlinarith only [sq,coef,c,wt,mul_le_mul_of_nonneg_left bg kp.le,
      mul_le_mul_of_nonneg_left bl kp.le,sq_nonneg b,kp]
  apply le_of_sq_le_sq _ (by positivity)
  have top : b^2≤(2*B)^2 := by gcongr; linarith
  nlinarith only [top,mul_le_mul_of_nonneg_left bk (by positivity : 0≤B),sq,coef,c,wp,
    mul_le_mul_of_nonneg_left bt kp.le,mul_le_mul_of_nonneg_left bl kp.le,kp]

/- Five well-separated integer offsets cannot lie in a single short interval and intercept bin. -/
open Real
set_option maxHeartbeats 800000 in
theorem five_box {U k w : ℕ} {b h : ℕ → ℕ} {C : ℕ → ℤ}
    (up : 10^10≤U) (kl : U^4950≤k) (kt : k≤U^5000) (wt : w≤2*k)
    (bl : U^940≤b 0) (bt : b 0≤U^1000)
    (sep : ∀ i j : ℕ, i<j → j≤4 → b i+U^22≤b j ∧ b j≤b i+U^77)
    (ci : ∀ i≤4, |C i|≤(k:ℤ))
    (near : ∀ i≤4, |C i-C 0|≤(U:ℤ)^2000)
    (eq : ∀ i≤4, (h i:ℤ)^2=(b i:ℤ)^2+2*(k:ℤ)*b i-w-C i) : False := by
  let B := (b 0:ℝ)
  let H := √((k:ℝ)*B)
  let X (i : ℕ) := (b i:ℤ)
  let Y (i : ℕ) := (h i:ℤ)
  have u : (10:ℝ)^10≤U := by exact_mod_cast up
  have u' : (1:ℝ)≤U := by linarith
  have l : (U:ℝ)^940≤B := by unfold B; exact_mod_cast bl
  have t : B≤(U:ℝ)^1000 := by unfold B; exact_mod_cast bt
  have m : (U:ℝ)^4950≤k := by exact_mod_cast kl
  have kp : (0:ℝ)<k := lt_of_lt_of_le (by positivity) m
  have bp : 0<B := lt_of_lt_of_le (by positivity) l
  have hp : 0<H := by unfold H; positivity
  have hq : H^2=(k:ℝ)*B := sq_sqrt (by positivity)
  have uB : (U:ℝ)^77≤B := (pow_le_pow_right₀ u' (by decide)).trans l
  have size (i j : ℕ) (lt : i<j) (jt : j≤4) :
      (U:ℝ)^22≤(X j:ℝ)-X i ∧ (X j:ℝ)-X i≤(U:ℝ)^77 := by
    unfold X; push_cast
    rw [le_sub_iff_add_le',sub_le_iff_le_add']
    exact_mod_cast sep i j lt jt
  have band (i : ℕ) (hi : i≤4) : B≤(X i:ℝ) ∧ (X i:ℝ)≤2*B := by
    have z : (X 0:ℝ)=B := by simp [B,X]
    rcases Nat.eq_zero_or_pos i with rfl|p
    · rw [z]; constructor <;> linarith
    have q := size 0 i p hi
    constructor <;> linarith [show (0:ℝ)≤(U:ℝ)^22 by positivity]
  have sq (i : ℕ) (hi : i≤4) :
      (Y i:ℝ)^2=(X i:ℝ)^2+2*(k:ℝ)*X i-w-C i := by
    unfold Y X; exact_mod_cast eq i hi
  obtain ⟨a,c,d⟩ := five_scales u l t m (by exact_mod_cast kt)
  refine five (c:= -((w:ℝ)+C 0)/((k:ℝ)*B)) (h:=Y) hp bp (by positivity)
    ((pow_le_pow_right₀ u' (by decide)).trans uB) a c (by positivity) (by positivity) d ?_ ?_ size ?_
  · intro i hi
    rw [le_div_iff₀ bp,one_mul,div_le_iff₀ bp]
    exact band i hi
  · intro i hi
    have b4 : 4≤B := (by linarith : (4:ℝ)≤U).trans ((le_self_pow₀ u' (by decide)).trans l)
    have q := band i hi
    apply gap_size kp b4 (t.trans ((pow_le_pow_right₀ u' (by decide)).trans m)) hq hp q.1 q.2
      (by simp [Y]) _ (by positivity) (by exact_mod_cast wt) (sq i hi)
    exact_mod_cast ci i hi
  intro i hi
  rw [div_pow,sq i hi,hq]
  have p : (X i:ℝ)^2+2*(k:ℝ)*X i-w-C i =
      ((X i:ℝ)^2+2*(k:ℝ)*X i-w-C 0) + ((C 0:ℝ)-C i) := by ring
  rw [p,add_div,show ((X i:ℝ)^2+2*(k:ℝ)*X i-w-C 0)/((k:ℝ)*B) =
    B/k*((X i:ℝ)/B)^2+2*((X i:ℝ)/B)+ -((w:ℝ)+C 0)/((k:ℝ)*B) by field_simp; ring,
    add_sub_cancel_left,abs_div,abs_of_pos (by positivity : 0<(k:ℝ)*B),abs_sub_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast near i hi) (by positivity)

/- Take a separated sample of offsets from one cell of the rectangular partition. -/
lemma ordered (s : Finset ℕ) :
    ∃ f : ℕ → ℕ, (∀ i < s.card, f i∈s) ∧
      (∀ i j : ℕ, i≤j → j < s.card → f i + (j-i)≤f j) := by
  let e := s.orderEmbOfFin rfl
  let f (i : ℕ) := if p : i < s.card then e ⟨i,p⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro i hi
    dsimp [f]; rw [dif_pos hi]; exact orderEmbOfFin_mem _ _ _
  intro i j le
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    intro hj
    have h : f j < f (j+1) := by
      dsimp [f]
      rw [dif_pos (show j < s.card by omega),dif_pos hj]
      exact e.strictMono (show (⟨j,_⟩:Fin s.card)<⟨j+1,_⟩ from Fin.mk_lt_mk.mpr (by omega))
    have := ih (by omega)
    omega

lemma sample {s : Finset ℕ} {R : ℕ} (q : 4*R < s.card) :
    ∃ b : ℕ → ℕ, (∀ i≤4, b i∈s) ∧ (∀ i j : ℕ, i<j → j≤4 → b i+R≤b j) := by
  obtain ⟨f,h,k⟩ := ordered s
  refine ⟨fun i => f (i*R),fun i hi => h _ ((Nat.mul_le_mul_right R hi).trans_lt q),?_⟩
  intro i j ij lt
  have lo : i*R+R≤j*R := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right R (Nat.succ_le_of_lt ij)
  have hi := (Nat.mul_le_mul_right R lt).trans_lt q
  exact (Nat.add_le_add_left (by omega : R≤j*R-i*R) _).trans (k (i*R) (j*R) (by omega) hi)

lemma cell {U k w : ℕ} {S : Finset ℕ} {h : ℕ → ℕ} {C : ℕ → ℤ}
    (up : 10^10≤U) (kl : U^4950≤k) (kt : k≤U^5000) (wt : w≤2*k)
    (bd : ∀ b∈S, U^940≤b ∧ b≤U^1000 ∧ |C b|≤(k:ℤ) ∧
      (h b:ℤ)^2=(b:ℤ)^2+2*(k:ℤ)*b-w-C b)
    (box : ∀ i∈S, ∀ j∈S, j ≤ i+U^77 ∧ |C j-C i|≤(U:ℤ)^2000) :
    S.card≤4*U^22 := by
  by_contra! big
  obtain ⟨b,m,s⟩ := sample big
  have z := m 0 (by decide)
  have p := bd _ z
  exact five_box (b:=b) (h:=fun i => h (b i)) (C:=fun i => C (b i)) up kl kt wt p.1 p.2.1
    (fun i j l r => ⟨s i j l r,(box _ (m i (by omega)) _ (m j r)).1⟩)
    (fun i hi => (bd _ (m i hi)).2.2.1) (fun i hi => (box _ z _ (m i hi)).2)
    (fun i hi => (bd _ (m i hi)).2.2.2)

/- Count the real roots at which one of the intercept thresholds can be crossed. -/
open Polynomial

section
variable {K : Type*} [Field K]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos44.erdos_44.R1.H1.lean#L2415-L2417 (via LTS Wiki)
private theorem card_roots_toFinset_le [DecidableEq K] (p : K[X]) {D : ℕ} (h : p.natDegree ≤ D) :
    p.roots.toFinset.card ≤ D :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h)

end

lemma threshold_roots {P Q : ℝ[X]} {D : ℕ} (pd : P.natDegree≤D) (qd : Q.natDegree≤D)
    (F : ℕ → ℝ) (N : ℕ) :
    ∃ Z : Finset ℝ, Z.card≤N*(D+D) ∧
      ∀ j<N, ∀ a b y z : ℝ, a<b → Q.eval a≠0 → Q.eval b≠0 →
        P.eval a=Q.eval a*y → P.eval b=Q.eval b*z →
        (y<F j ∧ F j<z ∨ z<F j ∧ F j<y) → ∃ t∈Z, a<t ∧ t<b := by
  classical
  let T (j : ℕ) := (P-C (F j)*Q)*Q
  refine ⟨(range N).biUnion (fun j => (T j).roots.toFinset),?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j∈range N, (D+D) := by
        refine sum_le_sum ?_
        intro j _
        apply card_roots_toFinset_le
        exact natDegree_mul_le.trans (Nat.add_le_add
          ((natDegree_sub_le _ _).trans (max_le pd ((natDegree_C_mul_le _ _).trans qd))) qd)
      _ = N*(D+D) := by simp
  intro j hj a b y z ab qa qb pa pb cross
  have a' : (T j).eval a=(y-F j)*(Q.eval a)^2 := by simp [T,pa]; ring
  have b' : (T j).eval b=(z-F j)*(Q.eval b)^2 := by simp [T,pb]; ring
  have sig : (T j).eval a<0 ∧ 0<(T j).eval b ∨ (T j).eval b<0 ∧ 0<(T j).eval a := by
    rw [a',b']
    have p := sq_pos_of_ne_zero qa
    have q := sq_pos_of_ne_zero qb
    rcases cross with h|h
    · exact Or.inl ⟨mul_neg_of_neg_of_pos (sub_neg.mpr h.1) p,mul_pos (sub_pos.mpr h.2) q⟩
    exact Or.inr ⟨mul_neg_of_neg_of_pos (sub_neg.mpr h.1) q,mul_pos (sub_pos.mpr h.2) p⟩
  have non : T j ≠ 0 := by intro e; simp [e] at sig
  have r : (0:ℝ) ∈ (fun x => (T j).eval x) '' Set.Ioo a b := by
    rcases sig with s|s
    · exact intermediate_value_Ioo ab.le (T j).continuous.continuousOn s
    exact intermediate_value_Ioo' ab.le (T j).continuous.continuousOn s
  obtain ⟨t,ht,zt⟩ := r
  exact ⟨t,mem_biUnion.mpr ⟨j,mem_range.mpr hj,Multiset.mem_toFinset.mpr
    ((mem_roots non).mpr zt)⟩,ht⟩

lemma exceptional_card {Q : ℝ[X]} {D : ℕ} {S : Finset ℕ} (qn : Q≠0) (qd : Q.natDegree≤D)
    (h : ∀ i∈S, Q.eval (i:ℝ)=0) : S.card≤D := by
  classical
  apply le_trans _ (card_roots_toFinset_le Q qd)
  apply card_le_card_of_injOn (fun i : ℕ => (i:ℝ))
  · intro i hi; exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (h _ hi))
  exact fun i _ j _ eq => Nat.cast_injective eq

/- Interleave spatial bins with polynomial roots to keep each fiber in a single cell. -/
open Polynomial

lemma between {u v : ℤ} {M W J : ℕ} (mp : 0<M) (q : 2*W≤J*M)
    (l : -(W:ℤ)≤u) (r : v≤(W:ℤ)) (far : u+(M:ℤ)<v) :
    ∃ j<J+1, (u:ℝ)< ((j*M:ℕ):ℝ)-W-1/2 ∧ ((j*M:ℕ):ℝ)-W-1/2 < v := by
  let t := (u+W).toNat
  let j := t/M+1
  have cast : (t:ℤ)=u+W := Int.toNat_of_nonneg (by omega)
  have d := Nat.div_add_mod t M
  rw [mul_comm M] at d
  have p := Nat.mod_lt t mp
  have val : j*M = t/M*M+M := by unfold j; ring
  have a : t<j*M := by omega
  have b : (↑(j*M):ℤ)<v+W := by omega
  have e : j≤J := le_of_mul_le_mul_right (show j*M≤J*M by omega) mp
  have low : (u:ℝ)+(W:ℝ)+1 ≤ ((j*M:ℕ):ℝ) := by exact_mod_cast (show u+(W:ℤ)+1≤↑(j*M) by omega)
  have hi : ((j*M:ℕ):ℝ)<(v:ℝ)+W := by exact_mod_cast b
  exact ⟨j,by omega,by linarith,by linarith⟩

lemma bins {P Q : ℝ[X]} {D L M W J T : ℕ} {S : Finset ℕ} {v : ℕ → ℤ}
    (pd : P.natDegree≤D) (qd : Q.natDegree≤D)
    (lp : 0<L) (mp : 0<M) (q : 2*W≤J*M)
    (bd : ∀ i∈S, i≤T*L ∧ |v i|≤(W:ℤ) ∧ Q.eval (i:ℝ)≠0 ∧ P.eval (i:ℝ)=Q.eval (i:ℝ)*v i) :
    ∃ f : ℕ → ℕ, (∀ i∈S, f i<T+(J+1)*(D+D)+1) ∧
      (∀ i∈S, ∀ j∈S, f i=f j → j ≤ i+L ∧ |v j-v i|≤(M:ℤ)) := by
  classical
  let F := fun j : ℕ => ((j*M:ℕ):ℝ)-W-1/2
  obtain ⟨Z,zc,sep⟩ := threshold_roots pd qd F (J+1)
  let r := fun i : ℕ => Z.filter (fun t => t<(i:ℝ))
  let f := fun i : ℕ => i/L+(r i).card
  have diff (i j : ℕ) (hi : i∈S) (hj : j∈S) (lt : i<j) (eq : f i=f j) :
      j ≤ i+L ∧ |v j-v i|≤(M:ℤ) := by
    have sub : r i⊆r j := by
      intro t ht
      have q' := mem_filter.mp ht
      exact mem_filter.mpr ⟨q'.1,q'.2.trans (by exact_mod_cast lt)⟩
    have le := card_le_card sub
    have u := Nat.div_le_div_right (c:=L) lt.le
    unfold f at eq
    have d : i/L=j/L := by omega
    have same : r i=r j := eq_of_subset_of_card_le sub (by omega)
    have left : j ≤ i+L := by
      have g := Nat.div_add_mod j L
      rw [←d] at g
      have := Nat.mod_lt j lp
      have := Nat.div_add_mod i L
      omega
    refine ⟨left,?_⟩
    by_contra! far
    obtain ⟨_,vi,ai,bi⟩ := bd i hi
    obtain ⟨_,vj,aj,bj⟩ := bd j hj
    rw [abs_le] at vi vj
    have ex : ∃ m<J+1, ((v i:ℝ)<F m ∧ F m<v j ∨ (v j:ℝ)<F m ∧ F m<v i) := by
      rcases lt_abs.mp far with p|p
      · obtain ⟨m,hm,g⟩ := between mp q vi.1 vj.2 (by omega)
        exact ⟨m,hm,Or.inl g⟩
      obtain ⟨m,hm,g⟩ := between mp q vj.1 vi.2 (by omega)
      exact ⟨m,hm,Or.inr g⟩
    obtain ⟨m,hm,g⟩ := ex
    obtain ⟨t,ht,e,y⟩ := sep m hm i j _ _ (by exact_mod_cast lt) ai aj bi bj g
    have v' : t∈r j := mem_filter.mpr ⟨ht,y⟩
    rw [←same] at v'
    exact e.not_ge (mem_filter.mp v').2.le
  refine ⟨f,?_,?_⟩
  · intro i hi
    have z := (card_le_card (filter_subset (fun t => t<(i:ℝ)) Z)).trans zc
    have a := (Nat.div_le_div_right (c:=L) (bd i hi).1).trans (Nat.mul_div_cancel _ lp).le
    dsimp [f,r]; omega
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|rfl|l
  · exact diff i j hi hj l eq
  · simp
  exact ⟨by omega,by rw [abs_sub_comm]; exact (diff j i hj hi l eq.symm).2⟩

/- Few offsets from a large near-square can lie on a low-degree rational graph. -/
open Polynomial

theorem rational_labels {U k w : ℕ} {S : Finset ℕ} {h : ℕ → ℕ} {v : ℕ → ℤ}
    (up : 10^10≤U) (kl : U^4950≤k) (kt : k≤U^5000) (wt : w≤2*k)
    (bd : ∀ b∈S, U^940≤b ∧ b≤U^1000 ∧ |v b|≤(U:ℤ)^2921 ∧
      (h b:ℤ)^2=(b:ℤ)^2+2*(k:ℤ)*b-w-v b)
    (P Q : ℝ[X]) (pd : P.natDegree≤50) (qd : Q.natDegree≤50)
    (qn : Q≠0) (graph : ∀ b∈S, P.eval (b:ℝ)=Q.eval (b:ℝ)*v b) :
    S.card≤U^946 := by
  classical
  let A := S.filter fun b : ℕ => Q.eval (b:ℝ)=0
  let B := S.filter fun b : ℕ => ¬Q.eval (b:ℝ)=0
  have s : A.card+B.card=S.card := card_filter_add_card_filter_not (fun b : ℕ => Q.eval (b:ℝ)=0)
  have a : A.card≤50 := exceptional_card qn qd (fun _ j => (mem_filter.mp j).2)
  have u : 0<U := by omega
  have g : (U:ℤ)^2921≤k := by exact_mod_cast (pow_mono_nat u (by decide : 2921≤4950)).trans kl
  obtain ⟨f,cover,close⟩ := bins (S:=B) (v:=v) (L:=U^77) (M:=U^2000) (W:=U^2921)
    (T:=U^923) (J:=2*U^921) pd qd (by positivity) (by positivity) (by ring_nf; exact le_rfl)
    (by
      intro i hi
      obtain ⟨iS,qi⟩ := mem_filter.mp hi
      have p := bd _ iS
      exact ⟨p.2.1.trans_eq (by ring),by exact_mod_cast p.2.2.1,qi,graph _ iS⟩)
  have cap : B.card ≤ 4*U^22*(U^923+(2*U^921+1)*(50+50)+1) := by
    apply le_trans (card_le_mul_card_image_of_maps_to (fun i hi => mem_range.mpr (cover i hi)) (4*U^22) ?_)
    · rw [card_range]
    intro j _
    apply cell (C:=v) (h:=h) up kl kt wt
    · intro b hb
      obtain ⟨l,r,c,t⟩ := bd b (mem_filter.mp (mem_filter.mp hb).1).1
      exact ⟨l,r,c.trans g,t⟩
    intro b hb c hc
    obtain ⟨bB,bf⟩ := mem_filter.mp hb
    obtain ⟨cB,cf⟩ := mem_filter.mp hc
    simpa only [Nat.cast_pow] using close b bB c cB (bf.trans cf.symm)
  have scale : U^923+(2*U^921+1)*(50+50)+1 ≤ 500*U^923 := by
    have q := pow_mono_nat u (by decide : 921≤923)
    have p : 0<U^923 := by positivity
    omega
  have r := Nat.mul_le_mul_left (4*U^22) scale
  have t : 2050*U^945≤U^946 :=
    (Nat.mul_le_mul_right _ (by omega : 2050≤U)).trans_eq (by ring)
  have p : 0<U^945 := by positivity
  nlinarith only [p,t,r,a,s,cap]

/- A small integer null vector for six moment equations in fifty unknowns. -/
lemma six_box {B A J : ℕ} (space : 50*B*A≤J) (room : (2*J+1)^6<B^50)
    (r : (Fin 3 × Bool) → Fin 50 → ℤ) (bd : ∀ i j, |r i j|≤(A:ℤ)) :
    ∃ w : Fin 50 → ℤ, (∃ j, w j≠0) ∧ (∀ j, |w j|≤(B:ℤ)) ∧
      ∀ i, ∑ j, w j*r i j=0 := by
  let f (x : Fin 50 → Fin B) (i : Fin 3 × Bool) := ∑ j, ((x j).val:ℤ)*r i j
  have val (x i) : |f x i|≤(J:ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin 50, (B:ℤ)*A := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤(x j).val)]
        exact mul_le_mul (by exact_mod_cast (x j).isLt.le) (bd i j) (abs_nonneg _) (by positivity)
      _ = 50*(B:ℤ)*A := by simp [mul_assoc]
      _ ≤ J := by exact_mod_cast space
  let F (x : Fin 50 → Fin B) (i : Fin 3 × Bool) : Fin (2*J+1) :=
    ⟨(f x i+J).toNat,by have := abs_le.mp (val x i); omega⟩
  have sz : Fintype.card ((Fin 3 × Bool) → Fin (2*J+1)) <
      Fintype.card (Fin 50 → Fin B) := by simpa [Fintype.card_fun] using room
  obtain ⟨x,y,n,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F sz
  refine ⟨fun j => ((x j).val:ℤ)-(y j).val,?_,?_,?_⟩
  · by_contra! all
    apply n; funext j
    exact Fin.ext (by have := all j; omega)
  · intro j
    have := (x j).isLt
    have := (y j).isLt
    change |((x j).val:ℤ)-(y j).val|≤(B:ℤ)
    rw [abs_le]; omega
  intro i
  have h := congrArg Fin.val (congrFun eq i)
  change (f x i+J).toNat=(f y i+J).toNat at h
  have same : f x i=f y i := by
    have a := abs_le.mp (val x i)
    have b := abs_le.mp (val y i)
    omega
  simp only [sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr same

lemma moments {U : ℕ} (up : 10^10≤U) (u c : Fin 50 → ℤ)
    (us : ∀ j, |u j|≤(U:ℤ)^80) (cs : ∀ j, |c j|≤(U:ℤ)^2921) :
    ∃ w : Fin 50 → ℤ, (∃ j, w j≠0) ∧ (∀ j, |w j|≤(U:ℤ)^480) ∧
      ∀ i : ℕ, i≤2 → (∑ j, w j*(u j)^i)=0 ∧ ∑ j, w j*(u j)^i*c j=0 := by
  have l : 1<U := by omega
  have t : (1:ℤ)≤U := by omega
  have a : 50*U^480*U^3081≤U^3600 := by
    calc
      _ ≤ U*U^480*U^3081 := by gcongr; omega
      _ = U^3562 := by ring
      _ ≤ _ := pow_mono_nat (by omega) (by decide)
  have b : (2*U^3600+1)^6<(U^480)^50 := by
    have e : 2*U^3600+1≤U^3601 := by
      rw [pow_succ U 3600]
      have := Nat.mul_le_mul_left (U^3600) (by omega : 3≤U)
      have p : 0<U^3600 := by positivity
      omega
    apply lt_of_le_of_lt (pow_left_nat e 6)
    rw [←pow_mul,←pow_mul]; exact pow_strict_nat l (by decide)
  let r (i : Fin 3 × Bool) (j : Fin 50) := (u j)^i.1.val * if i.2 then c j else 1
  have size (i j) : |r i j|≤(↑(U^3081:ℕ):ℤ) := by
    dsimp [r]
    rw [abs_mul,abs_pow]
    have v : |if i.2 then c j else (1:ℤ)|≤(U:ℤ)^2921 := by
      split
      · exact cs _
      rw [abs_one]; exact one_le_pow₀ t
    have w : |u j|^i.1.val≤((U:ℤ)^80)^2 :=
      (pow_le_pow_left₀ (abs_nonneg _) (us j) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ t) (by omega))
    exact (mul_le_mul w v (abs_nonneg _) (by positivity)).trans_eq (by ring)
  obtain ⟨w,n,g,h⟩ := six_box a b r size
  refine ⟨w,n,by simpa only [Nat.cast_pow] using g,?_⟩
  intro i hi
  exact ⟨by simpa [r] using h (⟨i,by omega⟩,false),
    by simpa [r,mul_assoc] using h (⟨i,by omega⟩,true)⟩

/- The exact integer slopes satisfy a linear dependence for every far common neighbor. -/
lemma elimination {u c w t : Fin 50 → ℤ} {D E : ℤ}
    (zero : ∀ i : ℕ, i≤2 → (∑ j, w j*(u j)^i)=0 ∧ ∑ j, w j*(u j)^i*c j=0)
    (line : ∀ j, (D-u j)*t j=c j-E) :
    D^3*(∑ j, w j*t j) = ∑ j, w j*(u j)^3*t j := by
  have kill (i : ℕ) (hi : i≤2) : ∑ j, w j*(u j)^i*(c j-E)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,(zero i hi).1,(zero i hi).2,zero_mul,sub_zero]
  have one (j) :
      D^3*(w j*t j) = w j*(u j)^3*t j +
        (D^2*(w j*(u j)^0*(c j-E))+D*(w j*(u j)^1*(c j-E))+w j*(u j)^2*(c j-E)) := by
    rw [←line]; ring
  rw [mul_sum]
  simp only [one,sum_add_distrib,←mul_sum,kill 0 (by decide),kill 1 (by decide),kill 2 le_rfl]
  ring

lemma cancel_far {U : ℕ} {u c w t : Fin 50 → ℤ} {D E : ℤ}
    (up : 10^10≤U) (far : (U:ℤ)^900≤|D|)
    (us : ∀ j, |u j|≤(U:ℤ)^80) (ws : ∀ j, |w j|≤(U:ℤ)^480)
    (ts : ∀ j, |t j|≤(U:ℤ)^1921)
    (zero : ∀ i : ℕ, i≤2 → (∑ j, w j*(u j)^i)=0 ∧ ∑ j, w j*(u j)^i*c j=0)
    (line : ∀ j, (D-u j)*t j=c j-E) : ∑ j, w j*t j=0 := by
  have u1 : (1:ℤ)<U := by omega
  have n : |∑ j, w j*(u j)^3*t j| < |D|^3 := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _j : Fin 50, (U:ℤ)^480*((U:ℤ)^80)^3*(U:ℤ)^1921 := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_mul,abs_pow]
        gcongr
        · exact ws j
        · exact us j
        · exact ts j
      _ = 50*((U:ℤ)^480*((U:ℤ)^80)^3*(U:ℤ)^1921) := by simp
      _ ≤ (U:ℤ)*((U:ℤ)^480*((U:ℤ)^80)^3*(U:ℤ)^1921) := by gcongr; omega
      _ = (U:ℤ)^2642 := by ring
      _ < (U:ℤ)^2700 := pow_lt_pow_right₀ u1 (by decide)
      _ = ((U:ℤ)^900)^3 := by ring
      _ ≤ |D|^3 := by gcongr
  rw [←elimination zero line,abs_mul,abs_pow] at n
  by_contra ne
  have g : (1:ℤ)≤|∑ j, w j*t j| := by exact Int.add_one_le_iff.mpr (abs_pos.mpr ne)
  exact n.not_ge (by simpa using mul_le_mul_of_nonneg_left g (by positivity : 0≤|D|^3))

/- Interpolation turns the common linear dependence of the slopes into a rational graph. -/
open Polynomial

theorem interpolated {a c w : Fin 50 → ℝ} (inj : Function.Injective a) (nz : ∃ i, w i≠0) :
    ∃ P Q : ℝ[X], P.natDegree≤50 ∧ Q.natDegree≤50 ∧ Q≠0 ∧
      ∀ b y : ℝ, ∀ t : Fin 50 → ℝ, (∀ i, (b-a i)*t i=c i-y) → (∑ i, w i*t i)=0 →
        P.eval b=Q.eval b*y := by
  classical
  let f (i : Fin 50) := X-C (a i)
  let L (i : Fin 50) := ∏ j∈univ.erase i, f j
  let T (u : Fin 50 → ℝ) := ∑ i, C (u i)*L i
  have deg (u) : (T u).natDegree≤50 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _j∈(univ.erase i), (1:ℕ) := sum_le_sum (fun j _ => by simp [f])
      _ ≤ 50 := by simp
  have ev (u : Fin 50 → ℝ) (b : ℝ) :
      (T u).eval b=∑ i, u i*(L i).eval b := by
    simp only [T,eval_finsetSum,eval_mul,eval_C]
  have evL (b) (i) : (L i).eval b=∏ j∈univ.erase i, (b-a j) := by
    simp only [L,f,eval_prod,eval_sub,eval_X,eval_C]
  refine ⟨T (fun i => w i*c i),T w,deg _,deg _,?_,?_⟩
  · obtain ⟨i,p⟩ := nz
    have vi : (T w).eval (a i)≠0 := by
      rw [ev,sum_eq_single i]
      · apply mul_ne_zero p
        rw [evL]
        exact prod_ne_zero_iff.mpr (fun j hj =>
          sub_ne_zero.mpr (inj.ne (ne_of_mem_erase hj).symm))
      · intro j _ ne
        rw [evL,prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ i⟩) (sub_self (a i)),mul_zero]
      exact fun m => (m (mem_univ i)).elim
    intro z
    simp [z] at vi
  intro b y t line dep
  apply sub_eq_zero.mp
  rw [ev,ev,sum_mul,←sum_sub_distrib]
  calc
    _ = ∑ i, w i*t i*(∏ j, (b-a j)) := by
      refine sum_congr rfl ?_
      intro i _
      rw [evL,←prod_erase_mul univ (fun j => b-a j) (mem_univ i)]
      linear_combination -(w i*(∏ j∈univ.erase i, (b-a j))) * line i
    _ = 0 := by rw [←sum_mul,dep,zero_mul]

/- Bound the number of remote targets simultaneously joined to fifty clustered sources by integer slopes. -/
theorem common {U k w : ℕ} {S : Finset ℕ} {h : ℕ → ℕ} {v : ℕ → ℤ}
    (up : 10^10≤U) (kl : U^4950≤k) (kt : k≤U^5000) (wt : w≤2*k)
    (bd : ∀ b∈S, U^940≤b ∧ b≤U^1000 ∧ |v b|≤(U:ℤ)^2921 ∧
      (h b:ℤ)^2=(b:ℤ)^2+2*(k:ℤ)*b-w-v b)
    (a : Fin 50 → ℕ) (inj : Function.Injective a)
    (cluster : ∀ j, |(a j:ℤ)-a 0|≤(U:ℤ)^80)
    (cap : ∀ j, |v (a j)|≤(U:ℤ)^2921)
    (edges : ∀ b∈S, ∀ j, (U:ℤ)^900≤|(b:ℤ)-a j| ∧
      ∃ t : ℤ, |t|≤(U:ℤ)^1921 ∧ ((b:ℤ)-a j)*t=v (a j)-v b-1) :
    S.card≤U^946 := by
  let u := fun j => (a j:ℤ)-a 0
  let c := fun j => v (a j)
  obtain ⟨r,nz,rp,zero⟩ := moments up u c cluster cap
  have ai : Function.Injective (fun j => (a j:ℝ)) := fun i j eq => inj (Nat.cast_injective eq)
  have nz' : ∃ i, (r i:ℝ)≠0 := by
    obtain ⟨i,e⟩ := nz
    exact ⟨i,by exact_mod_cast e⟩
  obtain ⟨P,Q,pd,qd,qn,F⟩ := interpolated (c:=fun j => (c j:ℝ)-1) ai nz'
  apply rational_labels up kl kt wt bd P Q pd qd qn
  intro b hb
  have e := edges b hb
  choose t tmax teq using fun j => (e j).2
  have line (j) : (((b:ℤ)-a 0)-u j)*t j=c j-(v b+1) := by
    dsimp [u,c]
    rw [show ((b:ℤ)-a 0)-((a j:ℤ)-a 0)=(b:ℤ)-a j by ring,teq]
    ring
  have s := cancel_far up (e 0).1 cluster rp tmax zero line
  apply F _ _ (fun j => (t j:ℝ))
  · intro i
    have h' : ((b:ℤ)-a i)*t i=c i-1-v b := by rw [teq]; unfold c; ring
    exact_mod_cast h'
  exact_mod_cast s

/- Estimate the bipartite incidence count by the common neighborhoods of small subsets. -/
lemma trim {A : Finset ℕ} {d m : ℕ} (f : ℕ → ℕ) (cap : ∀ i∈A, f i ≤ m) :
    ∑ i∈A, f i≤A.card*d+(A.filter fun i => d≤f i).card*m := by
  calc
    _ ≤ ∑ i∈A, (d+if d≤f i then m else 0) := by
      apply sum_le_sum
      intro i hi
      have := cap i hi
      split <;> omega
    _ = _ := by rw [sum_add_distrib,←sum_filter]; simp

lemma bipartite {A B : Finset ℕ} {G : Finset (ℕ × ℕ)} {D R : ℕ}
    (high : ∀ a∈A, D≤(B.filter fun b => (a,b)∈G).card)
    (few : ∀ T ⊆ A, T.card=50 → ∀ V ⊆ B, (∀ b∈V, ∀ a∈T, (a,b)∈G) → V.card≤R) :
    A.card*D≤B.card*50+A.card^50*R*A.card := by
  classical
  let f (b : ℕ) := (A.filter fun a => (a,b)∈G).card
  let W := B.filter fun b => 50≤f b
  let s (T : Finset ℕ) := B.filter fun b => ∀ a∈T, (a,b)∈G
  have cover : W⊆(A.powersetCard 50).biUnion s := by
    intro b hb
    obtain ⟨h,m⟩ := mem_filter.mp hb
    obtain ⟨T,t,c⟩ := exists_subset_card_eq m
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨t.trans (filter_subset _ _),c⟩,
      mem_filter.mpr ⟨h,fun _ ha => (mem_filter.mp (t ha)).2⟩⟩
  have size : W.card≤A.card^50*R := by
    apply (card_le_card cover).trans
    apply (card_biUnion_le_card_mul _ _ R ?_).trans
    · rw [card_powersetCard]; exact Nat.mul_le_mul_right R (Nat.choose_le_pow _ _)
    intro T h
    obtain ⟨t,c⟩ := mem_powersetCard.mp h
    exact few T t c (s T) (filter_subset _ _) (fun _ hb => (mem_filter.mp hb).2)
  calc
    _ = ∑ _a∈A, D := by simp
    _ ≤ ∑ a∈A, (B.filter fun b => (a,b)∈G).card := sum_le_sum high
    _ = ∑ b∈B, f b := by simp only [f,card_filter]; rw [sum_comm]
    _ ≤ B.card*50+W.card*A.card := trim f (fun _ _ => card_filter_le _ _)
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _

/- Small common neighborhoods prohibit many high degree rows in a short interval. -/
lemma spread {S : Finset ℕ} {G : Finset (ℕ × ℕ)} {D R M L K : ℕ}
    (lp : 0<L) (cut : ∀ a∈S, a≤K*L) (bins : (K+1)*M≤D)
    (large : S.card*50+M^50*R*M<M*D)
    (few : ∀ T ⊆ S, T.card=50 → (∀ i∈T, ∀ j∈T, |(i:ℤ)-j|≤(L:ℤ)) →
      ∀ V ⊆ S, (∀ b∈V, ∀ a∈T, (a,b)∈G) → V.card≤R) :
    ∑ a∈S, (S.filter fun b => (a,b)∈G).card ≤ 2*S.card*D := by
  let f (a : ℕ) := (S.filter fun b => (a,b)∈G).card
  let H := S.filter fun a => D≤f a
  have thin : H.card≤D := by
    by_contra! many
    have loc : ∀ a∈H, a/L ∈ range (K+1) := by
      intro a h
      have := cut a (mem_filter.mp h).1
      rw [mem_range,Nat.div_lt_iff_lt_mul lp,add_mul,one_mul]; omega
    obtain ⟨i,_,m⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to loc
      (show (range (K+1)).card*M<H.card by rw [card_range]; exact bins.trans_lt many)
    obtain ⟨A,sub,c⟩ := exists_subset_card_eq m.le
    have h := bipartite (A:=A) (B:=S) (G:=G) (D:=D) (R:=R)
      (fun _ ha => (mem_filter.mp (mem_filter.mp (sub ha)).1).2) (by
        intro T t w
        have mem (a) (ha : a∈T) : a∈S ∧ a/L=i := by
          obtain ⟨l,r⟩ := mem_filter.mp (sub (t ha))
          exact ⟨(mem_filter.mp l).1,r⟩
        apply few T (fun a h => (mem a h).1) w
        intro a ha b hb
        have e := (mem a ha).2.trans (mem b hb).2.symm
        have p := Nat.div_mul_le_self a L
        have q := Nat.lt_div_mul_add (a:=a) lp
        rw [e] at p q
        have := Nat.lt_div_mul_add (a:=b) lp
        have := Nat.div_mul_le_self b L
        rw [abs_le]; omega)
    rw [c] at h
    exact large.not_ge h
  calc
    _ ≤ S.card*D+H.card*S.card := trim f (fun _ _ => card_filter_le _ _)
    _ ≤ S.card*D+D*S.card := Nat.add_le_add_left (Nat.mul_le_mul_right _ thin) _
    _ = _ := by ring

lemma edges {S : Finset ℕ} {G : Finset (ℕ × ℕ)} (sub : G⊆S ×ˢ S) :
    G.card=∑ a∈S, (S.filter fun b => (a,b)∈G).card := by
  have t : ((S ×ˢ S).filter fun y => y∈G)=G := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp fun hy => sub hy)
  calc
    _ = ((S ×ˢ S).filter fun y => y∈G).card := congrArg Finset.card t.symm
    _ = _ := by simp only [card_filter,sum_product]

/- Choose the cluster size and degree thresholds with a power saving over all ordered pairs. -/
set_option maxHeartbeats 650000 in
lemma exponents {X U n : ℕ} (xp : 10^10≤X) (defU : U=X^100)
    (sz : n≤22*U^960) :
    (U^920+1)*X^11 ≤ X^95990 ∧
    n*50+(X^11)^50*U^946*X^11<X^11*X^95990 ∧
    2*n*X^95990 ≤ 44*X^191990 := by
  subst U
  have x : 0<X := by omega
  have h1 : 0<X^92000 := by positivity
  have h2 : ((X^100)^920+1)≤X^92001 := by
    rw [←pow_mul,show 100*920=92000 by decide,pow_succ X 92000]
    have := Nat.mul_le_mul_left (X^92000) (show 2≤X by omega)
    omega
  have h3 : (X^11)^50*(X^100)^946*X^11≤X^96000 := by
    calc
      _ = X^95161 := by ring
      _ ≤ _ := pow_mono_nat x (by decide)
  have h4 : n≤22*X^96000 := by rwa [←pow_mul,show 100*960=96000 by decide] at sz
  refine ⟨(Nat.mul_le_mul_right _ h2).trans ?_,?_,?_⟩
  · rw [←pow_add]; exact pow_mono_nat x (by decide)
  · rw [←pow_add,show 11+95990=96001 by decide,pow_succ X 96000]
    have := Nat.mul_lt_mul_of_pos_left (show 1101<X by omega) (by positivity : 0<X^96000)
    omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h4)).trans_eq (by ring)

theorem far {X U k w : ℕ} {G : Finset (ℕ × ℕ)} {S : Finset ℕ} {h : ℕ → ℕ} {v : ℕ → ℤ}
    (xp : 10^10≤X) (defU : U=X^100)
    (kl : U^4950≤k) (kt : k≤U^5000) (wt : w≤2*k)
    (sz : S.card≤22*U^960) (sub : G⊆S ×ˢ S)
    (bd : ∀ b∈S, U^940≤b ∧ b≤U^1000 ∧ |v b|≤(U:ℤ)^2921 ∧
      (h b:ℤ)^2=(b:ℤ)^2+2*(k:ℤ)*b-w-v b)
    (slope : ∀ a b, (a,b)∈G → (U:ℤ)^900≤|(b:ℤ)-a| ∧
      ∃ t : ℤ, |t|≤(U:ℤ)^1921 ∧ ((b:ℤ)-a)*t=v a-v b-1) :
    G.card ≤ 44*X^191990 := by
  have up : 10^10≤U := by rw [defU]; exact xp.trans (pow_grows_nat (by decide) X)
  have u : 0<U := by omega
  obtain ⟨bins,large,finish⟩ := exponents xp defU sz
  rw [edges sub]
  apply le_trans _ finish
  apply spread (by positivity : 0<U^80) (fun a ha => (bd a ha).2.1.trans_eq (by ring)) bins large
  intro T subT cardT cluster V subV e
  let f := T.orderEmbOfFin cardT
  have mem (i) : f i∈T := orderEmbOfFin_mem _ _ _
  exact common up kl kt wt (fun b hb => bd b (subV hb)) f f.injective
    (fun j => by simpa using cluster _ (mem j) _ (mem 0))
    (fun j => (bd _ (subT (mem j))).2.2.1) (fun b hb j => slope _ _ (e b hb _ (mem j)))

/- Move the fourth derivative range by multiplying the phase by an integer. -/
lemma region_low {x k U w : ℝ} (up : 100000≤U) (kl : U^247≤k)
    (wp : 0≤w) (wm : w≤2*k) (xl : U^48≤x) (xt : x≤U^50) :
    let d := k^2+w
    let z := (x+k)^2-d
    let A := 3*d*(4*(x+k)^2+d)
    k*U^48≤z ∧ z≤3*k*U^50 ∧ k^4≤A ∧ A≤200*k^4 := by
  intro d z A
  have u : 1≤U := by linarith
  have ko : 1≤k := (one_le_pow₀ u).trans kl
  have xo : 2≤x := (show 2≤U by linarith).trans ((le_self_pow₀ u (by decide)).trans xl)
  have xk := xt.trans ((pow_le_pow_right₀ u (by decide)).trans kl)
  have sq : k^2≤(x+k)^2 := by gcongr; linarith
  have sq' : (x+k)^2≤(2*k)^2 := by gcongr; linarith
  have dl : k^2≤d := by unfold d; linarith
  have dt : d≤3*k^2 := by unfold d; nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · unfold z d
    nlinarith only [mul_le_mul_of_nonneg_left xl (by positivity : 0≤k),wm,
      mul_le_mul_of_nonneg_left xo (by positivity : 0≤k),sq_nonneg x]
  · unfold z d
    nlinarith only [wp,mul_le_mul_of_nonneg_left xt (by positivity : 0≤k),
      mul_le_mul_of_nonneg_left xk (by positivity : 0≤x)]
  · calc
      k^4 ≤ 3*k^2*(4*k^2+k^2) := by nlinarith [sq_nonneg (k^2)]
      _ ≤ A := by unfold A; gcongr
  calc
    A ≤ 3*(3*k^2)*(4*(2*k)^2+3*k^2) := by unfold A d; unfold d at dt; gcongr
    _ ≤ 200*k^4 := by nlinarith [sq_nonneg (k^2)]

open Real

lemma scaled_derivative {U k z A Z : ℝ} (up : 100000≤U) (kp : 0<k) (p : 0<Z)
    (kl : 2187*U^248≤k*Z^2) (kt : 40000*k*Z^2≤U^252)
    (l : k*U^48≤z) (t : z≤3*k*U^50) (a : k^4≤A) (b : A≤200*k^4) :
    1/U^51≤Z*(A/√z^7) ∧ Z*(A/√z^7) ≤ U^9*(1/U^51) := by
  have u : 1≤U := by linarith
  have zp : 0<z := lt_of_lt_of_le (by positivity) l
  have ap : 0<A := lt_of_lt_of_le (by positivity) a
  have h : (√z^7)^2=z^7 := by rw [←pow_mul,mul_comm 7,pow_mul,sq_sqrt zp.le]
  rw [←mul_div_assoc]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [h]
    calc
      z^7 ≤ (3*k*U^50)^7 := by gcongr
      _ = 2187*U^248*(k^7*U^102) := by ring
      _ ≤ k*Z^2*(k^7*U^102) := by gcongr
      _ = (Z*k^4*U^51)^2 := by ring
      _ ≤ (Z*A*U^51)^2 := by gcongr
  rw [show U^9*(1/U^51)=1/U^42 by field_simp]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [h]
  calc
    (Z*A*U^42)^2 ≤ (Z*(200*k^4)*U^42)^2 := by gcongr
    _ = 40000*k*Z^2*(k^7*U^84) := by ring
    _ ≤ U^252*(k^7*U^84) := by gcongr
    _ = (k*U^48)^7 := by ring
    _ ≤ z^7 := by gcongr

/- Count near-integer values for the dilated hyperbola. -/
open Real

theorem dilation {U k w Z : ℕ} {t : Finset ℕ} (up : 100000≤U) (kl : U^247≤k) (zp : 0<Z)
    (lk : 2187*U^248≤k*Z^2) (tk : 40000*k*Z^2≤U^252)
    (wm : w≤2*k) (sub : t⊆Ico (U^48) (U^50))
    (near : ∀ n∈t, ∃ z : ℕ, 6*(U:ℝ)^2*|(Z:ℝ)*√((n+(k:ℝ))^2-((k:ℝ)^2+w))-z|≤1) :
    t.card≤20*U^48 := by
  let d := (k:ℝ)^2+w
  have ur : (100000:ℝ)≤U := by exact_mod_cast up
  have kr : (U:ℝ)^247≤k := by exact_mod_cast kl
  have kp : (0:ℝ)<k := lt_of_lt_of_le (by positivity) kr
  have reg (y : ℝ) (l : (↑(U^48:ℕ):ℝ)≤y) (r : y≤(↑(U^50:ℕ):ℝ)) :=
    region_low (k:=(k:ℝ)) (w:=(w:ℝ)) (x:=y) ur kr (by positivity) (by exact_mod_cast wm)
      (by simpa only [Nat.cast_pow] using l) (by simpa only [Nat.cast_pow] using r)
  have p (y : ℝ) (l : (↑(U^48:ℕ):ℝ)≤y) (r : y≤(↑(U^50:ℕ):ℝ)) :
      0<(y+k)^2-d := lt_of_lt_of_le (by positivity) (reg y l r).1
  apply sparse (fun y => (Z:ℝ)*√((y+k)^2-d)) (fun y => (Z:ℝ)*(-((y+k)/√((y+k)^2-d))))
    (fun y => (Z:ℝ)*(d/√((y+k)^2-d)^3)) (fun y => (Z:ℝ)*(-3*d*(y+k)/√((y+k)^2-d)^5))
    (fun y => (Z:ℝ)*(3*d*(4*(y+k)^2+d)/√((y+k)^2-d)^7)) (by omega) (Nat.sub_le _ _) sub near
    _ (fun y l r => (radical_second (p y l r)).const_mul _)
    (fun y l r => (radical_third (p y l r)).const_mul _)
    (fun y l r => (radical_fourth (p y l r)).const_mul _)
  · intro y l r
    obtain ⟨a,b,c,e'⟩ := reg y l r
    exact scaled_derivative ur kp (by positivity) (by exact_mod_cast lk) (by exact_mod_cast tk) a b c e'
  intro y l r
  simp only [mul_neg]
  exact ((radical_slope (p y l r)).const_mul (Z:ℝ)).fun_neg

/- Transfer an exact integer point to the dilated reference hyperbola. -/
open Real
lemma near_scaled {U Z z t W : ℝ} (up : 0<U) (zp : 0<Z) (p : 0<z) (tp : 0≤t)
    (l : (18*U^2*Z*W)^2≤z) (b : |z-t^2|≤3*W) : 6*U^2*|Z*√z-Z*t|≤1 := by
  have q := sqrt_pos.mpr p
  have g : 6*U^2*Z*(3*W)≤√z := by
    apply le_of_sq_le_sq _ q.le
    rw [sq_sqrt p.le,show 6*U^2*Z*(3*W)=18*U^2*Z*W by ring]
    exact l
  rw [←mul_sub,abs_mul,abs_of_pos zp,←mul_assoc]
  apply le_of_mul_le_mul_right _ (show 0<√z+t by positivity)
  rw [mul_assoc,← abs_of_pos (show 0<√z+t by positivity),←abs_mul,mul_comm (√z-t),←sq_sub_sq,sq_sqrt p.le,
    one_mul,abs_of_pos (show 0<√z+t by positivity)]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (g.trans (by linarith))

lemma moving_scaled {U k w n t i v Z N : ℕ} (up : 100000≤U) (kl : U^247≤k) (wm : w≤2*k)
    (zp : 0<Z) (budget : (18*U^2*Z*(U^50*N))^2≤k*U^48)
    (nl : U^48≤n) (nt : n≤U^50) (it : i≤N)
    (lb : w≤v) (ub : v≤w+U^50*N) (sq : t^2+v=2*(k+i)*n+n^2) :
    6*(U:ℝ)^2*|(Z:ℝ)*√((n+(k:ℝ))^2-((k:ℝ)^2+w))-↑(Z*t)|≤1 := by
  have ur : (100000:ℝ)≤U := by exact_mod_cast up
  have kr : (U:ℝ)^247≤k := by exact_mod_cast kl
  have kp : (0:ℝ)<k := lt_of_lt_of_le (by positivity) kr
  have zz := region_low (x:=(n:ℝ)) (w:=(w:ℝ)) ur kr (by positivity) (by exact_mod_cast wm)
    (by exact_mod_cast nl) (by exact_mod_cast nt)
  rw [Nat.cast_mul]
  apply near_scaled (W:=(U:ℝ)^50*N) (by positivity) (by positivity)
    (lt_of_lt_of_le (by positivity) zz.1) (by positivity) (le_trans (by exact_mod_cast budget) zz.1)
  have s : (t:ℝ)^2+v=2*((k:ℝ)+i)*n+(n:ℝ)^2 := by exact_mod_cast sq
  have l : (w:ℝ)≤v := by exact_mod_cast lb
  have a : (v:ℝ)≤(w:ℝ)+(U:ℝ)^50*N := by exact_mod_cast ub
  have m : (i:ℝ)*n≤(N:ℝ)*(U:ℝ)^50 := by exact_mod_cast Nat.mul_le_mul it nt
  rw [abs_le]
  constructor <;> linarith only [s,l,a,m,show (0:ℝ)≤(i:ℝ)*n by positivity,show (0:ℝ)≤(U:ℝ)^50*N by positivity]

/- Cover all bounded offsets by a sparse set using the counting kernel. -/
theorem offsets {e h w : ℕ → ℕ} {k U N Z : ℕ} (up : 100000≤U)
    (kl : U^247≤k) (zp : 0<Z)
    (lk : 2187*U^248≤k*Z^2) (tk : 40000*k*Z^2≤U^252)
    (small : (18*U^2*Z*(U^50*N))^2≤k*U^48)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^50*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2) :
    ∃ S : Finset ℕ, S.card ≤ 22*U^48 ∧ ∀ i<N, e i≤U^50 → e i∈S := by
  let t := (range N).image e ∩ Ico (U^48) (U^50)
  have cnt : t.card ≤ 20*U^48 := by
    apply dilation up kl zp lk tk start (inter_subset_right)
    intro n hn
    obtain ⟨l,r⟩ := mem_inter.mp hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp l
    have it := mem_range.mp hi
    obtain ⟨nl,nt⟩ := mem_Ico.mp r
    refine ⟨Z*h i,moving_scaled up kl start zp small nl nt.le (i:=i) it.le (mono (Nat.zero_le i)) ?_ (sq i it)⟩
    exact (mono it.le).trans budget
  refine ⟨insert (U^50) (range (U^48)∪t),?_,?_⟩
  · have u : 1≤U^48 := Nat.one_le_pow _ _ (by omega)
    have bound := card_union_le (range (U^48)) t
    rw [card_range] at bound
    exact (card_insert_le _ _).trans (by omega)
  intro i hi ie
  rw [mem_insert,mem_union,mem_range]
  rcases ie.eq_or_lt with eq|lt
  · exact Or.inl eq
  rcases lt_or_ge (e i) (U^48) with l|l
  · exact Or.inr (Or.inl l)
  exact Or.inr (Or.inr (mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,
    mem_Ico.mpr ⟨l,lt⟩⟩))

lemma scales {X k N : ℕ} (xp : 10^16≤X) (kl : X^495992≤k) (kt : k≤X^496000)
    (sn : N=2400000*X^191990) :
    let Y := X^2000
    let Z := 100*X^4
    Y^247≤k ∧ 2187*Y^248≤k*Z^2 ∧ 40000*k*Z^2≤Y^252 ∧
    (18*Y^2*Z*(Y^50*N))^2≤k*Y^48 := by
  intro Y Z
  have x : 0<X := by omega
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [Y]; rw [←pow_mul]
    exact (pow_mono_nat x (by decide)).trans kl
  · calc
      2187*Y^248 ≤ 10000*Y^248 := Nat.mul_le_mul_right _ (by decide)
      _ = X^495992*Z^2 := by dsimp [Y,Z]; ring
      _ ≤ k*Z^2 := Nat.mul_le_mul_right _ kl
  · calc
      40000*k*Z^2 ≤ 40000*X^496000*Z^2 := by gcongr
      _ = 400000000*X^496008 := by dsimp [Z]; ring
      _ ≤ X*X^496008 := by gcongr; omega
      _ = X^496009 := by ring
      _ ≤ Y^252 := by dsimp [Y]; rw [←pow_mul]; exact pow_mono_nat x (by decide)
  calc
    (18*Y^2*Z*(Y^50*N))^2 = 4320000000^2*X^591988 := by rw [sn]; dsimp [Y,Z]; ring
    _ ≤ X^2*X^591988 := by gcongr; omega
    _ = X^591990 := by ring
    _ ≤ X^591992 := pow_mono_nat x (by decide)
    _ = X^495992*Y^48 := by dsimp [Y]; ring
    _ ≤ k*Y^48 := Nat.mul_le_mul_right _ kl

lemma support {e h w : ℕ → ℕ} {k U X N : ℕ} (xp : 10^16≤X) (defU : U=X^100)
    (kl : X^495992≤k) (kt : k≤X^496000) (sn : N=2400000*X^191990)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^1000*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2) :
    ∃ S : Finset ℕ, S.card ≤ 22*U^960 ∧ ∀ i<N, e i≤U^1000 → e i∈S := by
  have a : 100000≤X^2000 := (by omega : 100000≤X).trans (pow_grows_nat (by decide) _)
  obtain ⟨b,c,d,f⟩ := scales xp kl kt sn
  have r : U^1000=(X^2000)^50 := by rw [defU]; ring
  have t : U^960=(X^2000)^48 := by rw [defU]; ring
  rw [r,t]; rw [r] at budget
  exact offsets a b (by positivity) c d f start mono budget sq

/- Count all pairs containing one small label, including those with zero time bin. -/

set_option maxHeartbeats 800000 in
lemma small {G S : Finset ℕ} {V : ℕ} (vp : 0<V)
    (a b c : ℕ → ℕ)
    (bounds : ∀ i∈G, 0<a i ∧ a i∈S ∧ 0<b i ∧ b i∈S ∧ min (a i) (b i)≤V^2 ∧ c i*(min (a i) (b i)).sqrt≤V)
    (uniq : ∀ i∈G, ∀ j∈G, a i=a j → b i=b j → c i=c j → i=j) :
    G.card ≤ 572*S.card*V^2 := by
  let m := fun i => min (a i) (b i)
  let k := fun i => max (a i) (b i)
  let o := fun i => if a i≤b i then (0:ℕ) else 1
  let f := fun i => (o i,k i,(m i).sqrt,m i-(m i).sqrt^2+(2*(m i).sqrt+1)*c i)
  have inj : Set.InjOn f (↑G) := by
    intro i hi j hj eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨om,km,sq,v⟩ := eq
    obtain ⟨mm,cc⟩ := small_decode sq v
    apply uniq _ hi _ hj _ _ cc <;>
      dsimp [o,m,k] at om mm km <;> split_ifs at om <;> omega
  have sub : G.image f ⊆ range 2 ×ˢ (S ×ˢ (range (11*V) ×ˢ range (26*V))) := by
    rintro _ hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ap,ab,bp,bb,le,ct⟩ := bounds i hi
    have ub : m i≤100*V^2 := by dsimp [m]; omega
    have s := small_code vp (show 0 < m i by dsimp [m]; omega) ub ct
    simp only [f,mem_product,mem_range]
    refine ⟨?_,?_,s⟩
    · dsimp [o]; split <;> omega
    · dsimp [k]; rcases le_total (a i) (b i) with l|l
      · rwa [max_eq_right l]
      rwa [max_eq_left l]
  have h := card_le_card sub
  rw [card_image_of_injOn inj] at h
  simp only [card_product,card_range] at h
  exact h.trans_eq (by ring)

/- Apply the time bin to all pairs containing a small label. -/

lemma high_cost {U k N : ℕ} (up : 10^10≤U) (sn : N≤U^1920)
    (big : U^4950≤k) : U^1000*N+128 ≤ k := by
  have u : 0<U := by omega
  have m : U^1000*N≤U^2920 := (Nat.mul_le_mul_left _ sn).trans_eq (by ring)
  have h := Nat.mul_le_mul_left (U^2920) (by omega : 129≤U)
  have p : 0<U^2920 := by positivity
  apply le_trans _ ((pow_mono_nat u (by decide : 2921≤4950)).trans big)
  rw [pow_succ U 2920]
  omega

set_option maxHeartbeats 800000 in
lemma low_count {e h w f : ℕ → ℕ} {k U N : ℕ} {G S : Finset ℕ}
    (up : 10^10≤U) (sn : N≤U^1920) (big : U^4950≤k)
    (cap : S.card≤22*U^960) (cover : ∀ i<N, e i≤U^1000 → e i∈S)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^1000*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (rec : ∀ i<N, w (i+1)+1=w i+2*e i)
    (inj : Function.Injective f)
    (ok : ∀ j ∈ G, f j+1<N ∧ 3≤e (f j) ∧ 3≤e (f j+1) ∧
      e (f j)≤U^1000 ∧ e (f j+1)≤U^1000 ∧ e (f j)≠e (f j+1) ∧ min (e (f j)) (e (f j+1))≤U^940) :
    G.card ≤12584*U^1900 := by
  have hu : 0<U := by omega
  let H := 2*U^1000
  let T := U^2470
  let s := fun i => (min (e i) (e (i+1))).sqrt
  let c := fun i => (H*i+w i-w 0)/(T*s i)
  have tp : 0<T := by dsimp [T]; positivity
  have tk : T^2≤k := by
    dsimp [T]; rw [←pow_mul]
    exact (pow_mono_nat hu (by decide)).trans big
  have top : w N≤3*k := by have := high_cost up sn big; omega
  have size (i : ℕ) (hi : i<N) : c i*s i≤U^470 := by
    have bd : H*i+w i≤w 0+T*U^470 := by
      have time := Nat.mul_le_mul_left H hi.le
      have val : H*N + U^1000*N ≤ T*U^470 := by
        dsimp [H,T]
        calc
          _ = 3*U^1000*N := by ring
          _ ≤ U*U^1000*U^1920 := by gcongr; omega
          _ = U^2921 := by ring
          _ ≤ _ := by rw [←pow_add]; exact pow_mono_nat hu (by decide)
      have := mono hi.le
      omega
    apply le_of_mul_le_mul_left _ tp
    rw [show T*(c i*s i)=c i*(T*s i) by ring]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have one (i : ℕ) (it : i+1<N) (al : 3≤e i) (bl : 3≤e (i+1))
      (au : e i≤U^1000) (bu : e (i+1)≤U^1000) (ne : e i≠e (i+1))
      (j : ℕ) (jt : j+1<N) (ij : i≤j)
      (a : e i=e j) (b : e (i+1)=e (j+1)) (eq : c i=c j) : i=j := by
    have st : s i=s j := by dsimp [s]; rw [a,b]
    have sp : 1 ≤ s i := Nat.le_sqrt'.mpr (by simp; omega)
    have sr : (s i)^2 ≤ min (e i) (e (i+1)) := Nat.sqrt_le' _
    rw [le_min_iff] at sr
    dsimp [c] at eq
    rw [←st] at eq
    have near := clock_close (by positivity : 0<T*s i)
      (show w 0≤H*i+w i from (mono (Nat.zero_le i)).trans (by omega)) eq
    have ii : i<N := by omega
    have jj : j<N := by omega
    exact pair_order ij (mono ij) tk ((mono ii.le).trans top) ((mono it.le).trans top)
      near a b al bl (by dsimp [H]; omega) (by dsimp [H]; omega) sr.1 sr.2 ne
      (sq i ii) (sq _ it) (sq j jj) (sq _ jt) (rec i ii) (rec j jj)
  apply le_trans _ (show 572*S.card*(U^470)^2≤12584*U^1900 from
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 572 cap)).trans_eq (by ring))
  apply small (by positivity) (fun j => e (f j)) (fun j => e (f j+1)) (fun j => c (f j))
  · intro j hj
    obtain ⟨v,a,b,t,u,_,z⟩ := ok j hj
    exact ⟨by omega,cover _ (by omega) t,by omega,cover _ v u,by rw [←pow_mul,show 470*2=940 by decide]; exact z,size _ (by omega)⟩
  · intro i hi j hj eq eq' eqc
    obtain ⟨v,a,b,t,u,r,_⟩ := ok i hi
    obtain ⟨v',a',b',t',u',r',_⟩ := ok j hj
    apply inj
    rcases le_total (f i) (f j) with ij|ji
    · exact one _ v a b t u r _ v' ij eq eq' eqc
    · exact (one _ v' a' b' t' u' r' _ v ji eq.symm eq'.symm eqc.symm).symm

/- Large offsets determine the half-gap and intercept on the entire short interval. -/

lemma time_bound {U N : ℕ} (up : 10^10≤U) (sn : N≤U^1920) :
    3*U^1000*N≤U^2921 := by
  calc
    _ ≤ U*U^1000*U^1920 := by gcongr; omega
    _ = U^2921 := by ring

set_option maxHeartbeats 700000 in
lemma labels {e h w : ℕ → ℕ} {k U N : ℕ} {S : Finset ℕ}
    (up : 10^10≤U) (sn : N≤U^1920) (big : U^4950≤k)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^1000*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (ok : ∀ b∈S, U^940≤b ∧ b≤U^1000 ∧ ∃ i<N, e i=b) :
    ∃ H : ℕ → ℕ, ∃ v : ℕ → ℤ,
      (∀ b∈S, U^940≤b ∧ b≤U^1000 ∧ |v b|≤(U:ℤ)^2921 ∧
        (H b:ℤ)^2=(b:ℤ)^2+2*(k:ℤ)*b-w 0-v b) ∧
      (∀ i<N, e i∈S → v (e i)=(w i:ℤ)-w 0-2*i*e i) := by
  have u : 1<U := by omega
  have t := time_bound up sn
  have h0 : w N≤3*k := by have := high_cost up sn big; omega
  have same (i j) (hi : i<N) (hj : j<N) (eq : e i=e j) (s : e i∈S) (le : i≤j) :
      h i=h j := by
    obtain ⟨lo,hi',_⟩ := ok _ s
    have tk : (U^2470)^2≤k := by rw [←pow_mul]; exact (pow_mono_nat (by omega) (by decide)).trans big
    have a := height_from_offset tk ((mono hi.le).trans h0) (sq i hi)
      ((show 3≤U by omega).trans ((pow_grows_nat (by decide) U).trans lo))
      (by rw [←pow_mul,show 470*2=940 by decide]; exact lo : (U^470)^2≤e i)
    have b := sq j hj
    rw [←eq] at b
    apply same_gap a le (mono le) (show 2*e i≤2*U^1000 by omega) (sq i hi) b
    have bw : U^2921<U^2470*U^470 := by rw [←pow_add]; exact pow_strict_nat u (by decide)
    have m := Nat.mul_le_mul_left (2*U^1000) hj.le
    have g := mono hj.le
    have z := mono (Nat.zero_le i)
    nlinarith only [m,g,z,budget,t,bw,Nat.zero_le (2*U^1000*i)]
  classical
  let r (b : ℕ) := if s : b∈S then ((ok b s).2.2).choose else 0
  have hr (b) (s : b∈S) : r b<N ∧ e (r b)=b := by
    dsimp [r]; rw [dif_pos s]; exact ((ok b s).2.2).choose_spec
  let H := fun b => h (r b)
  let v := fun b : ℕ => (b:ℤ)^2+2*(k:ℤ)*b-w 0-(H b:ℤ)^2
  have link (i) (hi : i<N) (s : e i∈S) : v (e i)=(w i:ℤ)-w 0-2*i*e i := by
    obtain ⟨j,e'⟩ := hr _ s
    have eq : H (e i)=h i := by
      rcases le_total i (r (e i)) with l|l
      · exact (same i _ hi j e'.symm s l).symm
      exact same _ i j hi e' (by rwa [e']) l
    unfold v; rw [eq]
    have y := sq i hi
    zify at y
    linarith only [y]
  refine ⟨H,v,?_,link⟩
  intro b hb
  obtain ⟨l,r',i,hi,rfl⟩ := ok _ hb
  refine ⟨l,r',?_,by unfold v; ring⟩
  rw [link i hi hb,abs_le]
  have l' := mono (Nat.zero_le i)
  have t' := mono hi.le
  have m := Nat.mul_le_mul hi.le r'
  zify at l' t' m t budget
  constructor <;> linarith only [l',t',t,budget,m,show (0:ℤ)≤(i:ℤ)*e i by positivity]

/- Combine the short-edge count with the common-neighborhood bound. -/
lemma near_card {S : Finset ℕ} {G : Finset (ℕ × ℕ)} {L : ℕ} (sub : G⊆S ×ˢ S)
    (close : ∀ a b, (a,b)∈G → |(b:ℤ)-a|<(L:ℤ)) :
    G.card≤S.card*(2*L+1) := by
  rw [edges sub]
  apply le_trans (sum_le_card_nsmul _ _ (2*L+1) ?_) (by simp)
  intro a _
  have s : (S.filter fun b => (a,b)∈G) ⊆ Icc (a-L) (a+L) := by
    intro b hb
    have h := abs_lt.mp (close a b (mem_filter.mp hb).2)
    rw [mem_Icc]; omega
  apply (card_le_card s).trans
  rw [Nat.card_Icc]; omega

lemma graph {X U k w : ℕ} {G : Finset (ℕ × ℕ)} {S : Finset ℕ} {h : ℕ → ℕ} {v : ℕ → ℤ}
    (xp : 10^10≤X) (defU : U=X^100)
    (kl : U^4950≤k) (kt : k≤U^5000) (wt : w≤2*k)
    (sz : S.card≤22*U^960) (sub : G⊆S ×ˢ S)
    (bd : ∀ b∈S, U^940≤b ∧ b≤U^1000 ∧ |v b|≤(U:ℤ)^2921 ∧
      (h b:ℤ)^2=(b:ℤ)^2+2*(k:ℤ)*b-w-v b)
    (slope : ∀ a b, (a,b)∈G → ∃ t : ℤ, |t|≤(U:ℤ)^1921 ∧ ((b:ℤ)-a)*t=v a-v b-1) :
    G.card ≤ 110*X^191990 := by
  let p := fun a : ℕ × ℕ => (U:ℤ)^900≤|(a.2:ℤ)-a.1|
  let A := G.filter p
  let B := G.filter fun a => ¬p a
  have add : A.card+B.card=G.card := card_filter_add_card_filter_not p
  have r : A.card≤44*X^191990 :=
    far xp defU kl kt wt sz ((filter_subset _ _).trans sub) bd
      (fun a b m => ⟨(mem_filter.mp m).2,slope a b (mem_filter.mp m).1⟩)
  have t : B.card≤S.card*(2*U^900+1) := by
    apply near_card ((filter_subset _ _).trans sub)
    intro a b hb
    rw [Nat.cast_pow]
    exact lt_of_not_ge (mem_filter.mp hb).2
  have u : 0<U := by rw [defU]; positivity
  have q : 0<U^900 := by positivity
  have f : B.card≤66*X^191990 := by
    calc
      _ ≤ 22*U^960*(3*U^900) := t.trans (Nat.mul_le_mul sz (by omega))
      _ = 66*X^186000 := by rw [defU]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_mono_nat (by omega) (by decide))
  omega

/- For the large labels an ordered pair determines its time through the shifted slope. -/
set_option maxHeartbeats 900000 in
lemma high_count {e h w f : ℕ → ℕ} {k U X N : ℕ} {G S : Finset ℕ}
    (xp : 10^10≤X) (defU : U=X^100) (sn : N≤U^1920)
    (big : U^4950≤k) (kt : k≤U^5000)
    (cap : S.card≤22*U^960) (cover : ∀ i<N, e i≤U^1000 → e i∈S)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^1000*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (rec : ∀ i<N, w (i+1)+1=w i+2*e i)
    (inj : Function.Injective f)
    (ok : ∀ j∈G, f j+1<N ∧ U^940≤e (f j) ∧ U^940≤e (f j+1) ∧
      e (f j)≤U^1000 ∧ e (f j+1)≤U^1000 ∧ e (f j)≠e (f j+1)) :
    G.card≤110*X^191990 := by
  have up : 10^10≤U := by rw [defU]; exact xp.trans (pow_grows_nat (by decide) X)
  let T := S.filter fun b => U^940≤b ∧ b≤U^1000 ∧ b∈(range N).image e
  have size := (card_filter_le S (fun b => U^940≤b ∧ b≤U^1000 ∧ b∈(range N).image e)).trans cap
  have good (b) (hb : b∈T) : U^940≤b ∧ b≤U^1000 ∧ ∃ i<N, e i=b := by
    obtain ⟨_,l,u,m⟩ := mem_filter.mp hb
    obtain ⟨i,hb,eq⟩ := mem_image.mp m
    exact ⟨l,u,i,mem_range.mp hb,eq⟩
  obtain ⟨H,v,bd,link⟩ := labels up sn big start mono budget sq good
  have mem (i) (ht : i<N) (l : U^940≤e i) (u : e i≤U^1000) : e i∈T :=
    mem_filter.mpr ⟨cover _ ht u,l,u,mem_image.mpr ⟨i,mem_range.mpr ht,rfl⟩⟩
  let p := fun j => (e (f j),e (f j+1))
  have hits (j) (hj : j∈G) : p j∈T ×ˢ T := by
    obtain ⟨t,a,b,c,d,_⟩ := ok _ hj
    exact mem_product.mpr ⟨mem _ (by omega) a c,mem _ t b d⟩
  have line (j) (hj : j∈G) :
      ((p j).2-(p j).1:ℤ)*(2*((f j:ℤ)+1))=v (p j).1-v (p j).2-1 := by
    obtain ⟨a,b⟩ := mem_product.mp (hits j hj)
    have t := (ok j hj).1
    have u : f j<N := by omega
    dsimp [p] at a b ⊢
    rw [link _ u a,link _ t b]
    have y := rec _ u
    zify at y
    push_cast
    linarith only [y]
  have one : Set.InjOn p (↑G) := by
    intro i hi j hj eq
    have h1 := line i hi
    rw [eq,line j hj |>.symm] at h1
    obtain ⟨_,_,_,_,_,ne⟩ := ok j hj
    have h2 : ((p j).2-(p j).1:ℤ)≠0 := sub_ne_zero.mpr (by dsimp [p]; exact_mod_cast ne.symm)
    have h3 := mul_left_cancel₀ h2 h1
    exact inj (by omega)
  rw [←card_image_of_injOn one]
  apply graph xp defU big kt start size _ bd
  · intro a b hab
    obtain ⟨j,hj,eq⟩ := mem_image.mp hab
    refine ⟨2*((f j:ℤ)+1),?_,by simpa only [eq] using line j hj⟩
    have s := (ok j hj).1
    have l : 2*(f j+1)≤U^1921 := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast l
  rintro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact hits j hj

/- A strict saving over the square of the sparse support in counting consecutive pairs. -/
lemma scale_window {k U X N : ℕ} (xp : 10^16≤X) (defU : U=X^100)
    (sn : N=2400000*X^191990) (big : X^495992≤k) (kt : k≤X^496000) :
    10^10≤U ∧ N≤U^1920 ∧ U^4950≤k ∧ k≤U^5000 := by
  subst U
  have x : 0<X := by omega
  refine ⟨(show 10^10≤X by omega).trans (pow_grows_nat (by decide) _),?_,?_,?_⟩
  · rw [sn,←pow_mul]
    calc
      _ ≤ X*X^191990 := by gcongr; omega
      _ = X^191991 := by ring
      _ ≤ _ := pow_mono_nat x (by decide)
  · rw [←pow_mul]; exact (pow_mono_nat x (by decide)).trans big
  rw [←pow_mul]; exact kt.trans (pow_mono_nat x (by decide))

lemma pair_count {e h w f : ℕ → ℕ} {k U X N : ℕ} {G : Finset ℕ}
    (xp : 10^16≤X) (defU : U=X^100) (sn : N=2400000*X^191990)
    (big : X^495992≤k) (kt : k≤X^496000)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^1000*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (rec : ∀ i<N, w (i+1)+1=w i+2*e i)
    (inj : Function.Injective f)
    (ok : ∀ j∈G, f j+1<N ∧ 3≤e (f j) ∧ 3≤e (f j+1) ∧
      e (f j)≤U^1000 ∧ e (f j+1)≤U^1000 ∧ e (f j)≠e (f j+1)) :
    G.card ≤ 100000*X^191990 := by
  obtain ⟨up,ns,kl,ku⟩ := scale_window xp defU sn big kt
  obtain ⟨S,cap,cover⟩ := support xp defU big kt sn start mono budget sq
  let p := fun j => min (e (f j)) (e (f j+1))≤U^940
  let A := G.filter p
  let B := G.filter fun a => ¬p a
  have add : A.card+B.card=G.card := card_filter_add_card_filter_not p
  have r : A.card≤12584*U^1900 := by
    apply low_count up ns kl cap cover start mono budget sq rec inj
    intro j hj
    obtain ⟨m,q⟩ := mem_filter.mp hj
    obtain ⟨t,l,u,b,c,n⟩ := ok _ m
    exact ⟨t,l,u,b,c,n,q⟩
  have t : B.card≤110*X^191990 := by
    apply high_count (by omega) defU ns kl ku cap cover start mono budget sq rec inj
    intro j hj
    obtain ⟨m,q⟩ := mem_filter.mp hj
    obtain ⟨v,_,_,b,c,n⟩ := ok _ m
    dsimp [p] at q
    exact ⟨v,by omega,by omega,b,c,n⟩
  have m : U^1900≤X^191990 := by
    rw [defU,←pow_mul]; exact pow_mono_nat (by omega) (by decide)
  omega

/- A disjoint adjacent pair in each dozen forces a gain in the residual. -/
set_option maxHeartbeats 600000 in
lemma packing {e h w : ℕ → ℕ} {k U X N : ℕ} (xp : 10^16≤X) (defU : U=X^100) (sn : N=2400000*X^191990)
    (big : X^495992≤k) (kt : k≤X^496000)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+(U^1000/100)*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (rec : ∀ i<N, w (i+1)+1=w i+2*e i)
    (res : ∀ i<N, 12 ∣ k+i+e i) : False := by
  classical
  have hu : 0<U := by rw [defU]; positivity
  have budget' : w N≤w 0+U^1000*N := budget.trans (Nat.add_le_add_left (Nat.mul_le_mul_right N
    (Nat.div_le_self _ _)) _)
  let H := U^1000
  let M := 200000*X^191990
  have SN : N=12*M := by rw [sn]; dsimp [M]; ring
  let s := (18-k%12)%12
  have sl : s<12 := Nat.mod_lt _ (by decide)
  have base : (k+s)%12=6 := by dsimp [s]; omega
  -- The last sampled successor may be in the next block when s=11;
  -- use the offset 6 or 0 so there is always room for the second term.
  let s' := if s=11 then 0 else s
  let pick := fun j : ℕ => s'+12*j
  have off : s'≤10 := by dsimp [s']; split <;> omega
  have mods (j) : (k+pick j)%12=6 ∨ (k+pick j)%12=7 := by
    dsimp [pick,s']; split <;> omega
  have valid {j} (hj : j<M) : pick j+1<N := by dsimp [pick]; omega
  have flags {j} (hj : j<M) : 3≤e (pick j) ∧ 3≤e (pick j+1) ∧ e (pick j)≠e (pick j+1) := by
    have v := valid hj
    have u := res (pick j) (by omega)
    have t := res (pick j+1) v
    have mo := mods j
    omega
  let good := (range M).filter fun j => e (pick j)≤H ∧ e (pick j+1)≤H
  have gmem {j} (hj : j ∈ good) : j<M ∧ e (pick j)≤H ∧ e (pick j+1)≤H := by
    simpa [good] using hj
  have count : good.card ≤100000*X^191990 := by
    apply pair_count (f:=pick) xp defU sn big kt start mono budget' sq rec
    · intro i j eq
      dsimp [pick] at eq
      omega
    · intro j hj
      obtain ⟨jm,a,b⟩ := gmem hj
      obtain ⟨x,y,z⟩ := flags jm
      exact ⟨valid jm,x,y,a,b,z⟩
  have spent (j) (hj : j≤M) :
      (j-((range j).filter (· ∈ good)).card)*H+w 0 ≤ w (12*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have jm : j<M := by omega
      have v := valid jm
      have ix : 12*j ≤ pick j := by dsimp [pick]; omega
      have en : pick j+2 ≤ 12*(j+1) := by dsimp [pick]; omega
      have a := rec (pick j) (by omega)
      have b := rec (pick j+1) v
      have old := ih jm.le
      have bound := card_le_card (filter_subset (· ∈ good) (range j))
      rw [card_range] at bound
      by_cases ok : j ∈ good
      · rw [range_add_one,filter_insert,if_pos ok,card_insert_of_notMem (by simp)]
        have he : j+1-(((range j).filter (· ∈ good)).card+1)=j-((range j).filter (· ∈ good)).card := by omega
        rw [he]; exact old.trans (mono (by omega))
      · rw [range_add_one,filter_insert,if_neg ok]
        have bad : H < e (pick j) ∨ H < e (pick j+1) := by
          by_contra! both; exact ok (by simp [good,jm,both])
        have jump : H+w (12*j) ≤ w (12*(j+1)) := by
          have l := mono ix
          have u := mono en
          change w (pick j+2)+1=w (pick j+1)+2*e (pick j+1) at b
          omega
        have calc' : (j+1-((range j).filter (· ∈ good)).card)=(j-((range j).filter (· ∈ good)).card)+1 := by omega
        rw [calc',Nat.add_mul,one_mul]
        omega
  have paid := spent M le_rfl
  have eq : ((range M).filter (· ∈ good))=good := by
    ext i; simp [good]
  rw [eq,←SN] at paid
  have unc : 100000*X^191990≤M-good.card := by dsimp [M]; omega
  have charge := Nat.mul_le_mul_right H unc
  rw [sn] at budget paid
  dsimp [H] at charge paid
  have div := Nat.mul_le_mul_right (X^191990) (Nat.div_mul_le_self (U^1000) 100)
  nlinarith only [charge,paid,budget,div,show 0<U^1000*X^191990 by positivity]

-- Supply the centers directly using the factors of the input.

/- A small complementary divisor gap forces a balanced pair of primes. -/
open ArithmeticFunction
lemma prime_sigma {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp
lemma prime_unit {p : ℕ} (hp : p.Prime) (gt : 3 < p) : (p:ZMod 24)^2=1 := by
  have h2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have h : p.Coprime 24 := (h2.pow_right 3).mul_right h3
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p 24).mpr h
  rw [←hu]
  exact (by decide : ∀ v : (ZMod 24)ˣ, (v:ZMod 24)^2=1) u

lemma pair_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    ((σ 1 (p*q) - 1 : ℕ) : ZMod 24) = ((p:ZMod 24)+1)*(q+1)-1 := by
  rw [Nat.cast_sub (sigma_pos 1 _ (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)),
    isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne),
    prime_sigma hp, prime_sigma hq]
  push_cast
  rfl

lemma table₁ : ∀ a b : ZMod 24, a^2=1 → b^2=1 →
    let c := (a+1)*(b+1)-1
    c^2=1 → c=11 ∨ c=23 := by decide
lemma table₂ : ∀ a b : ZMod 24, a^2=1 → b^2=1 → a*b=11 ∨ a*b=23 →
    a≠b ∧ (a+1)*(b+1)-1=23 := by decide
lemma square_table : ∀ a : ZMod 24, a^2=1 → (a+a^2)^2 ≠ 1 := by decide

/-- Two consecutive semiprimes with no factor 2 or 3 force the second iterate
to be 23 modulo 24. This includes repeated prime factors in the inputs. -/
theorem two_semiprimes {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (gp : 3 < p) (gq : 3<q) (gr : 3<r) (gs : 3 < s) (edge : (σ 1 (p*q) - 1)=r*s) :
    (σ 1 (r*s) - 1) % 24 = 23 := by
  have hu := prime_unit hp gp
  have hv := prime_unit hq gq
  have hw := prime_unit hr gr
  have hz := prime_unit hs gs
  have hunit : ((r:ZMod 24)*s)^2 = 1 := by rw [mul_pow,hw,hz,mul_one]
  have hne : p≠q := by
    rintro rfl
    have hh : (σ 1 (p*p) - 1)=p+p^2 := by
      rw [←sq, sigma_one_apply_prime_pow hp]
      simp [sum_range_succ, Nat.add_comm]; omega
    rw [hh] at edge
    have eq := congrArg (fun n : ℕ => (n : ZMod 24)) edge
    push_cast at eq
    exact square_table _ hu (eq ▸ hunit)
  have he := pair_step hp hq hne
  rw [edge,Nat.cast_mul] at he
  have ha := table₁ _ _ hu hv (he ▸ hunit)
  rw [←he] at ha
  obtain ⟨hne2, out⟩ := table₂ _ _ hw hz ha
  have h := (pair_step hr hs (fun h => hne2 (congrArg (fun z : ℕ => (z : ZMod 24)) h))).trans out
  exact (ZMod.natCast_eq_natCast_iff _ 23 24).mp h

lemma weak_gap {x g : ℕ} (xp : 0<x) (small : g^496≤x^149) : g^3 ≤ x := by
  apply le_of_pow_le_pow_left₀ (by decide : (496:ℕ)≠0) (Nat.zero_le _)
  rw [←pow_mul,mul_comm 3 496,pow_mul]
  exact (pow_left_nat small 3).trans (by rw [←pow_mul]; exact pow_mono_nat xp (by decide))

lemma close_factors {x : ℕ} (big : 100≤x) (np : ¬x.Prime)
    (small : (x/x.minFac-x.minFac)^496 ≤ x^149) :
    x.minFac.Prime ∧ (x/x.minFac).Prime ∧ 3<x.minFac ∧ 3<x/x.minFac ∧
    x.minFac≤x/x.minFac ∧ x=x.minFac*(x/x.minFac) ∧ x/x.minFac<2*x.minFac := by
  let p := x.minFac
  let q := x/p
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have e : x=p*q := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
  have le : p≤q := Nat.minFac_le_div (by omega) np
  have pq : 1<q := pp.one_lt.trans_le le
  have bal : q<2*p := by
    by_contra! far
    have sqm : x≤q^2 := e.le.trans (by rw [sq]; exact Nat.mul_le_mul_right q le)
    have h : q≤2*(q-p) := by omega
    have c := weak_gap (by omega : 0<x) small
    change (q-p)^3 ≤ x at c
    have z := pow_left_nat h 3
    rw [mul_pow] at z
    have u : 8<q := by by_contra! m; have := pow_left_nat m 2; omega
    have b := Nat.mul_lt_mul_of_pos_right u (by positivity : 0<q^2)
    nlinarith only [z,b,c,sqm]
  have gp : 3 < p := by
    by_contra! h
    have k := Nat.mul_le_mul h (show q≤6 by omega)
    omega
  refine ⟨pp,?_,gp,gp.trans_le le,le,e,bal⟩
  by_contra bad
  have d : q.minFac∣x := (Nat.minFac_dvd q).trans (e ▸ dvd_mul_left _ _)
  have l : p≤q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime pq.ne').two_le d
  have r := (pow_left_nat l 2).trans (Nat.minFac_sq_le_self pq.le bad)
  nlinarith only [gp,r,bal]

/- The gap constraint bounds the gain with the full secant scale. -/
open ArithmeticFunction
lemma center_data {x : ℕ} (big : 100≤x) (np : ¬x.Prime) (res : x%24=23)
    (small : (x/x.minFac-x.minFac)^496 ≤ x^149) :
    ∃ t h : ℕ, 0<h ∧ x+h^2=t^2 ∧ σ 1 x-1=x+2*t ∧ 12∣t ∧
      2*h=x/x.minFac-x.minFac := by
  let p := x.minFac
  let q := x/p
  obtain ⟨pp,pq,ap,aq,pqle,e,_⟩ := close_factors big np small
  change x=p*q at e
  change p≤q at pqle
  have ne : p≠q := by
    intro eq
    apply OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.nonsquare (n:=x) (Or.inr (by omega)) p
    rw [←eq] at e
    exact e.symm
  have val : σ 1 x-1=x+(p+q) := by
    have a : σ 1 (p*q)=σ 1 p*σ 1 q := isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_primes pp pq).mpr ne)
    rw [e,a,prime_sigma pp,prime_sigma pq]
    show (p+1)*(q+1)-1=p*q+(p+q)
    rw [show (p+1)*(q+1)=p*q+(p+q)+1 by ring,Nat.add_sub_cancel]
  have hd : 24∣σ 1 x := by
    apply OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.paired_sigma (by omega)
    · rw [←ZMod.natCast_mod x 24,res]; rfl
    · decide
  obtain ⟨a,ha⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := pq.odd_of_ne_two (by omega)
  change p=2*a+1 at ha
  change q=2*b+1 at hb
  have ab : a≤b := by omega
  refine ⟨a+b+1,b-a,by omega,?_,by omega,by omega,?_⟩
  · rw [e,ha,hb]
    nlinarith only [Nat.sub_add_cancel ab,congrArg (fun r : ℕ => r^2) (Nat.sub_add_cancel ab),
      congrArg (fun r : ℕ => r*a) (Nat.sub_add_cancel ab)]
  · change 2*(b-a)=q-p
    omega

lemma gap_scaled {X z x g : ℕ} (xp : 10^16≤X) (zl : 3≤z) (zu : z≤3*X^495992)
    (up : x≤z^2+3*z) (close : g^496≤x^149) :
    g^2≤(X^100000/100)*z := by
  have u : 0<X := by omega
  have c : 200≤X^100000 := (show 200≤X by omega).trans (pow_grows_nat (by decide) X)
  have d : X^100000≤200*(X^100000/100) := by omega
  have a : 2^149*3^50*200^248≤X^400 := by
    exact (by decide : 2^149*3^50*200^248≤(10^16)^100).trans
      ((pow_left_nat xp _).trans (pow_mono_nat u (by decide)))
  have b : 2^149*z^50 ≤ (X^100000/100)^248 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<(200:ℕ)^248)
    calc
      2^149*z^50*200^248 ≤ 2^149*(3*X^495992)^50*200^248 := by gcongr
      _ = 2^149*3^50*200^248*(X^495992)^50 := by rw [mul_pow,←mul_assoc (2^149) (3^50),mul_right_comm]
      _ ≤ X^400*(X^495992)^50 := Nat.mul_le_mul_right _ a
      _ = (X^100000)^248 := by rw [←pow_mul,←pow_add,←pow_mul]
      _ ≤ (200*(X^100000/100))^248 := pow_left_nat d _
      _ = _ := by rw [mul_comm 200,mul_pow]
  have bound : x≤2*z^2 := by nlinarith only [up,zl,Nat.mul_le_mul_left z zl]
  apply le_of_pow_le_pow_left₀ (by decide : (248:ℕ)≠0) (Nat.zero_le _)
  calc
    (g^2)^248 = g^496 := by rw [←pow_mul]
    _ ≤ x^149 := close
    _ ≤ (2*z^2)^149 := pow_left_nat bound _
    _ = 2^149*z^50*z^248 := by ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ b

lemma single {x z X w : ℕ} (hu : 10^16≤X) (zl : 10≤z) (zu : z≤3*X^495992)
    (orig : z^2+w=x) (up : w≤3*z)
    (np : ¬x.Prime) (res : x%24=23)
    (small : (x/x.minFac-x.minFac)^496 ≤ x^149) :
    ∃ e h : ℕ, 1≤e ∧ 2*e≤X^100000/100 ∧ h^2+w=2*z*e+e^2 ∧ σ 1 x-1=x+2*(z+e) ∧
      12∣z+e := by
  have big : 100≤x := (pow_left_nat zl 2).trans (by omega)
  obtain ⟨t,h,hp,v,s,l,r⟩ := center_data big np res small
  have a : z<t := by
    by_contra! g
    have b := pow_left_nat g 2
    have := show 0<h^2 by positivity
    omega
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le a.le
  refine ⟨e,h,by omega,?_,by nlinarith only [v,orig],s,l⟩
  have g := gap_scaled hu (show 3≤z by omega) zu (show x≤z^2+3*z by omega) small
  rw [←r] at g
  have l₀ : 4≤X^100000/100 := by
    have := hu.trans (pow_grows_nat (by decide : 100000≠0) X)
    omega
  apply le_of_mul_le_mul_left _ (show 0<z by omega)
  nlinarith only [g,orig,v,up,Nat.mul_le_mul_left z l₀,Nat.zero_le (e^2)]

/- An entire run of close factorizations violates the sharp packing bound. -/
set_option maxHeartbeats 800000 in
lemma no_close_window {x : ℕ → ℕ} {X N : ℕ}
    (hu : 10^16≤X) (sn : N=2400000*X^191990)
    (low : X^495992≤(x 0).sqrt) (high : (x 0).sqrt≤2*X^495992)
    (st : ∀ i, x (i+1)=σ 1 (x i)-1) (np : ∀ i, ¬(x i).Prime)
    (res : ∀ i<N, x i%24=23)
    (close : ∀ i<N, (x i/(x i).minFac-(x i).minFac)^496 ≤ (x i)^149) :
    False := by
  let k := (x 0).sqrt
  change X^495992≤k at low
  change k≤2*X^495992 at high
  have up : 0<X := by omega
  have base : k^2≤x 0 := Nat.sqrt_le' _
  have orig : x 0-k^2≤2*k := by
    have d : x 0<(k+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith only [base,d,Nat.sub_add_cancel base]
  have time : (X^100000/100)*N≤k := by
    obtain ⟨up',ns,kl,_⟩ := scale_window hu (show X^100=X^100 by rfl) sn low
      (high.trans ((Nat.mul_le_mul_right _ (show 2≤X by omega)).trans
        ((show X*X^495992=X^495993 by ring).le.trans (pow_mono_nat up (by decide)))))
    have a := high_cost up' ns kl
    rw [←pow_mul,show 100*1000=100000 by decide] at a
    have b := Nat.mul_le_mul_right N (Nat.div_le_self (X^100000) 100)
    omega
  let w := fun i => x (min i N)-(k+min i N)^2
  have wi (i : ℕ) (v : i≤N) : w i=x i-(k+i)^2 := by dsimp [w]; rw [min_eq_left v]
  have b0 : w 0=x 0-k^2 := by rw [wi _ (Nat.zero_le _),add_zero]
  have row (i : ℕ) (v : i<N) (a : (k+i)^2+w i=x i) (b : w i≤w 0+(X^100000/100)*i) :
      ∃ e h : ℕ, 1≤e ∧ 2*e≤(X^100000/100) ∧ h^2+w i=2*(k+i)*e+e^2 ∧
        x (i+1)=x i+2*(k+i+e) ∧ 12∣k+i+e := by
    have lim : k+i≤3*X^495992 := by
      have u : N≤X^495992 := by
        rw [sn]
        calc
          _ ≤ X*X^191990 := Nat.mul_le_mul_right _ (by omega)
          _ = X^191991 := by ring
          _ ≤ _ := pow_mono_nat up (by decide)
      omega
    have cost := Nat.mul_le_mul_left ((X^100000/100)) v.le
    rw [st]
    exact single hu ((show 10≤X by omega).trans ((pow_grows_nat (by decide) X).trans (low.trans (Nat.le_add_right _ _)))) lim a (by omega) (np i) (res i v) (close i v)
  have shell (i : ℕ) (v : i≤N) : (k+i)^2+w i=x i ∧ w i≤w 0+(X^100000/100)*i := by
    induction i with
    | zero => rw [add_zero,b0,mul_zero,add_zero]; exact ⟨Nat.add_sub_of_le base,le_rfl⟩
    | succ i ih =>
      have iv : i<N := v
      obtain ⟨a,b⟩ := ih iv.le
      obtain ⟨e,h,ep,eb,_,edge,_⟩ := row i iv a b
      have l : (k+(i+1))^2≤x (i+1) := by nlinarith only [edge,a,ep,Nat.zero_le (w i)]
      rw [wi _ v]
      have eq := Nat.add_sub_of_le l
      exact ⟨eq,by nlinarith only [edge,a,eb,eq,b]⟩
  have each : ∀ i<N, ∃ e h : ℕ, h^2+w i=2*(k+i)*e+e^2 ∧
      w (i+1)+1=w i+2*e ∧ 12∣k+i+e ∧ w i≤w (i+1) := by
    intro i iv
    obtain ⟨a,b⟩ := shell i iv.le
    obtain ⟨e,h,ep,_,q,g,r⟩ := row i iv a b
    have a' := (shell _ iv).1
    exact ⟨e,h,q,by nlinarith only [g,a,a'],r,by nlinarith only [g,a,a',ep]⟩
  choose! e h facts using each
  have mono : Monotone w := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases v : i<N
    · exact (facts i v).2.2.2
    · dsimp [w]
      rw [min_eq_right (by omega : N ≤ i),min_eq_right (by omega : N ≤ i+1)]
  have cap : k≤X^496000 := high.trans ((Nat.mul_le_mul_right _ (show 2≤X by omega)).trans
    ((show X*X^495992=X^495993 by ring).le.trans (pow_mono_nat up (by decide))))
  exact packing (U:=X^100) hu rfl sn low cap (b0.le.trans orig) mono
    (by rw [←pow_mul,show 100*1000=100000 by decide]; exact (shell N le_rfl).2)
    (fun i v => (facts i v).1) (h:=h) (e:=e)
    (fun i v => (facts i v).2.1) (fun i v => (facts i v).2.2.1)

/- An unconditional bound on a run of narrow gaps starting from any late term. -/
lemma two_pow {U n : ℕ} (hn : 2*n≤U) : (U+1)^n≤2*U^n := by
  have h (j : ℕ) : (U+1)^(j+1) ≤ (U+1)*U^j+j*(U+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have p := pow_left_nat (by omega : U≤U+1) j
      rw [pow_succ (U+1) (j+1),pow_succ U j,pow_succ (U+1) j]
      rw [pow_succ] at ih
      nlinarith only [Nat.mul_le_mul_right (U+1) ih,Nat.mul_le_mul_left (U+1) p]
  have w := h n
  rw [pow_succ] at w
  apply le_of_mul_le_mul_left _ (show 0<U+1 by omega)
  nlinarith only [w,Nat.mul_le_mul_right ((U+1)^n) hn,Nat.zero_le ((U+1)^n)]

lemma local_scale {k L : ℕ} (l : 10^16≤L) (large : L^495992≤k) :
    ∃ X : ℕ, 10^16≤X ∧ X^495992≤k ∧ k≤2*X^495992 := by
  let X := Nat.nthRoot 495992 k
  have hf (t : ℕ) : t≤X ↔ t^495992≤k := Nat.le_nthRoot_iff (by decide)
  have pos : 10^16≤X := l.trans ((hf L).mpr large)
  have up : k<(X+1)^495992 := lt_of_not_ge (fun h => Nat.not_succ_le_self X ((hf (X+1)).mpr h))
  exact ⟨X,pos,(hf _).mp le_rfl,up.le.trans (two_pow (by omega))⟩

lemma wide_split {x : ℕ → ℕ} {L : ℕ} (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (big : ∀ i, 100≤x i)
    (l : 10^16≤L) (large : L^495992≤(x 2).sqrt) :
    ∃ i < 2400002*(Nat.nthRoot 991984 (x 2))^191990,
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496 := by
  obtain ⟨X,hu,lo,up⟩ := local_scale l large
  let N := 2400000*X^191990
  have tor : X≤Nat.nthRoot 991984 (x 2) := by
    apply (Nat.le_nthRoot_iff (by decide : 991984≠0)).mpr
    rw [show X^991984=(X^495992)^2 by rw [←pow_mul]]
    exact (pow_left_nat lo 2).trans (Nat.sqrt_le' _)
  have offset : N+2 ≤ 2400002*(Nat.nthRoot 991984 (x 2))^191990 := by
    have b : 0<X^191990 := by positivity
    have := pow_left_nat tor 191990
    dsimp [N]
    omega
  by_contra! close
  let p := fun j => (x j).minFac
  let q := fun j => x j / p j
  have pairs (j) (hj : j<N+2) : (p j).Prime ∧ (q j).Prime ∧
      3 < p j ∧ 3<q j ∧ p j≤q j ∧ x j=p j*q j ∧ q j<2*p j :=
    close_factors (big j) (np j) (close j (hj.trans_le offset))
  have res (j) (hj : j<N) : x (j+2)%24=23 := by
    obtain ⟨a,b,c,d,_,e,_⟩ := pairs j (by omega)
    obtain ⟨f,g,h,l,_,m,_⟩ := pairs (j+1) (by omega)
    have step : σ 1 (p j*q j)-1=p (j+1)*q (j+1) := by rw [←e,←st,m]
    rw [st (j+1),m]
    exact two_semiprimes a b f g c d h l step
  apply no_close_window (x:=fun i => x (i+2)) (N:=N) hu rfl lo up _ (fun i => np _) res
  · intro i hi
    exact close _ (by omega)
  · intro i
    exact st (i+2)

/- An unconditional frequency bound for wide complementary factors. -/

lemma packed_windows {P : ℕ → Prop} [DecidablePred P] {K W N d : ℕ}
    (dp : 0<d) (dw : d≤W) (k : 2*K≤N)
    (hit : ∀ b, K≤b → b+W≤N → ∃ i<W, P (b+i)) :
    N ≤ 2*((((range N).filter P).image (fun i => i/d)).card+1)*(2*W) := by
  let L := (N-K)/(2*W)
  have put := Nat.div_mul_le_self (N-K) (2*W)
  change L*(2*W)≤N-K at put
  have start (j) (hj : j<L) : K+j*(2*W)+W≤N := by
    have t := Nat.mul_le_mul_right (2*W) (show j+1≤L from hj)
    rw [add_mul,one_mul] at t
    omega
  have get (j) (hj : j<L) : ∃ i<W, P (K+j*(2*W)+i) :=
    hit _ (by omega) (start j hj)
  choose! a ha using get
  let f := fun j => K+j*(2*W)+a j
  let g := fun j => f j/d
  have inc : StrictMonoOn g (↑(range L)) := by
    intro i hi j _ hij
    have q := (ha i (mem_range.mp hi)).1
    have t := Nat.mul_le_mul_right (2*W) (show i+1≤j from hij)
    rw [add_mul,one_mul] at t
    have h : f i+d ≤ f j := by dsimp [f]; omega
    apply (Nat.le_div_iff_mul_le dp).mpr
    change (f i/d+1)*d ≤ f j
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) d).trans h
  have sub : (range L).image g ⊆ ((range N).filter P).image (fun i => i/d) := by
    rintro _ hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have u := mem_range.mp hj
    obtain ⟨v,y⟩ := ha j u
    have t := start j u
    exact mem_image.mpr ⟨f j,mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega),y⟩,rfl⟩
  have c := card_le_card sub
  rw [card_image_of_injOn inc.injOn,card_range] at c
  have b := Nat.mul_le_mul_right (2*W) c
  have ee := Nat.div_add_mod (N-K) (2*W)
  rw [mul_comm] at ee
  have md := Nat.mod_lt (N-K) (by omega : 0<2*W)
  change L*(2*W)+(N-K)%(2*W)=N-K at ee
  rw [mul_assoc,add_mul,one_mul]
  omega

theorem packed_frequency {x : ℕ → ℕ} (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x) {L K N : ℕ} (l : 10^16≤L)
    (large : 100+L^991984≤K) (en : 2*K≤N)
    {d R : ℕ} (result : Nat.nthRoot 991984 (x N) = R) (dp : 0<d) (cap : d≤2400002*R^191990) :
    N ≤ 2*((((range N).filter fun i =>
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/d)).card+1)*(2*
      (2400002*R^191990)) := by
  have pos : 1≤x N := (show 1≤N by omega).trans (mono.id_le _)
  have non : 1≤R := by
    rw [←result]
    exact (Nat.le_nthRoot_iff (by decide : 991984≠0)).mpr (by rw [one_pow]; exact pos)
  have lower_width (v : ℕ) (p : 1≤v) : 2≤2400002*v := by omega
  have below (y n : ℕ) (h : 1≤y) : 1≤y^n := Nat.one_le_pow n y h
  have wp : 2≤2400002*R^191990 := lower_width _ (below R 191990 non)
  apply packed_windows dp cap en
  intro b lower endb
  change b+2400002*R^191990≤N at endb
  have big : ∀ i, 100≤x (b+i) := fun i => le_trans (by omega : 100≤b+i) (mono.id_le _)
  have high : L^495992≤(x (b+2)).sqrt := by
    apply Nat.le_sqrt'.mpr
    rw [←pow_mul,show 495992*2=991984 by decide]
    exact le_trans (by omega : L^991984≤b+2) (mono.id_le _)
  obtain ⟨i,v,y⟩ := wide_split (x:=fun i => x (b+i)) (fun j => st (b+j))
    (fun j => np _) big l high
  have rt : Nat.nthRoot 991984 (x (b+2))≤R := by
    rw [←result]
    exact (Nat.le_nthRoot_iff (by decide : 991984≠0)).mpr
      (((Nat.le_nthRoot_iff (by decide : 991984≠0)).mp le_rfl).trans (mono.monotone (by omega)))
  exact ⟨i,v.trans_le (Nat.mul_le_mul_left _ (pow_left_nat rt 191990)),y⟩

end

/- For a small least prime the scaled nineteenth-over-sixty-second root increases by at least one. -/
lemma small_increment {p v : ℕ} (pp : 0 < p) (vp : 124*p≤v) :
    p*(v+1)^62 ≤ (p+1)*v^62 := by
  have h (j : ℕ) : (v+1)^(j+1) ≤ (v+1)*v^j+j*(v+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have p := pow_left_nat (by omega : v≤v+1) j
      rw [pow_succ (v+1) (j+1),pow_succ v j,pow_succ (v+1) j]
      rw [pow_succ] at ih
      nlinarith only [Nat.mul_le_mul_right (v+1) ih,Nat.mul_le_mul_left (v+1) p]
  have a := h 61
  have b := two_pow (U:=v) (by omega : 2*61≤v)
  have c : (v+1)^62≤v^62+124*v^61 := by
    rw [pow_succ v 61]
    change (v+1)^62≤(v+1)*v^61+61*(v+1)^61 at a
    rw [add_mul,one_mul,mul_comm v] at a
    omega
  have d := Nat.mul_le_mul_left p c
  have e := Nat.mul_le_mul_right (v^61) vp
  nlinarith only [d,e]

lemma root_advance {p x y : ℕ} (pp : 0 < p) (xp : p^62≤x^19)
    (step : (p+1)*x ≤ p*y) :
    Nat.nthRoot 62 (124^62*x^19) < Nat.nthRoot 62 (124^62*y^19) := by
  let v := Nat.nthRoot 62 (124^62*x^19)
  have h (t : ℕ) : t≤v ↔ t^62≤124^62*x^19 := Nat.le_nthRoot_iff (by decide)
  have vp : 124*p≤v := (h _).mpr (by rw [mul_pow]; exact Nat.mul_le_mul_left _ xp)
  have le : x≤y := by apply le_of_mul_le_mul_left _ pp; rw [add_mul,one_mul] at step; omega
  have hi : (p+1)*x^19 ≤ p*y^19 := by
    rw [pow_succ' x 18,pow_succ' y 18,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul step (pow_left_nat le _)
  apply (Nat.le_nthRoot_iff (by decide : 62≠0)).mpr
  apply le_of_mul_le_mul_left _ pp
  calc
    p*(v+1)^62 ≤ (p+1)*v^62 := small_increment pp vp
    _ ≤ (p+1)*(124^62*x^19) := Nat.mul_le_mul_left _ ((h v).mp le_rfl)
    _ = 124^62*((p+1)*x^19) := by ring
    _ ≤ 124^62*(p*y^19) := Nat.mul_le_mul_left _ hi
    _ = p*(124^62*y^19) := by ring

/- Count visits with a small least prime by an integral function of the orbit value. -/
open ArithmeticFunction hiding log
lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1≠d by omega, show 1≠n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

lemma from_small {x : ℕ} (pos : 1<x) (np : ¬x.Prime) :
    (x.minFac+1)*x≤x.minFac*(σ 1 x-1) := by
  let p := x.minFac
  let d := x/p
  have pp : 1 < p := (Nat.minFac_prime pos.ne').one_lt
  have eq : p*d=x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have lt : 1<d := pp.trans_le (Nat.minFac_le_div (by omega) np)
  have ds : d<x := by simpa [eq] using Nat.mul_lt_mul_of_pos_right pp (by omega : 0<d)
  have t := divisor_gain (show d∣x from eq ▸ dvd_mul_left _ _) lt ds
  have b := Nat.mul_le_mul_left p t
  rw [mul_add,eq] at b
  change (p+1)*x ≤ p*_
  rw [add_mul,one_mul]
  exact b

lemma small_count {x : ℕ → ℕ} (pos : ∀ i, 1<x i)
    (st : ∀ i, x (i+1)=σ 1 (x i)-1) (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (Y N : ℕ) :
    ((range N).filter fun i => x i≤Y^62 ∧ (x i).minFac^62≤(x i)^19).card ≤ 124*Y^19+1 := by
  let A := (range N).filter fun i => x i≤Y^62 ∧ (x i).minFac^62≤(x i)^19
  let v := fun i => Nat.nthRoot 62 (124^62*(x i)^19)
  have mv : Monotone v := by
    intro i j le
    apply (Nat.le_nthRoot_iff (by decide : 62≠0)).mpr
    exact ((Nat.le_nthRoot_iff (by decide : 62≠0)).mp le_rfl).trans
      (Nat.mul_le_mul_left _ (pow_left_nat (mono.monotone le) _))
  have inc : StrictMonoOn v (↑A) := by
    intro i hi j _ lt
    have q := (mem_filter.mp hi).2.2
    have p := Nat.minFac_pos (x i)
    have g := root_advance p q (from_small (pos i) (np i))
    rw [←st] at g
    exact lt_of_lt_of_le g (mv (show i+1≤j from lt))
  have sub : A.image v⊆ range (124*Y^19+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_range,Nat.lt_succ_iff]
    have le := (mem_filter.mp hi).2.1
    apply le_of_pow_le_pow_left₀ (by decide : (62:ℕ)≠0) (Nat.zero_le _)
    apply ((Nat.le_nthRoot_iff (by decide : 62≠0)).mp le_rfl).trans
    exact (Nat.mul_le_mul_left _ (pow_left_nat le 19)).trans_eq (by ring)
  have h := card_le_card sub
  rwa [card_image_of_injOn inc.injOn,card_range] at h

lemma rounded {n k : ℕ} (p : 0<n) (q : 0<k) :
    1≤Nat.nthRoot k n ∧ (Nat.nthRoot k n)^k≤n ∧ n≤(2*Nat.nthRoot k n)^k := by
  have h (t) : t≤Nat.nthRoot k n ↔ t^k≤n := Nat.le_nthRoot_iff q.ne'
  have a := (h 1).mpr (by rwa [one_pow])
  have b : n<(Nat.nthRoot k n+1)^k := lt_of_not_ge fun u =>
    Nat.not_succ_le_self _ ((h _).mpr u)
  exact ⟨a,(h _).mp le_rfl,b.le.trans (pow_left_nat (by omega) _)⟩

theorem count_to_packing {x : ℕ → ℕ} {C : ℕ}
    (count : ∀ Y N : ℕ, ((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).card≤C*Y^19) :
    ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤C*Y^19 := by
  intro Y N
  exact card_image_le.trans (count Y N)

/- Pass from the packing hypothesis to bounds on all occupied blocks. -/

lemma packed_prefix {x : ℕ → ℕ} {C : ℕ} (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (count : ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤C*Y^19)
    (N Y : ℕ) (b : x N≤Y^62) :
    (((range N).filter fun i => (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card ≤
      (124+C)*Y^19+1 := by
  let P := fun i => (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496
  let A := (range N).filter fun i => x i≤Y^62 ∧ (x i).minFac^62≤(x i)^19
  let B := (range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧ P i
  have s : (range N).filter P⊆A∪B := by
    intro i hi
    obtain ⟨t,h⟩ := mem_filter.mp hi
    have l := (mono.monotone (mem_range.mp t).le).trans b
    rcases le_or_gt ((x i).minFac^62) ((x i)^19) with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨t,l,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨t,l,e,h⟩)
  have a : A.card≤124*Y^19+1 := small_count pos st np mono Y N
  let f := fun i : ℕ => i/Y^11
  have d : (B.image f).card≤C*Y^19 := count Y N
  have s' : ((range N).filter P).image f ⊆ A.image f ∪ B.image f := by
    rw [←Finset.image_union]
    exact Finset.image_mono f s
  have aa := (card_image_le (f:=f) (s:=A)).trans a
  apply (card_le_card s').trans ((card_union_le _ _).trans ?_)
  rw [add_mul]
  omega

lemma packed_rank {x : ℕ → ℕ} {C : ℕ} (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (count : ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤C*Y^19) :
    ∃ D : ℕ, 0<D ∧ ∀ N, (((range N).filter fun i =>
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image
        (fun i => i/(2*Nat.nthRoot 62 (x N))^11)).card+1 ≤ D*(Nat.nthRoot 62 (x N))^19 := by
  refine ⟨(124+C)*2^19+2,by positivity,?_⟩
  intro N
  obtain ⟨p,_,b⟩ := rounded (show 0<x N by have := pos N; omega) (by decide : 0<62)
  have m := packed_prefix pos st np mono count _ _ b
  rw [mul_pow 2 _ 19,←mul_assoc] at m
  have h := Nat.one_le_pow 19 _ p
  rw [add_mul]
  omega

lemma packed_scale {x A r : ℕ} (a : A^62≤x) (h : 2^16 ≤ r) (u : x≤(2*r)^991984) :
    (2*A)^11 ≤ 2400002*r^191990 := by
  have rp : 0<r := by omega
  have wp : 0<2*r := by positivity
  have ra : A ≤ (2*r)^16000 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 62≠0)).mp
    rw [←pow_mul]
    exact a.trans (u.trans (pow_mono_nat wp (by decide : 991984 ≤ 16000*62)))
  have s : 2*A ≤ (2*r)^16001 := by
    rw [show 16001=16000+1 by decide,pow_succ']
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ rp) ra
  have tr : (2*r)^16 ≤ r^17 := by
    rw [mul_pow,show 17=16+1 by decide,pow_succ' r 16]
    exact Nat.mul_le_mul_right _ h
  calc
    _ ≤ ((2*r)^16001)^11 := Nat.pow_le_pow_left s _
    _ ≤ ((2*r)^16)^11001 := by
      rw [←pow_mul,←pow_mul]; exact pow_mono_nat wp (by decide)
    _ ≤ (r^17)^11001 := pow_left_nat tr 11001
    _ ≤ r^191990 := by
      rw [←pow_mul]; exact pow_mono_nat rp (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

/- Combine the count of wide splits and the length of the complementary runs. -/
lemma combined_power {D a b x y r s : ℕ} (t u : ℕ)
    (l : a^r≤x) (h : b^s≤x) (bd : y≤D*(a^t*b^u)) :
    y^(r*s) ≤ D^(r*s)*x^(t*s+u*r) := by
  apply (pow_left_nat bd (r*s)).trans
  rw [mul_pow,mul_pow,pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul
  · rw [←pow_mul,show t*(r*s)=r*(t*s) by ring,pow_mul]
    exact pow_left_nat l _
  rw [←pow_mul,show u*(r*s)=s*(u*r) by ring,pow_mul]
  exact pow_left_nat h _

lemma packed_growth {x : ℕ → ℕ} {C : ℕ} (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (count : ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤C*Y^19) :
    ∃ A : ℕ, 0<A ∧ ∀ i, (i+1)^61503008 ≤ A*(x i)^30751076 := by
  obtain ⟨D,d,b⟩ := packed_rank pos st np mono count
  suffices ∀ L K : ℕ, 10^16≤L → 100+L^991984≤K →
      ∃ A : ℕ, 0<A ∧ ∀ i, (i+1)^61503008 ≤ A*(x i)^30751076 by
    exact this (10^16) _ le_rfl le_rfl
  intro L K hl hk
  let T := 2*K+19200016*D
  have tp : 0<T := by dsimp [T]; positivity
  refine ⟨T^61503008,by positivity,?_⟩
  intro i
  let a := Nat.nthRoot 62 (x i)
  let c := Nat.nthRoot 991984 (x i)
  have p : 0<x i := by have := pos i; omega
  obtain ⟨la,aa,_⟩ := rounded p (by decide : 0<62)
  obtain ⟨lc,cc,rc⟩ := rounded p (by decide : 0<991984)
  have bnd : i+1≤T*(a^19*c^191990) := by
    by_cases large : 2*K ≤ i
    · have cr : 2^16 ≤ Nat.nthRoot 991984 (x i) := by
        apply (Nat.le_nthRoot_iff (by decide : 991984≠0)).mpr
        have g : 2^16 ≤ L := (by decide : (2:ℕ)^16≤10^16).trans hl
        exact (pow_left_nat g _).trans (le_trans (by omega : L^991984 ≤ i) (mono.id_le _))
      have f := packed_frequency st np mono hl hk large rfl
        (by have : 0<Nat.nthRoot 62 (x i) := la; positivity) (packed_scale aa cr rc)
      have j := b i
      let m := (((range i).filter fun t =>
        (x t)^149 < (x t/(x t).minFac-(x t).minFac)^496).image
          (fun k => k/(2*Nat.nthRoot 62 (x i))^11)).card+1
      change m≤D*a^19 at j
      calc
        i+1 ≤ 2*i := by omega
        _ ≤ 2*(2*m*(2*(2400002*(Nat.nthRoot 991984 (x i))^191990))) := Nat.mul_le_mul_left 2 f
        _ ≤ 2*(2*(D*a^19)*(2*(2400002*(Nat.nthRoot 991984 (x i))^191990))) := by gcongr
        _ = (19200016*D)*(a^19*c^191990) := by dsimp only [c]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [T]; omega)
    have hc : 1≤c := lc
    have hpow (y n : ℕ) (h : 1≤y) : 1≤y^n := Nat.one_le_pow n y h
    have u : 1≤a^19*c^191990 := Nat.mul_pos (Nat.one_le_pow 19 a la) (hpow c 191990 hc)
    exact (show i+1≤T by dsimp [T]; omega).trans (by simpa using Nat.mul_le_mul_left T u)
  dsimp only [a,c] at bnd
  have g := combined_power 19 191990 aa cc bnd
  rw [show 62*991984=61503008 by decide,show 19*991984+191990*62=30751076 by decide] at g
  exact g

/- Logarithmic weights and a common estimate for the omitted factors. -/
open ArithmeticFunction hiding log
open Real

lemma grows {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) : n < (σ 1 n - 1) := by
  obtain ⟨d,hd,hlo,hhi⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have := divisor_gain hd hlo hhi
  omega

lemma charges {p : ℕ} (hp : p.Prime) : 0<((p:ℝ)-1)⁻¹ ∧ ((p:ℝ)-1)⁻¹≤2*(p:ℝ)⁻¹ := by
  have lo : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  constructor
  · exact inv_pos.mpr (by linarith)
  · rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma geometric {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range (k+1), (p:ℝ)^j) ≤ (p:ℝ)^k*(1+((p:ℝ)-1)⁻¹) := by
  have lo : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have one : (p:ℝ)≠1 := by linarith
  have eq : (p:ℝ)*((p:ℝ)-1)⁻¹=1+((p:ℝ)-1)⁻¹ := by field_simp; ring
  induction k with
  | zero => simp [hp.one_lt.le]
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith only [ih,congrArg (fun v : ℝ => (p:ℝ)^k*v) eq]

theorem step_bound (n : ℕ) (hn : 1<n) (hc : ¬ n.Prime) :
    log ((σ 1 n - 1 : ℕ)) ≤ log n + ∑ p ∈ n.primeFactors, log (1+((p:ℝ)-1)⁻¹) := by
  have nz : n≠0 := by omega
  have baseN : (∏ p ∈ n.primeFactors, p^(n.factorization p))=n := Nat.prod_factorization_pow_eq_self nz
  have base : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p))=(n:ℝ) := by exact_mod_cast baseN
  have s := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) nz
  simp only [mul_one] at s
  have sr : ((σ 1 n:ℕ):ℝ) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), (p:ℝ)^i := by exact_mod_cast s
  have prod : ((σ 1 n - 1 : ℕ):ℝ)≤n*∏ p ∈ n.primeFactors, (1+((p:ℝ)-1)⁻¹) := by
    have first : (σ 1 n - 1 : ℕ)≤σ 1 n := Nat.sub_le ..
    calc
      _ ≤ ((σ 1 n:ℕ):ℝ) := by exact_mod_cast first
      _ = _ := sr
      _ ≤ ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)*(1+((p:ℝ)-1)⁻¹) :=
        prod_le_prod (by intros; positivity) (fun p h => geometric (Nat.prime_of_mem_primeFactors h) _)
      _ = _ := by rw [prod_mul_distrib,base]
  have pp : 0<((σ 1 n - 1 : ℕ):ℝ) := by exact_mod_cast (show 0<(σ 1 n - 1 : ℕ) from (by omega : 0<n).trans_le (grows hn hc).le)
  have g := log_le_log pp prod
  rw [log_mul (by positivity) (prod_ne_zero_iff.mpr (by intro p hp; have := (charges (Nat.prime_of_mem_primeFactors hp)).1; positivity)),log_prod (by intro p hp; have := (charges (Nat.prime_of_mem_primeFactors hp)).1; positivity)] at g
  exact g

lemma radical_log {x : ℕ} (xp : 0<x) :
    ∑ p ∈ x.primeFactors, log p ≤ log x := by
  rw [←log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply log_le_log (prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd xp x.prod_primeFactors_dvd)

lemma tail {x N : ℕ} (xp : 0<x) (ng : 1<N) :
    ∑ p ∈ x.primeFactors with N < p, ((p:ℝ)-1)⁻¹ ≤ log x/((N:ℝ)*log N) := by
  have nl : (0:ℝ)<log N := log_pos (by exact_mod_cast ng)
  have pos : (0:ℝ)<N*log N := by positivity
  apply (le_div_iff₀ pos).mpr
  rw [sum_mul]
  apply le_trans (sum_le_sum (g:=fun p : ℕ => log p) ?_)
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans (radical_log xp)
  · intro p h
    have g := (mem_filter.mp h).2
    have low : (N:ℝ)≤(p:ℝ)-1 := by
      have a : (N:ℝ)+1 ≤ p := by exact_mod_cast g
      linarith
    have np : (0:ℝ)<N := by positivity
    have logle := log_le_log (show 0<(N:ℝ) by positivity) (show (N:ℝ) ≤ p by exact_mod_cast g.le)
    rw [mul_comm,←div_eq_mul_inv, div_le_iff₀ (by linarith : (0:ℝ) < p-1)]
    calc (N:ℝ)*log N≤((p:ℝ)-1)*log p := mul_le_mul low logle nl.le (by linarith)
         _ = _ := mul_comm ..

lemma charge_log {p : ℕ} (pr : p.Prime) :
    0≤log (1+((p:ℝ)-1)⁻¹) ∧ log (1+((p:ℝ)-1)⁻¹)≤((p:ℝ)-1)⁻¹ := by
  have h := (charges pr).1
  refine ⟨log_nonneg (by linarith),?_⟩
  simpa using log_le_sub_one_of_pos (show (0:ℝ)<1+((p:ℝ)-1)⁻¹ by positivity)

lemma coarse_card {x b : ℕ} (xp : 1<x)
    (high : ∀ p∈x.primeFactors, b < p → x ≤ p^9) :
    (x.primeFactors.filter (fun p => b < p)).card ≤ 9 := by
  let S := x.primeFactors.filter fun p => b < p
  have lp : 0<log x := log_pos (by exact_mod_cast xp)
  have term (p : ℕ) (hp : p∈S) : log x ≤ 9*log p := by
    obtain ⟨f,t⟩ := mem_filter.mp hp
    have l := log_le_log (show 0<(x:ℝ) by positivity)
      (show (x:ℝ)≤(p:ℝ)^9 by exact_mod_cast high p f t)
    simpa only [log_pow,Nat.cast_ofNat] using l
  have sub : S ⊆ x.primeFactors := filter_subset ..
  have bnd := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p) sub
    (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans
    (radical_log xp.ne_zero.bot_lt)
  have v := sum_le_sum term
  rw [sum_const,nsmul_eq_mul,←mul_sum] at v
  change S.card≤9
  have g : (S.card:ℝ)≤9 := le_of_mul_le_mul_right
    (v.trans (mul_le_mul_of_nonneg_left bnd (by norm_num))) lp
  exact_mod_cast g

lemma row_bound {x b : ℕ} {z : ℝ} (xp : 1<x) (zp : 0≤z)
    (high : ∀ p∈x.primeFactors, b < p → x ≤ p^9)
    (charge : ∀ p∈x.primeFactors, b < p → z ≤ p) :
    (∑ p∈x.primeFactors.filter (fun p => b < p), ((p:ℝ)-1)⁻¹)*z ≤ 18 := by
  rw [sum_mul]
  let S := x.primeFactors.filter fun p => b < p
  have v (p) (hp : p∈S) : ((p:ℝ)-1)⁻¹*z≤2 := by
    obtain ⟨f,d⟩ := mem_filter.mp hp
    have q := Nat.prime_of_mem_primeFactors f
    have t := charge p f d
    have h : (0:ℝ) < p := by exact_mod_cast q.pos
    apply (mul_le_mul_of_nonneg_right (charges q).2 zp).trans
    have a : (p:ℝ)⁻¹*z≤1 := (inv_mul_le_iff₀ h).mpr (by simpa)
    rw [mul_assoc]
    linarith only [a]
  have k := sum_le_sum v
  rw [sum_const,nsmul_eq_mul] at k
  have c : (S.card:ℝ)≤9 := by exact_mod_cast coarse_card xp high
  exact k.trans (by linarith)

/- Dyadic bounds using the least prime divisor. -/

lemma least_band {x : ℕ → ℕ} (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x) {S : Finset ℕ} {k : ℕ}
    (h : ∀ i∈S, Nat.log 2 (x i)=k) :
    ∑ i∈S, ((x i).minFac:ℝ)⁻¹ ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  let m := S.min' ne
  let j := S.max' ne
  have lm : m∈S := min'_mem S ne
  have lj : j∈S := max'_mem S ne
  have mj : m≤j := min'_le S _ lj
  have lower (i) (hi : i∈S) : (2:ℝ)^k ≤ x i := by
    rw [←h i hi]
    exact_mod_cast Nat.pow_log_le_self 2 (show x i≠0 by have := pos i; omega)
  have upper : (x j:ℝ)<2^k*2 := by
    rw [←h j lj,←pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) (x j)
  have pp (i) : (1:ℝ) ≤ (x i).minFac := by exact_mod_cast Nat.minFac_pos _
  have step (i) (hi : i ∈ S.erase j) :
      (2:ℝ)^k*((x i).minFac:ℝ)⁻¹ ≤ (x (i+1):ℝ)-x i := by
    have gain : ((x i).minFac+1:ℝ)*x i ≤ ((x i).minFac:ℝ)*x (i+1) := by
      rw [st]
      exact_mod_cast from_small (pos i) (np i)
    rw [←div_eq_mul_inv, div_le_iff₀ (by linarith [pp i] : (0:ℝ)<(x i).minFac)]
    linarith only [gain,lower i (mem_of_mem_erase hi)]
  have sub : S.erase j ⊆ Ico m j := by
    intro i hi
    obtain ⟨t,r⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨min'_le _ _ r,lt_of_le_of_ne (le_max' _ _ r) t⟩
  have natural (i) (_ : i ∈ Ico m j) (_ : i ∉ S.erase j) :
      (0:ℝ)≤(x (i+1):ℝ)-x i :=
    sub_nonneg.mpr (by exact_mod_cast (mono (Nat.lt_succ_self i)).le)
  have a := (sum_le_sum step).trans (sum_le_sum_of_subset_of_nonneg sub natural)
  rw [←mul_sum,sum_Ico_sub (fun i => (x i:ℝ)) mj] at a
  have b : ∑ i∈S.erase j, ((x i).minFac:ℝ)⁻¹ ≤ 1 :=
    le_of_mul_le_mul_left (by linarith only [a,lower m lm,upper]) (by positivity : 0<(2:ℝ)^k)
  have c : ((x j).minFac:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (pp j)
  rw [←sum_erase_add _ _ lj]
  linarith only [b,c]

lemma relative_row {x b u : ℕ} (up : 0<u) (cut : x.minFac*x.primeFactors.card*u ≤ b) :
    ∑ q∈x.primeFactors.filter (fun q => b < q), ((q:ℝ)-1)⁻¹ ≤
      (x.minFac:ℝ)⁻¹*(u:ℝ)⁻¹ := by
  have pp : (0:ℝ)<x.minFac := by exact_mod_cast Nat.minFac_pos _
  let S := x.primeFactors.filter fun q => b < q
  rcases x.primeFactors.eq_empty_or_nonempty with e|e
  · simp only [e,filter_empty,sum_empty]
    positivity
  have cp : (0:ℝ) < x.primeFactors.card := by exact_mod_cast card_pos.mpr e
  rw [←mul_inv,←one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ cp
  rw [one_mul, mul_assoc, sum_mul]
  have v (q) (hq : q∈S) :
      ((q:ℝ)-1)⁻¹*((x.minFac:ℝ)*u*x.primeFactors.card) ≤ 1 := by
    obtain ⟨f,d⟩ := mem_filter.mp hq
    have l : (1:ℝ)<q := by exact_mod_cast (Nat.prime_of_mem_primeFactors f).one_lt
    rw [inv_mul_le_iff₀ (by linarith : (0:ℝ)<q-1),mul_one,mul_right_comm]
    have t : (x.minFac:ℝ)*x.primeFactors.card*u+1 ≤ q := by exact_mod_cast cut.trans_lt d
    linarith
  have h := sum_le_sum v
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (by exact_mod_cast (card_le_card (show S ⊆ x.primeFactors from filter_subset ..)))

theorem relative_cost {x b w : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (wp : ∀ k, 0<w k) (ws : Summable (fun k => (w k:ℝ)⁻¹))
    (hb : ∀ i, P i → (x i).minFac*(x i).primeFactors.card*w (Nat.log 2 (x i))≤b i) :
    ∃ U : ℝ, ∀ N, ∑ i∈(range N).filter P,
        ∑ q∈(x i).primeFactors.filter (fun q => b i < q), ((q:ℝ)-1)⁻¹ ≤ U := by
  have su := ws.mul_left 2
  refine ⟨∑' k, 2*(w k:ℝ)⁻¹,fun N => ?_⟩
  let S := (range N).filter P
  let a := fun i => Nat.log 2 (x i)
  let f (i) := ∑ q∈(x i).primeFactors.filter (fun q => b i < q), ((q:ℝ)-1)⁻¹
  have h (i) (hi : i∈S) : a i∈S.image a := mem_image_of_mem _ hi
  rw [←sum_fiberwise_of_maps_to h f]
  apply le_trans _ (su.sum_le_tsum (S.image a) (fun _ _ => by positivity))
  apply sum_le_sum
  intro k _
  let R := S.filter fun i => a i=k
  have z (i) (hi : i∈R) : a i=k := (mem_filter.mp hi).2
  have v (i) (hi : i∈R) : f i ≤ ((x i).minFac:ℝ)⁻¹*(w k:ℝ)⁻¹ := by
    rw [←z i hi]
    exact relative_row (wp _) (hb i (mem_filter.mp (mem_filter.mp hi).1).2)
  apply (sum_le_sum v).trans
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (least_band pos st np mono z) (by positivity)

/- Bound the total cost of all prime divisors on narrow rows by a convergent power series. -/

lemma balanced_upper {x p : ℕ} (np : ¬x.Prime) (f : p∈x.primeFactors)
    (cl : (x/x.minFac-x.minFac)^496≤x^149) : x≤100*p^2 := by
  have pp := Nat.prime_of_mem_primeFactors f
  by_cases big : 100≤x
  · have b := close_factors big np cl
    have l := Nat.minFac_le_of_dvd pp.two_le (Nat.mem_primeFactors.mp f).2.1
    have q : x/x.minFac≤2*p := by have := b.2.2.2.2.2.2; omega
    exact (b.2.2.2.2.2.1.le.trans (Nat.mul_le_mul l q)).trans (by
      rw [mul_left_comm p 2 p,←sq]; exact Nat.mul_le_mul_right _ (by decide))
  have t : 1 ≤ p^2 := Nat.one_le_pow _ _ pp.pos
  omega

lemma raised_close {i x p A L r s : ℕ} (l : 100≤L) (lo : (i+1)^r≤A*x^s)
    (np : ¬x.Prime) (f : p∈x.primeFactors)
    (cl : (x/x.minFac-x.minFac)^496≤x^149) :
    (i+1)^r≤(A*L^s)*p^(2*s) := by
  have bound : x≤L*p^2 := (balanced_upper np f cl).trans (Nat.mul_le_mul_right _ l)
  apply lo.trans
  apply (Nat.mul_le_mul_left A (pow_left_nat bound _)).trans_eq
  rw [mul_pow,←pow_mul,←mul_assoc]

lemma large_enough {x p : ℕ} (pr : p.Prime) (l : x≤100*p^2) : x ≤ p^9 := by
  have h : 100 ≤ p^7 := le_trans (by decide : 100≤2^7) (pow_left_nat pr.two_le 7)
  exact l.trans ((Nat.mul_le_mul_right _ h).trans_eq (pow_add p 7 2).symm)

open Real

lemma close_sum {b : ℕ → ℕ} {x : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (pos : ∀ i, 1<x i) (v : ℕ → ℕ) (one : ∀ i, P i → 0<v i)
    (inj : ∀ i j, P i → P j → v i=v j → i=j)
    {A B D : ℕ} (dp : 0<D) (bp : 0<B) (ba : B<A)
    (high : ∀ i, P i → ∀ p∈(x i).primeFactors, b i < p → x i ≤ p^9)
    (growth : ∀ i, P i → ∀ p∈(x i).primeFactors, b i < p → (v i)^A≤D*p^B) :
    ∃ C : ℝ, ∀ N, ∑ i∈(range N).filter P,
      ∑ p∈(x i).primeFactors.filter (fun p => b i < p), ((p:ℝ)-1)⁻¹ ≤ C := by
  let a := (A:ℝ)/B
  have bpR : (0:ℝ)<B := by exact_mod_cast bp
  have ap : 1<a := (one_lt_div bpR).mpr (by exact_mod_cast ba)
  let f := fun j : ℕ => (18*(D:ℝ))*((j:ℝ)^a)⁻¹
  have fin : Summable f := (Real.summable_nat_rpow_inv.mpr ap).mul_left _
  refine ⟨∑' j, f j,?_⟩
  intro N
  let S := (range N).filter P
  have vinj : Set.InjOn v (↑S) := fun i hi j hj eq =>
    inj i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 eq
  apply le_trans _ (fin.sum_le_tsum (S.image v) (fun _ _ => by dsimp [f]; positivity))
  rw [sum_image vinj]
  apply sum_le_sum
  intro i hi
  have h : P i := (mem_filter.mp hi).2
  have vp : (0:ℝ)<v i := by exact_mod_cast one i h
  let y := (v i:ℝ)^a
  have yp : 0<y := rpow_pos_of_pos vp _
  have vbound (p) (pr : p∈(x i).primeFactors) (r : b i < p) : y/(D:ℝ) ≤ p := by
    have lt : (v i)^A≤(D*p)^B := by
      rw [mul_pow]
      exact (growth i h p pr r).trans (Nat.mul_le_mul_right _ (pow_grows_nat bp.ne' _))
    have t : y^B ≤ ((D:ℝ)*p)^B := by
      dsimp only [y]
      rw [←rpow_mul_natCast vp.le,show a*(B:ℝ)=A from div_mul_cancel₀ _ bpR.ne',rpow_natCast]
      exact_mod_cast lt
    have l := (pow_le_pow_iff_left₀ yp.le (by positivity) bp.ne').mp t
    exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have z := row_bound (pos i) (by positivity) (high i h) vbound
  change _≤18*(D:ℝ)*y⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ yp]
  rwa [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<D)] at z

/- The threshold may vanish on every narrow split. -/

lemma packed_skipped_cost {b w : ℕ → ℕ} {x : ℕ → ℕ} {C : ℕ} (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (count : ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤C*Y^19)
    (wp : ∀ k, 0<w k) (ws : Summable (fun k => (w k:ℝ)⁻¹))
    (hb : ∀ i, (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496 →
      (x i).minFac*(x i).primeFactors.card*w (Nat.log 2 (x i))≤b i) :
    ∃ K : ℝ, ∀ N, ∑ i∈range N,
      ∑ p∈(x i).primeFactors.filter (fun p => b i < p), ((p:ℝ)-1)⁻¹ ≤ K := by
  let P := fun i => (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496
  obtain ⟨U,u⟩ := relative_cost (P:=P) pos st np mono wp ws hb
  obtain ⟨A,ap',low⟩ := packed_growth pos st np mono count
  have high (i) (h : ¬P i) (p) (pr : p∈(x i).primeFactors) (_ : b i < p) : x i ≤ p^9 :=
    large_enough (Nat.prime_of_mem_primeFactors pr) (balanced_upper (np i) pr (le_of_not_gt h))
  have t (i) (h : ¬P i) (p) (pr : p∈(x i).primeFactors) (_ : b i < p) :
      (i+1)^61503008≤(A*(100+A)^30751076)*p^(2*30751076) :=
    raised_close (Nat.le_add_right 100 A) (low i) (np i) pr (le_of_not_gt h)
  have k : 0<A*(100+A)^30751076 := by positivity
  obtain ⟨V,l⟩ := close_sum (P:=fun i => ¬P i) pos (fun i => i+1) (fun _ _ => Nat.succ_pos _)
    (fun _ _ _ _ h => Nat.succ.inj h) k (by decide : 0<2*30751076) (by decide : 2*30751076<61503008) high t
  refine ⟨U+V,fun N => ?_⟩
  rw [←sum_filter_add_sum_filter_not _ P]
  exact add_le_add (u N) (l N)

/- Bound log height by visits to the selected factors with logarithmic weights. -/
open Real

open Real

lemma split_step (t : ℕ) {x N : ℕ} (xp : 1<x) (np : ¬x.Prime) (ng : 1<N) :
    log (σ 1 x - 1 : ℕ) ≤ log x +
      (∑ p ∈ Nat.primesLE N, if p ∣ x ∧ p≤t then log (1+((p:ℝ)-1)⁻¹) else 0) +
      (∑ p ∈ (x).primeFactors.filter (fun p => t < p), ((p:ℝ)-1)⁻¹) + log x/((N:ℝ)*log N) := by
  let P := x.primeFactors
  let f := fun p : ℕ => log (1+((p:ℝ)-1)⁻¹)
  let R := P.filter fun p => p≤t
  have sub : R.filter (·≤N) ⊆ (Nat.primesLE N).filter (fun p => p ∣ x ∧ p≤t) := by
    intro p h
    obtain ⟨mem,le⟩ := mem_filter.mp h
    obtain ⟨h,g⟩ := mem_filter.mp mem
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,dv,g⟩
  have a := sum_le_sum_of_subset_of_nonneg (f:=f) sub
    (fun p hp _ => (charge_log (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1)
  conv_rhs at a => rw [sum_filter]
  have sub' : R.filter (N<·) ⊆ P.filter (N<·) := filter_subset_filter _ (filter_subset ..)
  have b := (sum_le_sum_of_subset_of_nonneg (f:=f) sub' (fun _ hp _ =>
    (charge_log (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1)).trans
    ((sum_le_sum (fun p hp => (charge_log
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2)).trans (tail (by omega : 0<x) ng))
  have d : ∑ p∈P.filter (fun p => t < p), f p ≤
      ∑ p∈P.filter (fun p => t < p), ((p:ℝ)-1)⁻¹ := sum_le_sum fun p hp =>
    (charge_log (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2
  have c := sum_filter_add_sum_filter_not P (fun p => p≤t) f
  have e := sum_filter_add_sum_filter_not R (·≤N) f
  simp only [not_le] at c e
  have g := step_bound x xp np
  dsimp only [P,R,f] at a b c d e
  linarith only [a,b,c,d,e,g]

theorem packed_total_price {b u : ℕ → ℕ} {x : ℕ → ℕ} {B : ℕ} (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (count : ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤B*Y^19)
    (wp : ∀ k, 0<u k) (ws : Summable (fun k => (u k:ℝ)⁻¹))
    (hb : ∀ i, (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496 →
      (x i).minFac*(x i).primeFactors.card*u (Nat.log 2 (x i))≤b i) :
    ∃ C : ℝ, ∀ N : ℕ, 1<N → log (x N) ≤ C +
      (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p≤b i).card:ℝ) * log (1+((p:ℝ)-1)⁻¹)) + log (x N)/log N := by
  obtain ⟨C,cap⟩ := packed_skipped_cost pos st np mono count wp ws hb
  refine ⟨C+log (x 0),?_⟩
  intro N ng
  have nl : 0<log N := log_pos (by exact_mod_cast ng)
  let w (i : ℕ) := ∑ p ∈ Nat.primesLE N, if p ∣ x i ∧ p≤b i then log (1+((p:ℝ)-1)⁻¹) else 0
  let row (i : ℕ) := (∑ p ∈ (x i).primeFactors.filter (fun p => b i < p), ((p:ℝ)-1)⁻¹)
  let E := log (x N)/((N:ℝ)*log N)
  have one (i : ℕ) (hi : i ∈ range N) :
      log (x (i+1))-log (x i) ≤ w i + row i + E := by
    have h := split_step (b i) (pos i) (np i) ng
    rw [←st] at h
    have hl := log_le_log (show 0<(x i:ℝ) by have := pos i; positivity)
      (show (x i:ℝ)≤x N by exact_mod_cast mono.monotone (mem_range.mp hi).le)
    have hE : log (x i)/((N:ℝ)*log N) ≤ E := by dsimp only [E]; gcongr
    change log (x (i+1)) ≤ log (x i) + w i + row i + _ at h
    linarith only [h,hE]
  have swap : (∑ i ∈ range N, w i) = (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p≤b i).card:ℝ) * log (1+((p:ℝ)-1)⁻¹)) := by
    unfold w
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp only [←sum_filter,sum_const,nsmul_eq_mul]
  have v := sum_le_sum one
  rw [sum_range_sub (fun i => log (x i)),sum_add_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,swap,
    show (N:ℝ)*E=log (x N)/log N by dsimp only [E]; field_simp] at v
  have lim : ∑ i ∈ range N, row i ≤ C := cap N
  linarith only [lim,v]

/- Keep the full logarithmic coefficient with a bounded additive loss. -/
open Real Filter

lemma log_bounds {C a X t s T : ℝ} (a0 : 0≤a)
    (low : 61503008*t≤a+30751076*X) (upper : X≤C+s+X/t)
    (large : 1<t) (dom : C+a+3≤T) :
    (61503008/30751076)*t ≤ T+s := by
  have tp : 0<t := zero_lt_one.trans large
  have fac : 0≤1-1/t := sub_nonneg.mpr ((div_le_iff₀ tp).mpr (by linarith))
  have y : (61503008/30751076)*t-a≤X := by linarith only [low,a0]
  have z := mul_le_mul_of_nonneg_right y fac
  rw [mul_sub,mul_sub X,mul_one,mul_one,mul_one_div,mul_one_div,
    sub_div,mul_div_cancel_right₀ _ tp.ne'] at z
  linarith only [z,upper,dom,div_nonneg a0 tp.le]

lemma log_scale {i x A r s : ℕ} (p : 0 < i) (q : 0<x) (a : 0<A) (le : (i+1)^r≤A*x^s) :
    (r:ℝ)*log i ≤ log A+s*log x := by
  have t := (pow_left_nat (Nat.le_succ i) r).trans le
  have h := log_le_log (show 0<(i:ℝ)^r by positivity)
    (show (i:ℝ)^r≤A*(x:ℝ)^s by exact_mod_cast t)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow] at h

theorem packed_barrier {b u : ℕ → ℕ} {x : ℕ → ℕ} {B : ℕ} (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    (count : ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
      (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤B*Y^19)
    (wp : ∀ k, 0<u k) (ws : Summable (fun k => (u k:ℝ)⁻¹))
    (hb : ∀ i, (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496 →
      (x i).minFac*(x i).primeFactors.card*u (Nat.log 2 (x i))≤b i) :
    ∃ T : ℕ, ∀ N≥T, (61503008/30751076)*log N ≤ T+
      (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p≤b i).card:ℝ) * log (1+((p:ℝ)-1)⁻¹)) := by
  obtain ⟨A,ap,low⟩ := packed_growth pos st np mono count
  obtain ⟨C,cap⟩ := packed_total_price pos st np mono count wp ws hb
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1)
  obtain ⟨K,hK⟩ := exists_nat_gt (C+log A+3)
  refine ⟨J+K+2,?_⟩
  intro N hn
  have tl : 1<log N := hJ N (by omega)
  have tg : C+log A+3≤↑(J+K+2:ℕ) := hK.le.trans (by exact_mod_cast (by omega : K≤J+K+2))
  have pos' := pos N
  have v := log_scale (by omega : 0<N) (by omega : 0<x N) ap (low N)
  push_cast at v
  exact log_bounds (log_nonneg (by exact_mod_cast ap)) v (cap N (by omega)) tl tg

theorem prime_below {n i : ℕ} (hp : ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime) :
    ∃ j : ℕ, (fun m : ℕ => σ 1 m - 1)^[j] n < j^2 := by
  let f := fun m : ℕ => σ 1 m - 1
  let p := f^[i] n
  have fp : f p = p := by
    change σ 1 p-1=p
    rw [prime_sigma (show p.Prime from hp),Nat.add_sub_cancel]
  refine ⟨p+1+i,?_⟩
  change f^[p+1+i] n < (p+1+i)^2
  rw [Function.iterate_add_apply,Function.iterate_fixed fp]
  exact lt_of_lt_of_le (by omega : p < p+1+i) (pow_grows_nat (by decide) _)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.H1 := by
  intro h1 h2 n hn
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  by_cases hit : ∃ i, (x i).Prime
  · obtain ⟨i,hi⟩ := hit
    exact prime_below (n:=n) (i:=i) hi
  push Not at hit
  have st (i) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have res (i) : x i%3=2 ∨ x i%4=3 := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [st]
      have d := OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.sigma_trap ih
      have p := ArithmeticFunction.sigma_pos 1 _ (show x i≠0 by omega)
      omega
  have mon : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [st]
    by_contra! le
    have h := Nat.sqrt_le_sqrt le
    have g := OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.sqrt_growth (res i) (hit i)
    omega
  have pos (i) : 1<x i := by have := res i; omega
  obtain ⟨C,bd⟩ := h2 n hn
  have count : ∀ Y N : ℕ, (((range N).filter fun i => x i≤Y^62 ∧ (x i)^19 < (x i).minFac^62 ∧
    (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496).image (fun i => i/Y^11)).card≤C*Y^19 := by
    intro Y N
    simp only [show (496:ℕ)=248*2 by decide,pow_mul]
    exact bd Y N
  obtain ⟨u,wp,ws,low⟩ := h1 n hn
  let b := fun i => if (x i)^149 < ((x i/(x i).minFac-(x i).minFac)^248)^2 then
    (x i).minFac*(x i).primeFactors.card*u (Nat.log 2 (x i)) else 0
  have hb (i) (h : (x i)^149 < (x i/(x i).minFac-(x i).minFac)^496) :
      (x i).minFac*(x i).primeFactors.card*u (Nat.log 2 (x i))≤b i := by
    simp only [show (496:ℕ)=248*2 by decide,pow_mul] at h
    dsimp only [b]
    rw [if_pos h]
  obtain ⟨T,t⟩ := packed_barrier pos st hit mon count wp ws hb
  obtain ⟨N,late,v⟩ := low T
  exact (v.not_ge (t N late)).elim

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R3
