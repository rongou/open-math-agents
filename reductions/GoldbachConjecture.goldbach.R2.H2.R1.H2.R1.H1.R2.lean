import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
import Mathlib

/-!
# An integer certificate and a character second moment for the centered Goldbach error

For 50000 < n ≤ 100000, it suffices to sum integer scores on the same
thirty odd squarefree moduli for every n, omitting those not coprime to n.
The integer bit lengths of 512th powers give one-sided bounds on log p.
Each of the two rounding errors is between zero and n after the local
sum is multiplied by the totient, so their difference costs at most n.

For n > 100000, use orthogonality before taking absolute values, keeping
the phases evaluated at n. The total principal-character correction is
at most n/200. Weighted Cauchy–Schwarz then leaves 3n/25 for the
nonprincipal part. The corresponding second moment is the analytic input.

The totient inequalities and character orthogonality lemmas are adapted
from the merged LTS proofs identified below, including work of Jonas
Whidden (@kimihiro64, Apache 2.0) on Bombieri–Vinogradov.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2
open Finset

/-- A finite integer test. Each prime is replaced by the leading bit position of
its 512th power. The numerator allowance n pays for both rounding errors. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → n ≤ 100000 → Even n →
  let P := (Icc 1 n).filter Nat.Prime
  let L := fun p : ℕ => (p^512).log2
  let S := ∑ p ∈ P, L p
  let R := fun d : ℕ => ∑ p ∈ P.filter (fun p => d ∣ n-p), L p
  (∑ d ∈ ((Icc 2 76).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d)).filter
      (fun d => d.Coprime n),
    (L d + 1) * ((Nat.dist (d.totient * R d) S + n) / d.totient + 1)) ≤ 65536*n

open scoped Classical

/-- A weighted second moment of the nonprincipal character sums, retaining
the relative phases of the characters at each modulus. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 n).filter Nat.Prime
  let S := (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d)
  let w := fun d : ℕ => Real.log d / (d.totient : ℝ)
  let B := fun d : ℕ => ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
    χ ((n : ZMod d)⁻¹) * ∑ p ∈ P, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
  (∑ d ∈ S, w d) * (∑ d ∈ S, w d * ‖B d‖^2) ≤ (3 * (n:ℝ) / 25)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/825223b6eb46a32549080dc72f5d6dd935a0f014/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.lean#L17-L52 (via LTS Wiki)
lemma odd_of_coprime_even {d n : ℕ} (hd : d.Coprime n) (hn : Even n) :
    ¬ 2 ∣ d := by
  intro h
  have h' : 2 ∣ Nat.gcd d n := Nat.dvd_gcd h hn.two_dvd
  rw [hd.gcd_eq_one] at h'
  norm_num at h'

lemma to_squarefree (n D : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * f d) =
    ∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d), Real.log d * f d := by
  rw [← filter_filter]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases h : Squarefree d
  · have ha : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h
    rw [if_pos h, ha, one_mul]
  · simp [h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private lemma bit_bounds {p : ℕ} (hp : 0 < p) :
    Real.log 2 / 512 * ((p^512).log2 : ℝ) ≤ Real.log p ∧
    Real.log p ≤ Real.log 2 / 512 * (((p^512).log2 : ℝ)+1) := by
  let u := (p^512).log2
  have hlo : 2^u ≤ p^512 := Nat.log2_self_le (by positivity)
  have hhi : p^512 < 2^(u+1) := Nat.lt_log2_self
  have h₁ := Real.log_le_log (by positivity : 0 < (2:ℝ)^u)
    (show (2:ℝ)^u ≤ (p:ℝ)^512 by exact_mod_cast hlo)
  have h₂ := Real.log_le_log (by positivity : 0 < (p:ℝ)^512)
    (show (p:ℝ)^512 ≤ 2^(u+1) by exact_mod_cast hhi.le)
  rw [Real.log_pow, Real.log_pow] at h₁ h₂
  push_cast at h₁ h₂
  change Real.log 2 / 512 * (u:ℝ) ≤ _ ∧ _ ≤ Real.log 2 / 512 * ((u:ℝ)+1)
  constructor <;> linarith only [h₁,h₂]

private lemma bit_sum {s : Finset ℕ} (h : ∀ p ∈ s, 0 < p) :
    let r := Real.log 2 / 512
    let b := ∑ p ∈ s, (p^512).log2
    let v := ∑ p ∈ s, Real.log (p:ℝ)
    r * b ≤ v ∧ v ≤ r * b + r * s.card := by
  dsimp only
  rw [Nat.cast_sum, ← mul_add, mul_sum]
  constructor
  · exact sum_le_sum fun p hp => (bit_bounds (h p hp)).1
  · have ht : (∑ p ∈ s, (((p^512).log2:ℝ)+1)) =
        (∑ p ∈ s, ((p^512).log2:ℝ)) + (s.card:ℝ) := by simp [sum_add_distrib]
    rw [← ht, mul_sum]
    exact sum_le_sum fun p hp => (bit_bounds (h p hp)).2

private lemma dist_cast (x y : ℕ) : (Nat.dist x y : ℝ) = |(x:ℝ)-y| := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

/-- Both rounding errors belong to [0, r n] after multiplying through by φ.
Consequently the difference costs at most r n. -/
private lemma rounded_error {t b c n i j : ℕ} {x y r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hx : r * b ≤ x ∧ x ≤ r * b + r * i)
    (hy : r * c ≤ y ∧ y ≤ r * c + r * j)
    (hi : t*i ≤ n) (hj : j ≤ n) :
    |x - y / t| ≤ r * (((Nat.dist (t*b) c + n) / t + 1 : ℕ) : ℝ) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hu : (t:ℝ) * (r * i) ≤ r * n := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hr
  have hv := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ n) hr
  have hu' := mul_le_mul_of_nonneg_left hx.2 ht'.le
  have hl' := mul_le_mul_of_nonneg_left hx.1 ht'.le
  have hB : |(t:ℝ)*x - y| ≤ r * ((Nat.dist (t*b) c : ℝ) + n) := by
    rw [dist_cast, Nat.cast_mul]
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self ((t:ℝ)*b - c)) hr
    have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs ((t:ℝ)*b - c)) hr
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hu,hv,hu',hl',hy.1,hy.2]
  have hdiv := Nat.lt_mul_div_succ (Nat.dist (t*b) c + n) ht
  have castdiv : (Nat.dist (t*b) c : ℝ) + n ≤ (t:ℝ) *
      (((Nat.dist (t*b) c + n) / t + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv.le
  apply (mul_le_mul_iff_right₀ ht').mp
  rw [← abs_of_pos ht', ← abs_mul, abs_of_pos ht',
    mul_sub, mul_div_cancel₀ _ ht'.ne', mul_left_comm (t:ℝ)]
  exact hB.trans (mul_le_mul_of_nonneg_left castdiv hr)

private lemma progression_card {n d : ℕ} (hn : 2 < n) (he : Even n) (hd : 0 < d) :
    let P := (Icc 1 n).filter Nat.Prime
    d.totient * (P.filter (fun p => d ∣ n-p)).card ≤ n := by
  let P := (Icc 1 n).filter Nat.Prime
  let R := P.filter (fun p => d ∣ n-p)
  have spec (p) (hp : p ∈ R) : p < n ∧ d ∣ n-p := by
    obtain ⟨h,hdiv⟩ := mem_filter.mp hp
    obtain ⟨hi,hprime⟩ := mem_filter.mp h
    refine ⟨lt_of_le_of_ne (mem_Icc.mp hi).2 ?_,hdiv⟩
    rintro rfl
    have := hprime.even_iff.mp he
    omega
  have hcard : R.card ≤ (Icc 1 (n/d)).card := by
    apply card_le_card_of_injOn (fun p => (n-p)/d)
    · intro p hp
      obtain ⟨hle,hdiv⟩ := spec p hp
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hd,
        Nat.div_le_div_right (Nat.sub_le n p)⟩
    · intro p hp q hq heq
      obtain ⟨hp',hpd⟩ := spec p hp
      obtain ⟨hq',hqd⟩ := spec q hq
      have hh := congrArg (fun z => d*z) heq
      dsimp only at hh
      rw [Nat.mul_div_cancel' hpd, Nat.mul_div_cancel' hqd] at hh
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.mul_le_mul (Nat.totient_le d) hcard).trans (Nat.mul_div_le n d)

private lemma small_cutoff {n : ℕ} (hn : 50000 < n) (hu : n ≤ 100000) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 76 := by
  have ht (a : ℕ) (ha : a^4 ≤ n) : a ≤ Nat.sqrt (Nat.sqrt n) := by
    rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]
    exact ha
  have hq := ht 14 (by norm_num; omega)
  have hx : n < 77^2 * Nat.sqrt (Nat.sqrt n) := by
    by_cases h : n < 16^4
    · omega
    have h' := ht 16 (by omega)
    by_cases h'' : n < 17^4
    · omega
    have h''' := ht 17 (by omega)
    omega
  apply Nat.lt_succ_iff.mp
  exact Nat.sqrt_lt'.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)

private lemma small_case (test : H1) {n : ℕ}
    (hn : 50000 < n) (hu : n ≤ 100000) (he : Even n) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let P := (Icc 1 n).filter Nat.Prime
    let θ := ∑ p ∈ P, Real.log (p:ℝ)
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d),
      Real.log d * |(∑ p ∈ P.filter (fun p => d ∣ n-p), Real.log (p : ℝ)) -
      θ / d.totient|) ≤ (n:ℝ) / 8 := by
  let r := Real.log 2 / 512
  have hr : 0 ≤ r := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hr' : r ≤ 7 / 5120 := by unfold r; linarith [Real.log_two_lt_d9]
  let P := (Icc 1 n).filter Nat.Prime
  let R (d : ℕ) := P.filter (fun p => d ∣ n-p)
  let L (p : ℕ) := (p^512).log2
  let s := ∑ p ∈ P, L p
  let b (d : ℕ) := ∑ p ∈ R d, L p
  let z (d : ℕ) := (Nat.dist (d.totient * b d) s + n) / d.totient + 1
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let J := (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d)
  let K := ((Icc 2 76).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d)).filter
    (fun d => d.Coprime n)
  have hsub : J ⊆ K := by
    intro d hd
    obtain ⟨hi,hdn,hs⟩ := mem_filter.mp hd
    obtain ⟨h₂,hD⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂,hD.trans (small_cutoff hn hu)⟩,
      odd_of_coprime_even hdn he,hs⟩,hdn⟩
  have hP : ∀ p ∈ P, 0 < p := fun _ hp => (mem_filter.mp hp).2.pos
  have hc : P.card ≤ n := (card_filter_le _ _).trans (by simp)
  have ht : ∑ d ∈ J, (L d + 1) * z d ≤ 65536 * n := by
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans (test n hn hu he)
  have ht' : (∑ d ∈ J, (((L d + 1) * z d : ℕ) : ℝ)) ≤ 65536 * (n:ℝ) := by
    exact_mod_cast ht
  calc
    _ ≤ ∑ d ∈ J, r^2 * (((L d + 1) * z d : ℕ) : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd' : 0 < d := by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega
      have hp := bit_sum (s := R d) (fun p hp => hP p (mem_filter.mp hp).1)
      have hx := rounded_error (Nat.totient_pos.mpr hd') hr hp (bit_sum hP)
        (progression_card (by omega : 2 < n) he hd') hc
      have hl : Real.log d ≤ r * (((L d + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (bit_bounds hd').2
      rw [Nat.cast_mul, sq, mul_mul_mul_comm]
      exact mul_le_mul hl hx (abs_nonneg _) (by positivity)
    _ ≤ (7 / 5120 : ℝ)^2 * (65536 * n) := by
      rw [← mul_sum]
      exact mul_le_mul (pow_le_pow_left₀ hr hr' 2) ht' (by positivity) (by positivity)
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) n]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos694.erdos_694.variants.carmichael.R1.H1.lean#L7-L18 (via LTS Wiki)
private lemma odd_prime_pow_le_totient_sq {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
  rw [Nat.totient_prime_pow hp (by omega), mul_pow]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, pow_zero, pow_one]
    have h1 : p - 1 + 1 = p := by omega
    nlinarith
  · have hpow_le : p ^ k ≤ (p ^ (k - 1)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega)
    have hpm1 : 1 ≤ (p - 1) ^ 2 := one_le_pow₀ (by omega : 1 ≤ p - 1)
    exact hpow_le.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < (p - 1) ^ 2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos694.erdos_694.variants.carmichael.R1.H1.lean#L20-L73 (via LTS Wiki)
private lemma odd_le_totient_sq : ∀ x : ℕ, Odd x → x ≤ (Nat.totient x) ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hodd
    by_cases hx1 : x = 1
    · subst hx1; simp
    have hx3 : 3 ≤ x := by
      rcases hodd with ⟨t, rfl⟩
      omega
    let p := x.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ x := Nat.minFac_dvd x
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        rcases hodd with ⟨t, rfl⟩
        omega
      omega
    let k := x.factorization p
    have hk1 : 1 ≤ k := by
      have hpos : 0 < x.factorization p := hp.factorization_pos_of_dvd (by omega) hpdvd
      omega
    have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
    let y := x / p ^ k
    have hxy : p ^ k * y = x := Nat.mul_div_cancel' hpk_dvd
    have hcop : Nat.Coprime (p ^ k) y := by
      refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr fun hpy => ?_)
      have : p ^ (k + 1) ∣ x := by
        rw [← hxy, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ k) hpy
      have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
      omega
    have hy_lt : y < x := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega : 1 < p) (by omega : k ≠ 0)
      have hy_pos : 0 < y := Nat.pos_of_ne_zero fun hy0 => by
        rw [hy0, mul_zero] at hxy
        omega
      nlinarith
    have hy_odd : Odd y := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      have h2y : 2 ∣ y := even_iff_two_dvd.mp hnot
      have h2x : 2 ∣ x := hxy ▸ dvd_mul_of_dvd_right h2y (p ^ k)
      rcases hodd with ⟨t, rfl⟩
      omega
    have h1 : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := odd_prime_pow_le_totient_sq hp hp3 hk1
    have h2 : y ≤ (Nat.totient y) ^ 2 := ih y hy_lt hy_odd
    have htot : Nat.totient x = Nat.totient (p ^ k) * Nat.totient y := by
      rw [← hxy, Nat.totient_mul hcop]
    rw [htot, mul_pow, ← hxy]
    exact Nat.mul_le_mul h1 h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H1.lean#L937-L965 (via LTS Wiki)
theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _hn
  calc
    Finset.sum univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H1.lean#L975-L995 (via LTS Wiki)
theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] [DecidableEq (DirichletCharacter ℂ N)] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := sum_erase_add
    (univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm

private lemma log_sq_totient {d : ℕ} (hd : 2 ≤ d) (ho : ¬ 2 ∣ d) :
    Real.log d / (d.totient:ℝ) * Real.log d ≤ 4 := by
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hx : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hodd : Odd d := Nat.not_even_iff_odd.mp (fun he => ho he.two_dvd)
  have hle : Real.sqrt d ≤ (d.totient:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hφ.le, by exact_mod_cast odd_le_totient_sq _ hodd⟩
  have hlog : Real.log d ≤ 2 * Real.sqrt (Real.sqrt (d:ℝ)) := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < Real.sqrt (Real.sqrt (d:ℝ)) / 2 by positivity)
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_sqrt (by positivity), Real.log_sqrt hx.le] at h
    linarith [Real.log_two_lt_d9]
  rw [div_mul_eq_mul_div, div_le_iff₀ hφ, ← sq]
  apply (pow_le_pow_left₀ (Real.log_natCast_nonneg d) hlog 2).trans
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

private lemma cutoff_budget {n : ℕ} (hn : 100000 < n) :
    800 * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ n := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 7 ≤ q := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    norm_num
    omega
  let D := Nat.sqrt (n / q)
  have hD : D^2 * q ≤ n :=
    (Nat.mul_le_mul_right q (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have hD' : D^2 * 7 ≤ n := (Nat.mul_le_mul_left _ hq).trans hD
  change 800 * D ≤ n
  have hsq : (800*D)^2 ≤ n^2 := by
    nlinarith only [hD', Nat.mul_le_mul_left n (show 100000 ≤ n by omega)]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by omega) hsq

/-- Orthogonality at the selected residue. The principal character omits only
prime divisors of d. Their total logarithmic weight is at most log d. -/
private lemma character_error {n d : ℕ} (hd : 2 ≤ d) (hn : d.Coprime n)
    (hdiv : ∑ p ∈ d.primeFactors, Real.log (p:ℝ) ≤ Real.log d) :
    let P := (Icc 1 n).filter Nat.Prime
    let A := ∑ p ∈ P.filter (fun p => d ∣ n-p), Real.log (p:ℝ)
    let T := ∑ p ∈ P, Real.log (p:ℝ)
    let B := ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      χ ((n : ZMod d)⁻¹) * ∑ p ∈ P, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
    |(d.totient:ℝ) * A - T| ≤ ‖B‖ + Real.log d := by
  letI : DecidableEq (DirichletCharacter ℂ d) := inferInstance
  have : NeZero d := ⟨by omega⟩
  let P := (Icc 1 n).filter Nat.Prime
  let R := P.filter (fun p => d ∣ n-p)
  let U := P.filter (fun p => p.Coprime d)
  let V := P.filter (fun p => ¬ p.Coprime d)
  let L (p : ℕ) := Real.log (p:ℝ)
  let F (p : ℕ) : ℂ := L p
  have hres : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hn.symm
  let a := hres.unit
  have ha : (a : ZMod d) = (n : ZMod d) := hres.unit_spec
  have hR : (∑ p ∈ P, if (a : ZMod d) = (p : ZMod d) then F p else 0) =
      ((∑ p ∈ R, L p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    unfold R
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    have hpn := (mem_Icc.mp (mem_filter.mp hp).1).2
    have iff' : (a : ZMod d) = (p : ZMod d) ↔ d ∣ n-p := by
      rw [ha, eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hpn]
    simp only [iff', F]
  have hU : (∑ p ∈ P, F p * (1 : DirichletCharacter ℂ d) (p : ZMod d)) =
      ((∑ p ∈ U, L p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    unfold U
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Coprime d
    · rw [if_pos hp, MulChar.one_apply ((ZMod.isUnit_iff_coprime p d).mpr hp), mul_one]
    · rw [if_neg hp, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p d).mp hp), mul_zero]
  have hV : |∑ p ∈ V, L p| ≤ Real.log d := by
    rw [abs_of_nonneg (sum_nonneg (fun p _ => Real.log_natCast_nonneg p))]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)) hdiv
    intro p hp
    obtain ⟨hp',hpc⟩ := mem_filter.mp hp
    have hprime := (mem_filter.mp hp').2
    have hpd : p ∣ d := by simpa only [hprime.coprime_iff_not_dvd, not_not] using hpc
    exact Nat.mem_primeFactors.mpr ⟨hprime,hpd,by omega⟩
  have hs := totient_mul_residue_eq_nonprincipal_add_principal a P F
  rw [hR, hU, ha, ← sub_eq_iff_eq_add] at hs
  have hB := congrArg (fun z : ℂ => ‖z‖) hs
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hB
  have hsplit : ∑ p ∈ P, L p = (∑ p ∈ U, L p) + ∑ p ∈ V, L p :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  change |(d.totient:ℝ) * (∑ p ∈ R, L p) - ∑ p ∈ P, L p| ≤ _
  rw [hsplit, ← sub_sub]
  exact (abs_sub ..).trans (add_le_add hB.le hV)

private lemma large_case (test : H2)
    (hdiv : ∀ {d : ℕ}, 0 < d → ∑ p ∈ d.primeFactors, Real.log (p:ℝ) ≤ Real.log d)
    {n : ℕ} (hn : 100000 < n) (he : Even n) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let P := (Icc 1 n).filter Nat.Prime
    let θ := ∑ p ∈ P, Real.log (p:ℝ)
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d),
      Real.log d * |(∑ p ∈ P.filter (fun p => d ∣ n-p), Real.log (p : ℝ)) -
      θ / d.totient|) ≤ (n:ℝ) / 8 := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 n).filter Nat.Prime
  let S := (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d)
  let w (d : ℕ) := Real.log d / (d.totient : ℝ)
  let B (d : ℕ) := ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
    χ ((n : ZMod d)⁻¹) * ∑ p ∈ P, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
  have hw (d : ℕ) : 0 ≤ w d := div_nonneg (Real.log_natCast_nonneg d) (by positivity)
  have hC : (∑ d ∈ S, w d * ‖B d‖)^2 ≤ (3 * (n:ℝ) / 25)^2 := by
    refine le_trans ?_ (test n hn he)
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul S (f := w) (g := fun d => w d * ‖B d‖^2)
      (fun d _ => hw d) (fun d _ => mul_nonneg (hw d) (sq_nonneg _))
      (fun d _ => by rw [mul_pow, sq (w d), mul_assoc])
  have hB : ∑ d ∈ S, w d * ‖B d‖ ≤ 3 * (n:ℝ) / 25 :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hC
  have hcount : S.card ≤ D := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  have hD : (800:ℝ) * S.card ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left _ hcount).trans (cutoff_budget hn)
  have hb : (∑ d ∈ S, w d * Real.log d) ≤ (n:ℝ)/200 := by
    calc
      _ ≤ ∑ _d ∈ S, (4:ℝ) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hi,hc,_⟩ := mem_filter.mp hd
        exact log_sq_totient (mem_Icc.mp hi).1 (odd_of_coprime_even hc he)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith
  calc
    _ ≤ ∑ d ∈ S, w d * ‖B d‖ + ∑ d ∈ S, w d * Real.log d := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hi,hc,_⟩ := mem_filter.mp hd
      have hd' := (mem_Icc.mp hi).1
      have hφ : (0:ℝ) < d.totient := by
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
      have ht := character_error hd' hc (hdiv (by omega))
      rw [← mul_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left ht (hw d))
      dsimp only [w]
      rw [div_mul_eq_mul_div, le_div_iff₀ hφ, mul_assoc, mul_comm _ (d.totient : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg d)
      rw [← abs_of_pos hφ, ← abs_mul, abs_of_pos hφ, mul_sub, mul_div_cancel₀ _ hφ.ne']
    _ ≤ _ := by linarith

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1 := by
  intro hs hl n hn he
  dsimp only
  rw [to_squarefree]
  by_cases hu : n ≤ 100000
  · simpa only [filter_filter] using small_case hs hn hu he
  · simpa only [filter_filter] using
      large_case hl (fun hd => OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.prime_divisor_logsum hd)
        (by omega : 100000 < n) he

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2
