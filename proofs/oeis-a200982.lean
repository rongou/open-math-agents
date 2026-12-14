import OMAStatements.S_oeis_a200982
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

-- Credit: @Jakeybakeypants

namespace OEISA200982Proof

open OMA.S_oeis_a200982
open Finset Real
open scoped BigOperators

/-! ### Part 1: Modular obstruction for `isTerm k` -/

private lemma prime_sub_one_dvd_carmichaelLambda {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpk : p ∣ k) : p - 1 ∣ carmichaelLambda k := by
  have : NeZero k := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hpk g
  have h1 : g ^ carmichaelLambda k = 1 := by
    unfold carmichaelLambda
    rw [← hu, ← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one h1

private lemma sum_range_mul_pow_zmod (p m e : ℕ) :
    ∑ j ∈ range (p * m), ((j : ZMod p) ^ e) =
      (m : ZMod p) * ∑ r ∈ range p, ((r : ZMod p) ^ e) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hshift : ∑ r ∈ range p, (((p * m + r : ℕ) : ZMod p) ^ e) =
        ∑ r ∈ range p, ((r : ZMod p) ^ e) := by
      refine sum_congr rfl fun r _ => ?_
      push_cast
      simp
    rw [hshift]
    push_cast
    ring

private lemma sum_range_prime_pow_zmod {p e : ℕ} (hp : p.Prime) (he_pos : 0 < e)
    (hdvd : p - 1 ∣ e) :
    ∑ r ∈ range p, ((r : ZMod p) ^ e) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hsplit : range p = insert 0 (Ico 1 p) := by
    ext r
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hsplit, sum_insert (by simp)]
  have hzero : ((0 : ℕ) : ZMod p) ^ e = 0 := by
    simp [zero_pow (by omega : e ≠ 0)]
  rw [hzero, zero_add]
  have hones : ∑ r ∈ Ico 1 p, ((r : ZMod p) ^ e) = ∑ _r ∈ Ico 1 p, (1 : ZMod p) := by
    refine sum_congr rfl fun r hr => ?_
    simp only [mem_Ico] at hr
    have hr0 : (r : ZMod p) ≠ 0 := by
      intro h0
      have hpr : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
      have hle : p ≤ r := Nat.le_of_dvd (by omega) hpr
      omega
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hr0, one_pow]
  rw [hones, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hadd : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    have : (p - 1 : ℕ) + 1 = p := by omega
    norm_cast
    rw [this, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left hadd

private lemma not_isTerm_of_primes {k p q : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hp3 : p % 4 = 3) (hpk : p ∣ k) (hp2k : ¬ p ^ 2 ∣ k)
    (hq : q.Prime) (hq1 : q % 4 = 1) (hqk : q ∣ k) : ¬ isTerm k := by
  intro hterm
  have : NeZero k := ⟨by omega⟩
  have hlam_ne : carmichaelLambda k ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hp_dvd : p - 1 ∣ carmichaelLambda k := prime_sub_one_dvd_carmichaelLambda hk hp hpk
  have hq_dvd : q - 1 ∣ carmichaelLambda k := prime_sub_one_dvd_carmichaelLambda hk hq hqk
  have h4_dvd : 4 ∣ carmichaelLambda k := dvd_trans (by omega : 4 ∣ q - 1) hq_dvd
  set e := carmichaelLambda k / 2
  have hlam_eq : carmichaelLambda k = 2 * e := by omega
  have he_pos : 0 < e := by omega
  have h2e : 2 ∣ e := by omega
  have hpe : p - 1 ∣ e := by
    set t := (p - 1) / 2
    have hp1_eq : p - 1 = 2 * t := by omega
    have ht_odd : t % 2 = 1 := by omega
    have hte : t ∣ e := by
      have : 2 * t ∣ 2 * e := by rwa [← hp1_eq, ← hlam_eq]
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp this
    have hcop : Nat.Coprime 2 t := by
      rw [Nat.coprime_two_left]
      exact Nat.odd_iff.mpr ht_odd
    rw [hp1_eq]
    exact hcop.mul_dvd_of_dvd_of_dvd h2e hte
  obtain ⟨m, rfl⟩ := hpk
  have hpm : ¬ p ∣ m := by
    intro hdiv
    apply hp2k
    obtain ⟨r, rfl⟩ := hdiv
    exact ⟨r, by ring⟩
  have hsum_dvd : p ∣ ∑ j ∈ Ico 1 (p * m), j ^ e :=
    dvd_trans (dvd_mul_right p m) hterm.2
  have hsum_zero : ((∑ j ∈ Ico 1 (p * m), j ^ e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hsum_dvd
  have hico_eq : ∑ j ∈ Ico 1 (p * m), ((j : ZMod p) ^ e) =
      ∑ j ∈ range (p * m), ((j : ZMod p) ^ e) := by
    have hsplit : range (p * m) = insert 0 (Ico 1 (p * m)) := by
      ext j
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [hsplit, sum_insert (by simp)]
    simp [zero_pow (by omega : e ≠ 0)]
  have hval : ((∑ j ∈ Ico 1 (p * m), j ^ e : ℕ) : ZMod p) = -(m : ZMod p) := by
    push_cast
    rw [hico_eq, sum_range_mul_pow_zmod, sum_range_prime_pow_zmod hp he_pos hpe]
    ring
  rw [hval, neg_eq_zero] at hsum_zero
  exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hsum_zero)

/-! ### Part 2: Elementary divergence of `∑_{p ≡ 1 (mod 4)} 1/p` and `∑_{p ≡ 3 (mod 4)} 1/p` -/

private def chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

private lemma chi4_zero : chi4 0 = 0 := by simp [chi4]

private lemma chi4_one : chi4 1 = 1 := by simp [chi4]

private lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have h1 : (m * n) % 2 = (m % 2 * (n % 2)) % 2 := Nat.mul_mod m n 2
  have h2 : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm4 with hm | hm | hm | hm <;> rcases hn4 with hn | hn | hn | hn <;>
    simp [h1, h2, hm, hn, show m % 2 = (m % 4) % 2 by omega, show n % 2 = (n % 4) % 2 by omega]

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private noncomputable def fOne (x : ℝ) (hx : 1 < x) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-x)
  map_zero' := by simp [zero_rpow (by linarith : (-x : ℝ) ≠ 0)]
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

private noncomputable def fChi (x : ℝ) (_hx : 1 < x) : ℕ →*₀ ℝ where
  toFun n := chi4 n * (n : ℝ) ^ (-x)
  map_zero' := by simp [chi4_zero]
  map_one' := by simp [chi4_one]
  map_mul' m n := by
    rw [chi4_mul]
    push_cast
    rw [mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

private lemma summable_rpow_neg {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => (n : ℝ) ^ (-x)) := by
  have h := summable_nat_rpow_inv.mpr hx
  refine h.congr fun n => ?_
  rw [rpow_neg (Nat.cast_nonneg n)]

private lemma summable_norm_fOne {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => ‖fOne x hx n‖) := by
  refine (summable_rpow_neg hx).congr fun n => ?_
  change (n : ℝ) ^ (-x) = ‖(n : ℝ) ^ (-x)‖
  rw [norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)]

private lemma summable_norm_fChi {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => ‖fChi x hx n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_rpow_neg hx)
  change ‖chi4 n * (n : ℝ) ^ (-x)‖ ≤ (n : ℝ) ^ (-x)
  rw [norm_mul, norm_eq_abs, norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)]
  calc |chi4 n| * (n : ℝ) ^ (-x) ≤ 1 * (n : ℝ) ^ (-x) :=
        mul_le_mul_of_nonneg_right (abs_chi4_le_one n) (rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (n : ℝ) ^ (-x) := one_mul _

private lemma log_one_sub_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u ≤ -log (1 - u) ∧ -log (1 - u) ≤ u + 2 * u ^ 2 := by
  have habs := abs_le.mp hu
  have h1 : 0 < 1 - u := by linarith
  constructor
  · have hexp : 1 - u ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
    have hlog := log_le_log h1 hexp
    rw [log_exp] at hlog
    linarith
  · have hpoly : 1 ≤ (1 - u) * (1 + u + 2 * u ^ 2) := by nlinarith
    have hinv : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h1]
      linarith
    have hle : (1 - u)⁻¹ ≤ exp (u + 2 * u ^ 2) :=
      hinv.trans (by linarith [add_one_le_exp (u + 2 * u ^ 2)])
    have hlog := log_le_log (inv_pos.mpr h1) hle
    rw [log_inv, log_exp] at hlog
    exact hlog

private lemma tsum_neg_log_eq_log_tsum {f : ℕ →*₀ ℝ}
    (hsum : Summable (fun n : ℕ => ‖f n‖))
    (hbound : ∀ p : Nat.Primes, |f p| ≤ 1 / 2) :
    Summable (fun p : Nat.Primes => -log (1 - f p)) ∧
    0 < ∑' n : ℕ, f n ∧
    ∑' p : Nat.Primes, -log (1 - f p) = log (∑' n : ℕ, f n) := by
  have hsum_p : Summable (fun p : Nat.Primes => ‖f p‖) := hsum.subtype Nat.Prime
  have hsum_log : Summable (fun p : Nat.Primes => -log (1 - f p)) := by
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => 2 * ‖f p‖)
      (hsum_p.mul_left 2) fun p => ?_
    have hb := log_one_sub_bounds (hbound p)
    have hp := hbound p
    rw [norm_eq_abs, abs_le]
    have hfp_norm : ‖f p‖ = |f p| := norm_eq_abs _
    rw [hfp_norm]
    constructor
    · linarith [neg_abs_le (f p), abs_nonneg (f p)]
    · nlinarith [sq_abs (f p), le_abs_self (f p), abs_nonneg (f p)]
  have hprod1 : HasProd (fun p : Nat.Primes => (1 - f p)⁻¹)
      (exp (∑' p : Nat.Primes, -log (1 - f p))) := by
    have h := hsum_log.hasSum.rexp
    refine h.congr_fun fun p => ?_
    have h1 : 0 < 1 - f p := by linarith [(abs_le.mp (hbound p)).2]
    simp only [Function.comp_apply, exp_neg, exp_log h1]
  have hprod2 : HasProd (fun p : Nat.Primes => (1 - f p)⁻¹) (∑' n : ℕ, f n) :=
    EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  have heq : exp (∑' p : Nat.Primes, -log (1 - f p)) = ∑' n : ℕ, f n :=
    hprod1.unique hprod2
  refine ⟨hsum_log, heq ▸ exp_pos _, ?_⟩
  rw [← heq, log_exp]

private lemma rpow_neg_prime_le_half {x : ℝ} (hx : 1 < x) (p : Nat.Primes) :
    ((p : ℕ) : ℝ) ^ (-x) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  calc ((p : ℕ) : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-x) :=
        rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

private lemma tsum_fChi_bounds {x : ℝ} (hx : 1 < x) :
    (2 / 3 : ℝ) ≤ ∑' n : ℕ, fChi x hx n ∧ ∑' n : ℕ, fChi x hx n ≤ 1 := by
  have hsum : Summable (fun n : ℕ => fChi x hx n) := (summable_norm_fChi hx).of_norm
  have htend : Filter.Tendsto (fun K : ℕ => ∑ n ∈ range (4 * K), fChi x hx n)
      Filter.atTop (nhds (∑' n : ℕ, fChi x hx n)) :=
    hsum.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hstep : ∀ K : ℕ, ∑ n ∈ range (4 * (K + 1)), fChi x hx n =
      (∑ n ∈ range (4 * K), fChi x hx n) +
        (((4 * K + 1 : ℕ) : ℝ) ^ (-x) - ((4 * K + 3 : ℕ) : ℝ) ^ (-x)) := by
    intro K
    rw [show 4 * (K + 1) = 4 * K + 4 by omega, sum_range_add]
    have h4 : ∑ i ∈ range 4, fChi x hx (4 * K + i) =
        (((4 * K + 1 : ℕ) : ℝ) ^ (-x) - ((4 * K + 3 : ℕ) : ℝ) ^ (-x)) := by
      rw [sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_one]
      have c0 : chi4 (4 * K + 0) = 0 := by simp [chi4]; omega
      have c1 : chi4 (4 * K + 1) = 1 := by simp [chi4]; omega
      have c2 : chi4 (4 * K + 2) = 0 := by simp [chi4]; omega
      have c3 : chi4 (4 * K + 3) = -1 := by simp [chi4]; omega
      change chi4 (4 * K + 0) * ((4 * K + 0 : ℕ) : ℝ) ^ (-x) +
        chi4 (4 * K + 1) * ((4 * K + 1 : ℕ) : ℝ) ^ (-x) +
        chi4 (4 * K + 2) * ((4 * K + 2 : ℕ) : ℝ) ^ (-x) +
        chi4 (4 * K + 3) * ((4 * K + 3 : ℕ) : ℝ) ^ (-x) = _
      rw [c0, c1, c2, c3]
      ring
    rw [h4]
  have hpair_nonneg : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (b : ℝ) ^ (-x) ≤ (a : ℝ) ^ (-x) := by
    intro a b ha hab
    exact rpow_le_rpow_of_nonpos (by exact_mod_cast ha) (by exact_mod_cast hab) (by linarith)
  have hge : ∀ K : ℕ, 1 ≤ K → (2 / 3 : ℝ) ≤ ∑ n ∈ range (4 * K), fChi x hx n := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases K with _ | K
      · rw [hstep 0]
        simp only [Nat.mul_zero, range_zero, sum_empty, zero_add,
          Nat.cast_one, one_rpow]
        have h3eq : ((0 + 3 : ℕ) : ℝ) = 3 := by norm_num
        rw [h3eq]
        have h3 : (3 : ℝ) ^ (-x) ≤ 1 / 3 := by
          calc (3 : ℝ) ^ (-x) ≤ (3 : ℝ) ^ (-1 : ℝ) :=
                rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 3 := by rw [rpow_neg_one]; norm_num
        linarith
      · rw [hstep (K + 1)]
        have hdiff : 0 ≤ (((4 * (K + 1) + 1 : ℕ) : ℝ) ^ (-x) -
            ((4 * (K + 1) + 3 : ℕ) : ℝ) ^ (-x)) := by
          have := hpair_nonneg (4 * (K + 1) + 1) (4 * (K + 1) + 3) (by omega) (by omega)
          linarith
        linarith [ih (by omega)]
  have hle : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ range (4 * K), fChi x hx n + ((4 * K - 1 : ℕ) : ℝ) ^ (-x) ≤ 1 := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases K with _ | K
      · rw [hstep 0]
        simp only [Nat.mul_zero, range_zero, sum_empty, zero_add,
          Nat.cast_one, one_rpow, Nat.cast_ofNat]
        norm_num
      · rw [hstep (K + 1)]
        have h4eq : 4 * (K + 1) - 1 = 4 * K + 3 := by omega
        have h4eq2 : 4 * (K + 1 + 1) - 1 = 4 * (K + 1) + 3 := by omega
        rw [h4eq2]
        have hmid : (((4 * (K + 1) + 1 : ℕ) : ℝ) ^ (-x)) ≤ (((4 * (K + 1) - 1 : ℕ) : ℝ) ^ (-x)) :=
          hpair_nonneg (4 * (K + 1) - 1) (4 * (K + 1) + 1) (by omega) (by omega)
        linarith [ih (by omega)]
  constructor
  · exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hge⟩)
  · refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun K hK => ?_⟩)
    have hpos : 0 ≤ ((4 * K - 1 : ℕ) : ℝ) ^ (-x) := rpow_nonneg (Nat.cast_nonneg _) _
    linarith [hle K hK]

private lemma prime_rpow_sum_unbounded (B : ℝ) :
    ∃ x : ℝ, 1 < x ∧ B < ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-x) := by
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    summable_nat_pow_inv.mpr (by norm_num)
  set C2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℕ))⁻¹
  have hharm := tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at hharm
  obtain ⟨M0, hM0⟩ := hharm (2 * exp (B + 2 * C2) + 1)
  set M := max M0 1
  have hM_pos : 1 ≤ M := le_max_right _ _
  have hHM : 2 * exp (B + 2 * C2) < ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have h := hM0 M (le_max_left _ _)
    have heq : ∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1) =
        ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ)⁻¹ := by
      refine sum_congr rfl fun k _ => ?_
      rw [one_div]; push_cast; rfl
    linarith
  set x : ℝ := 1 + 1 / ((M : ℝ) + 1)
  have hx : 1 < x := by
    have : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    linarith [div_pos one_pos this]
  refine ⟨x, hx, ?_⟩
  have hM_rpow : (M : ℝ) ^ (x - 1) ≤ 2 := by
    have hpow : M ≤ 2 ^ (M + 1) := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      have : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
      omega
    have hpowR : (M : ℝ) ≤ (2 : ℝ) ^ (M + 1 : ℕ) := by exact_mod_cast hpow
    have hsub : x - 1 = 1 / ((M : ℝ) + 1) := by ring
    rw [hsub]
    calc (M : ℝ) ^ (1 / ((M : ℝ) + 1))
        ≤ ((2 : ℝ) ^ (M + 1 : ℕ)) ^ (1 / ((M : ℝ) + 1)) :=
          rpow_le_rpow (Nat.cast_nonneg M) hpowR (by positivity)
      _ = ((2 : ℝ) ^ ((M : ℝ) + 1)) ^ (1 / ((M : ℝ) + 1)) := by
          rw [← rpow_natCast]; push_cast; rfl
      _ = (2 : ℝ) ^ (((M : ℝ) + 1) * (1 / ((M : ℝ) + 1))) := by
          rw [← rpow_mul (by norm_num)]
      _ = 2 := by
          have hne : (M : ℝ) + 1 ≠ 0 := by positivity
          rw [mul_one_div_cancel hne, rpow_one]
  have htsum_ge : exp (B + 2 * C2) < ∑' n : ℕ, fOne x hx n := by
    have hfin : ∑ k ∈ range M, fOne x hx (k + 1) ≤ ∑' n : ℕ, fOne x hx n := by
      have hsum_one : Summable (fun n : ℕ => fOne x hx n) := summable_rpow_neg hx
      have hsub := Summable.sum_le_tsum ((range M).image (· + 1))
        (fun n _ => rpow_nonneg (Nat.cast_nonneg n) _) hsum_one
      rw [sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)] at hsub
      exact hsub
    have hterm : ∀ k ∈ range M,
        (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤ fOne x hx (k + 1) := by
      intro k hk
      simp only [mem_range] at hk
      change (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((k + 1 : ℕ) : ℝ) ^ (-x)
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show k + 1 ≤ M by omega)
      have hkr : ((k + 1 : ℕ) : ℝ) ^ (x - 1) ≤ 2 :=
        (rpow_le_rpow (le_of_lt hk_pos) hk_le (by linarith)).trans hM_rpow
      have hrw : ((k + 1 : ℕ) : ℝ) ^ (-x) =
          (((k + 1 : ℕ) : ℝ) ^ (x - 1))⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← rpow_neg (le_of_lt hk_pos), ← rpow_neg_one,
          ← rpow_add hk_pos]
        congr 1; ring
      rw [hrw]
      have hinv : (1 / 2 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) ^ (x - 1))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (rpow_pos_of_pos hk_pos _) hkr
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have hsum_le : (1 / 2 : ℝ) * ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑ k ∈ range M, fOne x hx (k + 1) := by
      rw [mul_sum]
      exact sum_le_sum hterm
    linarith
  have hbound : ∀ p : Nat.Primes, |fOne x hx p| ≤ 1 / 2 := fun p => by
    change |((p : ℕ) : ℝ) ^ (-x)| ≤ 1 / 2
    rw [abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
    exact rpow_neg_prime_le_half hx p
  obtain ⟨hsum_log, hpos_tsum, hlog_eq⟩ := tsum_neg_log_eq_log_tsum (summable_norm_fOne hx) hbound
  have hlog_gt : B + 2 * C2 < ∑' p : Nat.Primes, -log (1 - fOne x hx p) := by
    rw [hlog_eq]
    have := log_lt_log (exp_pos _) htsum_ge
    rwa [log_exp] at this
  have hsum_p : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-x)) :=
    (summable_rpow_neg hx).subtype Nat.Prime
  have hsum_p2 : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
    hsum2.subtype Nat.Prime
  have hle_tsum : ∑' p : Nat.Primes, -log (1 - fOne x hx p) ≤
      (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-x)) +
        2 * ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
    rw [← tsum_mul_left, ← Summable.tsum_add hsum_p (hsum_p2.mul_left 2)]
    refine Summable.tsum_le_tsum (fun p => ?_) hsum_log (hsum_p.add (hsum_p2.mul_left 2))
    have hb := (log_one_sub_bounds (hbound p)).2
    have hsq : (fOne x hx p) ^ 2 ≤ (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
      change (((p : ℕ) : ℝ) ^ (-x)) ^ 2 ≤ (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
      have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.one_le
      have h1 : ((p : ℕ) : ℝ) ^ (-x) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have h2 : ((p : ℕ) : ℝ) ^ (-1 : ℝ) = ((p : ℕ) : ℝ)⁻¹ := rpow_neg_one _
      have hnn : 0 ≤ ((p : ℕ) : ℝ) ^ (-x) := rpow_nonneg (Nat.cast_nonneg _) _
      have hsq1 : (((p : ℕ) : ℝ) ^ (-x)) ^ 2 ≤ (((p : ℕ) : ℝ)⁻¹) ^ 2 := by
        nlinarith
      simpa [inv_pow] using hsq1
    change -log (1 - fOne x hx p) ≤ fOne x hx p + 2 * (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
    linarith
  have hp2_le_C2 : ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ ≤ C2 :=
    Summable.tsum_subtype_le _ _ (fun n => by positivity) hsum2
  linarith

private lemma exists_finset_primes_mod4_sum_gt (r : ℕ) (hr : r = 1 ∨ r = 3) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = r) ∧ B < ∑ p ∈ S, ((p : ℝ)⁻¹) := by
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    summable_nat_pow_inv.mpr (by norm_num)
  set C2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℕ))⁻¹
  have hC2_nn : 0 ≤ C2 := tsum_nonneg (fun n => by positivity)
  obtain ⟨x, hx, hxgt⟩ := prime_rpow_sum_unbounded (2 * max B 0 + 2 * C2 + 3)
  have hbound_chi : ∀ p : Nat.Primes, |fChi x hx p| ≤ 1 / 2 := fun p => by
    change |chi4 p * ((p : ℕ) : ℝ) ^ (-x)| ≤ 1 / 2
    rw [abs_mul, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
    calc |chi4 p| * ((p : ℕ) : ℝ) ^ (-x) ≤ 1 * ((p : ℕ) : ℝ) ^ (-x) :=
          mul_le_mul_of_nonneg_right (abs_chi4_le_one p) (rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ((p : ℕ) : ℝ) ^ (-x) := one_mul _
      _ ≤ 1 / 2 := rpow_neg_prime_le_half hx p
  obtain ⟨hsum_log_chi, hpos_chi, hlog_chi⟩ :=
    tsum_neg_log_eq_log_tsum (summable_norm_fChi hx) hbound_chi
  have hchi_b := tsum_fChi_bounds hx
  have hlog_chi_le : log (∑' n : ℕ, fChi x hx n) ≤ 0 :=
    log_nonpos (le_of_lt hpos_chi) hchi_b.2
  have hlog_chi_ge : -1 ≤ log (∑' n : ℕ, fChi x hx n) := by
    have hexp1 : exp (-1) ≤ 2 / 3 := by
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      rw [exp_neg]
      have hinv : (exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      linarith
    have := log_le_log (exp_pos (-1)) (hexp1.trans hchi_b.1)
    rwa [log_exp] at this
  have hsum_p : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-x)) :=
    (summable_rpow_neg hx).subtype Nat.Prime
  have hsum_p_chi : Summable (fun p : Nat.Primes => fChi x hx p) :=
    (summable_norm_fChi hx).of_norm.subtype Nat.Prime
  have hsum_p2 : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
    hsum2.subtype Nat.Prime
  have hp2_le_C2 : ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ ≤ C2 :=
    Summable.tsum_subtype_le _ _ (fun n => by positivity) hsum2
  have hchi_sum_le : ∑' p : Nat.Primes, fChi x hx p ≤ 0 := by
    have h1 : ∑' p : Nat.Primes, fChi x hx p ≤ ∑' p : Nat.Primes, -log (1 - fChi x hx p) :=
      Summable.tsum_le_tsum (fun p => (log_one_sub_bounds (hbound_chi p)).1)
        hsum_p_chi hsum_log_chi
    linarith
  have hchi_sum_ge : -(1 + 2 * C2) ≤ ∑' p : Nat.Primes, fChi x hx p := by
    have h1 : ∑' p : Nat.Primes, -log (1 - fChi x hx p) ≤
        (∑' p : Nat.Primes, fChi x hx p) +
          2 * ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
      rw [← tsum_mul_left, ← Summable.tsum_add hsum_p_chi (hsum_p2.mul_left 2)]
      refine Summable.tsum_le_tsum (fun p => ?_) hsum_log_chi (hsum_p_chi.add (hsum_p2.mul_left 2))
      have hb := (log_one_sub_bounds (hbound_chi p)).2
      have hsq : (fChi x hx p) ^ 2 ≤ (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
        change (chi4 p * ((p : ℕ) : ℝ) ^ (-x)) ^ 2 ≤ (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
        have hcsq : (chi4 p) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (abs_chi4_le_one p)]
        have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.one_le
        have h1 : ((p : ℕ) : ℝ) ^ (-x) ≤ ((p : ℕ) : ℝ)⁻¹ := by
          rw [← rpow_neg_one]
          exact rpow_le_rpow_of_exponent_le hp1 (by linarith)
        have hnn : 0 ≤ ((p : ℕ) : ℝ) ^ (-x) := rpow_nonneg (Nat.cast_nonneg _) _
        have hpsq : (((p : ℕ) : ℝ) ^ (-x)) ^ 2 ≤ (((p : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
          rw [← inv_pow]; nlinarith
        nlinarith [sq_nonneg (((p : ℕ) : ℝ) ^ (-x))]
      linarith
    linarith
  set g : Nat.Primes → ℝ := fun p => if (p : ℕ) % 4 = r then ((p : ℕ) : ℝ) ^ (-x) else 0
  have hg_nn : ∀ p, 0 ≤ g p := fun p => by
    dsimp only [g]
    split_ifs
    · exact rpow_nonneg (Nat.cast_nonneg _) _
    · exact le_refl 0
  have hsum_g : Summable g :=
    Summable.of_nonneg_of_le hg_nn (fun p => by
      dsimp only [g]
      split_ifs
      · exact le_refl _
      · exact rpow_nonneg (Nat.cast_nonneg _) _) hsum_p
  set p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hsum_two : Summable (fun p : Nat.Primes => if p = p2 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {p2}) (fun p hp => by simp_all)
  have htsum_two : ∑' p : Nat.Primes, (if p = p2 then (1 : ℝ) else 0) = 1 := by
    rw [tsum_ite_eq]
  have hgt : max B 0 < ∑' p : Nat.Primes, g p := by
    rcases hr with rfl | rfl
    · have hpt : ∀ p : Nat.Primes,
          ((p : ℕ) : ℝ) ^ (-x) + fChi x hx p ≤ 2 * g p + (if p = p2 then (1 : ℝ) else 0) := by
        intro p
        dsimp only [g, fChi]
        change ((p : ℕ) : ℝ) ^ (-x) + chi4 p * ((p : ℕ) : ℝ) ^ (-x) ≤ _
        by_cases hp2 : (p : ℕ) = 2
        · have hpeq : p = p2 := Subtype.ext hp2
          rw [if_pos hpeq, if_neg (by omega : (p : ℕ) % 4 ≠ 1)]
          have hc : chi4 p = 0 := by simp [chi4, hp2]
          rw [hc]
          have hle := rpow_neg_prime_le_half hx p
          linarith
        · have hodd : (p : ℕ) % 2 = 1 := by
            have := p.prop.eq_two_or_odd
            omega
          have hmod4 : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by omega
          rcases hmod4 with h1 | h3
          · rw [if_pos h1]
            have hc : chi4 p = 1 := by simp [chi4, hodd, h1]
            rw [hc]
            split_ifs <;> linarith
          · rw [if_neg (by omega : (p : ℕ) % 4 ≠ 1)]
            have hc : chi4 p = -1 := by simp [chi4, hodd, h3]
            rw [hc]
            split_ifs <;> linarith
      have hle := Summable.tsum_le_tsum hpt (hsum_p.add hsum_p_chi)
        ((hsum_g.mul_left 2).add hsum_two)
      rw [Summable.tsum_add hsum_p hsum_p_chi,
        Summable.tsum_add (hsum_g.mul_left 2) hsum_two, tsum_mul_left, htsum_two] at hle
      linarith
    · have hpt : ∀ p : Nat.Primes,
          ((p : ℕ) : ℝ) ^ (-x) - fChi x hx p ≤ 2 * g p + (if p = p2 then (1 : ℝ) else 0) := by
        intro p
        dsimp only [g, fChi]
        change ((p : ℕ) : ℝ) ^ (-x) - chi4 p * ((p : ℕ) : ℝ) ^ (-x) ≤ _
        by_cases hp2 : (p : ℕ) = 2
        · have hpeq : p = p2 := Subtype.ext hp2
          rw [if_pos hpeq, if_neg (by omega : (p : ℕ) % 4 ≠ 3)]
          have hc : chi4 p = 0 := by simp [chi4, hp2]
          rw [hc]
          have hle := rpow_neg_prime_le_half hx p
          linarith
        · have hodd : (p : ℕ) % 2 = 1 := by
            have := p.prop.eq_two_or_odd
            omega
          have hmod4 : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by omega
          rcases hmod4 with h1 | h3
          · rw [if_neg (by omega : (p : ℕ) % 4 ≠ 3)]
            have hc : chi4 p = 1 := by simp [chi4, hodd, h1]
            rw [hc]
            split_ifs <;> linarith
          · rw [if_pos h3]
            have hc : chi4 p = -1 := by simp [chi4, hodd, h3]
            rw [hc]
            split_ifs <;> linarith
      have hle := Summable.tsum_le_tsum hpt (hsum_p.sub hsum_p_chi)
        ((hsum_g.mul_left 2).add hsum_two)
      rw [Summable.tsum_sub hsum_p hsum_p_chi,
        Summable.tsum_add (hsum_g.mul_left 2) hsum_two, tsum_mul_left, htsum_two] at hle
      linarith
  have hB_lt : B < ∑' p : Nat.Primes, g p := lt_of_le_of_lt (le_max_left B 0) hgt
  have hev := (hsum_g.hasSum).eventually (Ioi_mem_nhds hB_lt)
  obtain ⟨F, hFgt⟩ := hev.exists
  let F' := F.filter (fun p : Nat.Primes => (p : ℕ) % 4 = r)
  let valP : Nat.Primes → ℕ := fun p => (p : ℕ)
  let S : Finset ℕ := F'.image valP
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    simp only [S, F', valP, mem_image, mem_filter] at hp
    obtain ⟨q, ⟨_, hqr⟩, rfl⟩ := hp
    exact ⟨q.prop, hqr⟩
  · have hsum_F : ∑ p ∈ F, g p = ∑ p ∈ F', ((p : ℕ) : ℝ) ^ (-x) := by
      dsimp only [g, F']
      rw [sum_filter]
    have hsum_S : ∑ p ∈ F', ((p : ℕ) : ℝ) ^ (-x) ≤ ∑ p ∈ S, ((p : ℝ)⁻¹) := by
      have himg : ∑ p ∈ S, ((p : ℝ)⁻¹) = ∑ p ∈ F', ((valP p : ℝ)⁻¹) :=
        sum_image (fun a _ b _ h => Subtype.ext h)
      rw [himg]
      refine sum_le_sum fun p _ => ?_
      dsimp only [valP]
      rw [← rpow_neg_one]
      have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.one_le
      exact rpow_le_rpow_of_exponent_le hp1 (by linarith)
    linarith

/-! ### Part 3: Periodic and CRT counting bounds -/

private lemma card_range_mul_filter_periodic {M : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ k, P (k + M) ↔ P k) (q : ℕ) :
    ((range (q * M)).filter P).card = q * ((range M).filter P).card := by
  have hper_mul : ∀ t r, P (t * M + r) ↔ P r := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t + 1) * M + r = (t * M + r) + M by ring, hper, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul]
    have hdisj : Disjoint (range (q * M)) (Ico (q * M) (q * M + M)) := by
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [mem_range, mem_Ico] at hx1 hx2
      omega
    have hunion : range (q * M + M) = range (q * M) ∪ Ico (q * M) (q * M + M) := by
      ext x
      simp only [mem_range, mem_union, mem_Ico]
      omega
    rw [hunion, filter_union,
      card_union_of_disjoint (disjoint_filter_filter hdisj), ih]
    have hico : ((Ico (q * M) (q * M + M)).filter P).card =
        ((range M).filter P).card := by
      refine card_bij (fun x _ => x - q * M) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_Ico, mem_range] at hx ⊢
        refine ⟨by omega, ?_⟩
        have heq : q * M + (x - q * M) = x := by omega
        exact (hper_mul q (x - q * M)).mp (heq.symm ▸ hx.2)
      · intro x1 hx1 x2 hx2 heq
        simp only [mem_filter, mem_Ico] at hx1 hx2
        omega
      · intro r hr
        simp only [mem_filter, mem_range] at hr
        refine ⟨q * M + r, ?_, by omega⟩
        simp only [mem_filter, mem_Ico]
        exact ⟨⟨by omega, by omega⟩, (hper_mul q r).mpr hr.2⟩
    rw [hico]
    ring

private lemma card_Icc_filter_periodic_le {M : ℕ} (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ k, P (k + M) ↔ P k) (N : ℕ) :
    ((Icc 1 N).filter P).card ≤ (N / M + 1) * ((range M).filter P).card := by
  have hsub : Icc 1 N ⊆ range ((N / M + 1) * M) := by
    intro k hk
    simp only [mem_Icc, mem_range] at hk ⊢
    have hlt : N < (N / M + 1) * M := by
      have := Nat.lt_mul_div_succ N hM
      linarith
    omega
  calc ((Icc 1 N).filter P).card
      ≤ ((range ((N / M + 1) * M)).filter P).card :=
        card_le_card (filter_subset_filter P hsub)
    _ = (N / M + 1) * ((range M).filter P).card :=
        card_range_mul_filter_periodic P hper (N / M + 1)

private lemma card_range_filter_eq_zmod {M : ℕ} [NeZero M] (P : ℕ → Prop) [DecidablePred P] :
    ((range M).filter P).card =
      (univ.filter (fun x : ZMod M => P x.val)).card := by
  refine card_bij (fun k _ => (k : ZMod M)) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range, mem_univ, true_and] at hk ⊢
    rw [ZMod.val_natCast_of_lt hk.1]
    exact hk.2
  · intro k1 hk1 k2 hk2 heq
    simp only [mem_filter, mem_range] at hk1 hk2
    have := congr_arg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hk1.1, ZMod.val_natCast_of_lt hk2.1] at this
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨x.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), hx⟩,
      ZMod.natCast_zmod_val x⟩

private lemma card_range_prod_filter {ι : Type*} [DecidableEq ι] (S : Finset ι) (m : ι → ℕ)
    (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)]
    (hpos : ∀ i ∈ S, 0 < m i)
    (hcop : (S : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (hper : ∀ i ∈ S, ∀ a b, a ≡ b [MOD m i] → (P i a ↔ P i b)) :
    ((range (∏ i ∈ S, m i)).filter (fun k => ∀ i ∈ S, P i k)).card =
      ∏ i ∈ S, ((range (m i)).filter (P i)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpos_a : 0 < m a := hpos a (mem_insert_self a s)
    have hpos_s : ∀ i ∈ s, 0 < m i := fun i hi => hpos i (mem_insert_of_mem hi)
    have hcop_s : (s : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j)) :=
      hcop.mono (by simp)
    have hper_s : ∀ i ∈ s, ∀ x y, x ≡ y [MOD m i] → (P i x ↔ P i y) :=
      fun i hi => hper i (mem_insert_of_mem hi)
    have hMs_pos : 0 < ∏ i ∈ s, m i := prod_pos hpos_s
    have hcop_as : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (mem_insert_self a s) (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    rw [prod_insert ha, prod_insert ha, ← ih hpos_s hcop_s hper_s]
    set Ma := m a
    set Ms := ∏ i ∈ s, m i
    have : NeZero Ma := ⟨by omega⟩
    have : NeZero Ms := ⟨by omega⟩
    have : NeZero (Ma * Ms) := ⟨by positivity⟩
    rw [card_range_filter_eq_zmod (M := Ma * Ms),
      card_range_filter_eq_zmod (M := Ma),
      card_range_filter_eq_zmod (M := Ms),
      ← card_product]
    let e := ZMod.chineseRemainder hcop_as
    have he_val : ∀ x : ZMod (Ma * Ms), e x = ((x.val : ZMod Ma), (x.val : ZMod Ms)) := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
      rfl
    refine card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_product] at hx ⊢
      have he1 : (e x).1 = (x.val : ZMod Ma) := congr_arg Prod.fst (he_val x)
      have he2 : (e x).2 = (x.val : ZMod Ms) := congr_arg Prod.snd (he_val x)
      have hmod1 : (e x).1.val ≡ x.val [MOD Ma] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, he1]
      have hmod2 : (e x).2.val ≡ x.val [MOD Ms] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, he2]
      refine ⟨(hper a (mem_insert_self a s) _ _ hmod1).mpr
          (hx a (mem_insert_self a s)), fun i hi => ?_⟩
      have hdvd : m i ∣ Ms := dvd_prod_of_mem m hi
      exact (hper_s i hi _ _ (hmod2.of_dvd hdvd)).mpr (hx i (mem_insert_of_mem hi))
    · intro x1 _ x2 _ heq
      exact e.injective heq
    · intro y hy
      simp only [mem_product, mem_filter, mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [mem_filter, mem_univ, true_and]
      set x := e.symm y
      have hex : e x = y := e.apply_symm_apply y
      have he1 : y.1 = (x.val : ZMod Ma) := by
        rw [← hex]; exact congr_arg Prod.fst (he_val x)
      have he2 : y.2 = (x.val : ZMod Ms) := by
        rw [← hex]; exact congr_arg Prod.snd (he_val x)
      have hmod1 : x.val ≡ y.1.val [MOD Ma] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, he1]
      have hmod2 : x.val ≡ y.2.val [MOD Ms] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, he2]
      intro i hi
      rcases mem_insert.mp hi with rfl | his
      · exact (hper i (mem_insert_self i s) _ _ hmod1).mpr hy.1
      · have hdvd : m i ∣ Ms := dvd_prod_of_mem m his
        exact (hper_s i his _ _ (hmod2.of_dvd hdvd)).mpr (hy.2 i his)

private lemma card_range_not_dvd {q : ℕ} (hq : q.Prime) :
    ((range q).filter (fun k => ¬ q ∣ k)).card = q - 1 := by
  have heq : (range q).filter (fun k => ¬ q ∣ k) = (range q).erase 0 := by
    ext k
    simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hk, hnd⟩
      exact ⟨fun h0 => hnd (h0 ▸ dvd_zero q), hk⟩
    · rintro ⟨hk0, hk⟩
      refine ⟨hk, fun hdiv => ?_⟩
      have := Nat.le_of_dvd (by omega) hdiv
      omega
  rw [heq, card_erase_of_mem (mem_range.mpr hq.pos), card_range]

private lemma card_range_not_exact_dvd {p : ℕ} (hp : p.Prime) :
    ((range (p ^ 2)).filter (fun k => ¬ (p ∣ k ∧ ¬ p ^ 2 ∣ k))).card = p ^ 2 - (p - 1) := by
  have hbad : ((range (p ^ 2)).filter (fun k => p ∣ k ∧ ¬ p ^ 2 ∣ k)).card = p - 1 := by
    have heq : (range (p ^ 2)).filter (fun k => p ∣ k ∧ ¬ p ^ 2 ∣ k) =
        (Ico 1 p).image (fun t => t * p) := by
      ext k
      simp only [mem_filter, mem_range, mem_image, mem_Ico]
      constructor
      · rintro ⟨hk, ⟨t, rfl⟩, hnp2⟩
        refine ⟨t, ⟨?_, ?_⟩, mul_comm t p⟩
        · by_contra ht0
          have : t = 0 := by omega
          subst this
          exact hnp2 (by simp)
        · have : p * t < p * p := by simpa [sq] using hk
          exact (Nat.mul_lt_mul_left hp.pos).mp this
      · rintro ⟨t, ⟨ht1, htp⟩, rfl⟩
        refine ⟨by rw [sq]; exact Nat.mul_lt_mul_of_pos_right htp hp.pos,
          dvd_mul_left p t, fun hdiv => ?_⟩
        rw [sq] at hdiv
        have hpt : p ∣ t := (Nat.mul_dvd_mul_iff_right hp.pos).mp hdiv
        have := Nat.le_of_dvd (by omega) hpt
        omega
    rw [heq, card_image_of_injective _ (fun a b h => mul_right_cancel₀ hp.ne_zero h),
      Nat.card_Ico]
  have hcomp := card_filter_add_card_filter_not (s := range (p ^ 2))
    (p := fun k => p ∣ k ∧ ¬ p ^ 2 ∣ k)
  rw [card_range] at hcomp
  omega

private lemma prod_le_exp_neg_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf1 : ∀ i ∈ S, f i ≤ 1) :
    ∏ i ∈ S, (1 - f i) ≤ exp (-∑ i ∈ S, f i) := by
  rw [← sum_neg_distrib, exp_sum]
  refine prod_le_prod (fun i hi => by linarith [hf1 i hi]) fun i _ => ?_
  linarith [add_one_le_exp (-f i)]

/-! ### Part 4: Density zero for A200982 -/

private theorem density_zero :
    Filter.Tendsto
      (fun N : ℕ => (count N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B : ℝ := max 0 (2 * log (4 / ε)) + 1
  obtain ⟨S1, hS1p, hS1sum⟩ := exists_finset_primes_mod4_sum_gt 1 (Or.inl rfl) B
  obtain ⟨S3, hS3p, hS3sum⟩ := exists_finset_primes_mod4_sum_gt 3 (Or.inr rfl) B
  set M1 : ℕ := ∏ q ∈ S1, q
  set M3 : ℕ := ∏ p ∈ S3, p ^ 2
  have hM1_pos : 0 < M1 := prod_pos fun q hq => (hS1p q hq).1.pos
  have hM3_pos : 0 < M3 := prod_pos fun p hp => pow_pos (hS3p p hp).1.pos 2
  set c1 : ℕ := ((range M1).filter (fun k => ∀ q ∈ S1, ¬ q ∣ k)).card
  set c3 : ℕ := ((range M3).filter (fun k => ∀ p ∈ S3, ¬ (p ∣ k ∧ ¬ p ^ 2 ∣ k))).card
  have hc1_eq : c1 = ∏ q ∈ S1, (q - 1) := by
    have h := card_range_prod_filter S1 (fun q => q) (fun q k => ¬ q ∣ k)
      (fun q hq => (hS1p q hq).1.pos)
      (fun q1 hq1 q2 hq2 hne =>
        (Nat.coprime_primes (hS1p q1 hq1).1 (hS1p q2 hq2).1).mpr hne)
      (fun q _ a b hab => by
        have : q ∣ a ↔ q ∣ b := Nat.ModEq.dvd_iff hab dvd_rfl
        tauto)
    dsimp only [c1, M1]
    rw [h]
    exact prod_congr rfl fun q hq => card_range_not_dvd (hS1p q hq).1
  have hc3_eq : c3 = ∏ p ∈ S3, (p ^ 2 - (p - 1)) := by
    have h := card_range_prod_filter S3 (fun p => p ^ 2) (fun p k => ¬ (p ∣ k ∧ ¬ p ^ 2 ∣ k))
      (fun p hp => pow_pos (hS3p p hp).1.pos 2)
      (fun p1 hp1 p2 hp2 hne =>
        ((Nat.coprime_primes (hS3p p1 hp1).1 (hS3p p2 hp2).1).mpr hne).pow 2 2)
      (fun p _ a b hab => by
        have h1 : p ∣ a ↔ p ∣ b := Nat.ModEq.dvd_iff hab (dvd_pow_self p (by norm_num))
        have h2 : p ^ 2 ∣ a ↔ p ^ 2 ∣ b := Nat.ModEq.dvd_iff hab dvd_rfl
        tauto)
    dsimp only [c3, M3]
    rw [h]
    exact prod_congr rfl fun p hp => card_range_not_exact_dvd (hS3p p hp).1
  have hrat1 : (c1 : ℝ) / (M1 : ℝ) < ε / 4 := by
    have hdiv : (c1 : ℝ) / (M1 : ℝ) = ∏ q ∈ S1, (1 - ((q : ℝ)⁻¹)) := by
      rw [hc1_eq]
      dsimp only [M1]
      push_cast
      rw [← prod_div_distrib]
      refine prod_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := (hS1p q hq).1.one_le
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (hS1p q hq).1.ne_zero
      rw [Nat.cast_sub hq1, Nat.cast_one, sub_div, div_self hqR, one_div]
    rw [hdiv]
    have hle := prod_le_exp_neg_sum S1 (fun q => (q : ℝ)⁻¹) fun q hq => by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hS1p q hq).1.one_le
      exact inv_le_one_of_one_le₀ this
    have hexp_lt : exp (-∑ q ∈ S1, (q : ℝ)⁻¹) < ε / 4 := by
      have hB1 : log (4 / ε) < B := by
        have hlog_le : log (4 / ε) ≤ max 0 (2 * log (4 / ε)) := by
          rcases le_or_gt (log (4 / ε)) 0 with h | h
          · exact h.trans (le_max_left _ _)
          · exact (by linarith : log (4 / ε) ≤ 2 * log (4 / ε)).trans (le_max_right _ _)
        linarith
      have hlt : -∑ q ∈ S1, (q : ℝ)⁻¹ < -log (4 / ε) := by linarith
      calc exp (-∑ q ∈ S1, (q : ℝ)⁻¹)
          < exp (-log (4 / ε)) := exp_lt_exp.mpr hlt
        _ = (4 / ε)⁻¹ := by rw [exp_neg, exp_log (by positivity)]
        _ = ε / 4 := by field_simp
    exact lt_of_le_of_lt hle hexp_lt
  have hrat3 : (c3 : ℝ) / (M3 : ℝ) < ε / 4 := by
    have hdiv : (c3 : ℝ) / (M3 : ℝ) ≤ ∏ p ∈ S3, (1 - (1 / 2 : ℝ) * (p : ℝ)⁻¹) := by
      rw [hc3_eq]
      dsimp only [M3]
      push_cast
      rw [← prod_div_distrib]
      refine prod_le_prod (fun p _ => by positivity) fun p hp => ?_
      have hp3 : 3 ≤ p := by
        have hprime := (hS3p p hp).1.two_le
        have hmod := (hS3p p hp).2
        omega
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hsub1 : p - 1 ≤ p ^ 2 :=
        le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by norm_num) p)
      have hcast : ((p ^ 2 - (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ 2 - ((p : ℝ) - 1) := by
        rw [Nat.cast_sub hsub1, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_pow, Nat.cast_one]
      rw [hcast]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_iff₀ (pow_pos hp_pos 2)]
      have : (1 - 1 / 2 * (p : ℝ)⁻¹) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 - (p : ℝ) / 2 := by
        field_simp
      linarith
    have hle := prod_le_exp_neg_sum S3 (fun p => (1 / 2 : ℝ) * (p : ℝ)⁻¹) fun p hp => by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS3p p hp).1.one_le
      have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    have hsum_eq : -∑ p ∈ S3, (1 / 2 : ℝ) * (p : ℝ)⁻¹ = -(1 / 2 : ℝ) * ∑ p ∈ S3, (p : ℝ)⁻¹ := by
      rw [← mul_sum]; ring
    rw [hsum_eq] at hle
    have hexp_lt : exp (-(1 / 2 : ℝ) * ∑ p ∈ S3, (p : ℝ)⁻¹) < ε / 4 := by
      have hB2 : log (4 / ε) < B / 2 := by
        have hlog_le : 2 * log (4 / ε) ≤ max 0 (2 * log (4 / ε)) := le_max_right _ _
        linarith
      have hlt : -(1 / 2 : ℝ) * ∑ p ∈ S3, (p : ℝ)⁻¹ < -log (4 / ε) := by linarith
      calc exp (-(1 / 2 : ℝ) * ∑ p ∈ S3, (p : ℝ)⁻¹)
          < exp (-log (4 / ε)) := exp_lt_exp.mpr hlt
        _ = (4 / ε)⁻¹ := by rw [exp_neg, exp_log (by positivity)]
        _ = ε / 4 := by field_simp
    exact lt_of_le_of_lt (hdiv.trans hle) hexp_lt
  have hcount_le : ∀ N : ℕ, count N ≤ (N / M1 + 1) * c1 + (N / M3 + 1) * c3 := by
    intro N
    classical
    have hsub : (Icc 1 N).filter isTerm ⊆
        ((Icc 1 N).filter (fun k => ∀ q ∈ S1, ¬ q ∣ k)) ∪
          ((Icc 1 N).filter (fun k => ∀ p ∈ S3, ¬ (p ∣ k ∧ ¬ p ^ 2 ∣ k))) := by
      intro k hk
      simp only [mem_filter, mem_Icc, mem_union] at hk ⊢
      obtain ⟨hkIcc, hterm⟩ := hk
      by_cases h1 : ∀ q ∈ S1, ¬ q ∣ k
      · exact Or.inl ⟨hkIcc, h1⟩
      · refine Or.inr ⟨hkIcc, ?_⟩
        by_contra h3
        push Not at h1 h3
        obtain ⟨q, hqS, hqk⟩ := h1
        obtain ⟨p, hpS, hpk, hp2k⟩ := h3
        exact not_isTerm_of_primes hkIcc.1 (hS3p p hpS).1 (hS3p p hpS).2 hpk hp2k
          (hS1p q hqS).1 (hS1p q hqS).2 hqk hterm
    have hper1 : ∀ k, (∀ q ∈ S1, ¬ q ∣ k + M1) ↔ (∀ q ∈ S1, ¬ q ∣ k) := by
      intro k
      refine forall₂_congr fun q hq => ?_
      have hdvd : q ∣ M1 := dvd_prod_of_mem id hq
      rw [Nat.dvd_add_left hdvd]
    have hper3 : ∀ k, (∀ p ∈ S3, ¬ (p ∣ k + M3 ∧ ¬ p ^ 2 ∣ k + M3)) ↔
        (∀ p ∈ S3, ¬ (p ∣ k ∧ ¬ p ^ 2 ∣ k)) := by
      intro k
      refine forall₂_congr fun p hp => ?_
      have hdvd2 : p ^ 2 ∣ M3 := dvd_prod_of_mem (fun x => x ^ 2) hp
      have hdvd1 : p ∣ M3 := dvd_trans (dvd_pow_self p (by norm_num)) hdvd2
      rw [Nat.dvd_add_left hdvd1, Nat.dvd_add_left hdvd2]
    calc count N
        = ((Icc 1 N).filter isTerm).card := by
          unfold count; congr 1
      _ ≤ (((Icc 1 N).filter (fun k => ∀ q ∈ S1, ¬ q ∣ k)) ∪
            ((Icc 1 N).filter (fun k => ∀ p ∈ S3, ¬ (p ∣ k ∧ ¬ p ^ 2 ∣ k)))).card :=
          card_le_card hsub
      _ ≤ ((Icc 1 N).filter (fun k => ∀ q ∈ S1, ¬ q ∣ k)).card +
            ((Icc 1 N).filter (fun k => ∀ p ∈ S3, ¬ (p ∣ k ∧ ¬ p ^ 2 ∣ k))).card :=
          card_union_le _ _
      _ ≤ (N / M1 + 1) * c1 + (N / M3 + 1) * c3 :=
          add_le_add (card_Icc_filter_periodic_le hM1_pos _ hper1 N)
            (card_Icc_filter_periodic_le hM3_pos _ hper3 N)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * ((c1 + c3 : ℕ) : ℝ) / ε)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  rw [dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hcle : (count N : ℝ) ≤ (N : ℝ) * ((c1 : ℝ) / (M1 : ℝ)) + (c1 : ℝ) +
      ((N : ℝ) * ((c3 : ℝ) / (M3 : ℝ)) + (c3 : ℝ)) := by
    have hnat : (count N : ℝ) ≤ ((N / M1 : ℕ) + 1) * (c1 : ℝ) + ((N / M3 : ℕ) + 1) * (c3 : ℝ) := by
      exact_mod_cast hcount_le N
    have hd1 : ((N / M1 : ℕ) : ℝ) ≤ (N : ℝ) / (M1 : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hM1_pos : (0 : ℝ) < M1)]
      exact_mod_cast Nat.div_mul_le_self N M1
    have hd3 : ((N / M3 : ℕ) : ℝ) ≤ (N : ℝ) / (M3 : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hM3_pos : (0 : ℝ) < M3)]
      exact_mod_cast Nat.div_mul_le_self N M3
    have hm1 : ((N / M1 : ℕ) : ℝ) * (c1 : ℝ) ≤ (N : ℝ) * ((c1 : ℝ) / (M1 : ℝ)) := by
      calc ((N / M1 : ℕ) : ℝ) * (c1 : ℝ) ≤ ((N : ℝ) / (M1 : ℝ)) * (c1 : ℝ) :=
            mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg _)
        _ = (N : ℝ) * ((c1 : ℝ) / (M1 : ℝ)) := by ring
    have hm3 : ((N / M3 : ℕ) : ℝ) * (c3 : ℝ) ≤ (N : ℝ) * ((c3 : ℝ) / (M3 : ℝ)) := by
      calc ((N / M3 : ℕ) : ℝ) * (c3 : ℝ) ≤ ((N : ℝ) / (M3 : ℝ)) * (c3 : ℝ) :=
            mul_le_mul_of_nonneg_right hd3 (Nat.cast_nonneg _)
        _ = (N : ℝ) * ((c3 : ℝ) / (M3 : ℝ)) := by ring
    linarith
  have hdivN : (count N : ℝ) / (N : ℝ) ≤
      (c1 : ℝ) / (M1 : ℝ) + (c3 : ℝ) / (M3 : ℝ) + ((c1 + c3 : ℕ) : ℝ) / (N : ℝ) := by
    rw [div_le_iff₀ hN_pos]
    have hmul : ((c1 : ℝ) / (M1 : ℝ) + (c3 : ℝ) / (M3 : ℝ) +
        ((c1 + c3 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) =
        (N : ℝ) * ((c1 : ℝ) / (M1 : ℝ)) + (N : ℝ) * ((c3 : ℝ) / (M3 : ℝ)) + (c1 : ℝ) + (c3 : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hrem : ((c1 + c3 : ℕ) : ℝ) / (N : ℝ) < ε / 2 := by
    have hN0_le : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hlt : 2 * ((c1 + c3 : ℕ) : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN0 hN0_le
    rw [div_lt_iff₀ hN_pos]
    have hlt2 : 2 * ((c1 + c3 : ℕ) : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    linarith
  linarith

end OEISA200982Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a200982.main :=
  OEISA200982Proof.density_zero
