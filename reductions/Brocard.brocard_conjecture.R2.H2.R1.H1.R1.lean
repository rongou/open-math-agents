import OMAReductions.R_Brocard_brocard_conjecture_R2_H2_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Twin prime squares via harmonic sums and Vaughan’s identity

For a twin start p below 1024 we certify the interval directly. Above that
cutoff let U be the first power of two greater than √p and V the integer
fourth root of p. Write N = p² and y = 4p + 3, so that the window is
(N, N+y]. Decompose its von Mangoldt sum as I − II.

* H1 concerns only initial segments of μ and Λ. To pass to I we count
  multiples in the window with error at most one, also accounting for
  the sign of μ when replacing a logarithm by an endpoint value.
* H2 bounds the signed bilinear remainder II, with factors above U and V.

These two estimates remain hypotheses. They give a von Mangoldt sum of at
least p. Distinct proper prime powers in the window have distinct prime
bases, all at most p/8. Chebyshev’s upper bound then limits their total
weight to 3p/8, leaving more weight than three primes can carry.
-/

-- Reduction Brocard.brocard_conjecture.R2.H2.R1.H1.R1
-- Credit: @Eloitor

namespace OMA.R_Brocard_brocard_conjecture_R2_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- A long-range harmonic sum estimate. It needs only the values of μ up
to U and of Λ up to V. The absolute values pay for all integer roundings. -/
def H1 : Prop := ∀ p : ℕ, 1024 ≤ p → p.Prime → (p+2).Prime →
  let U := 2 ^ (Nat.log 2 p.sqrt + 1)
  let V := p.sqrt.sqrt
  let N := p^2
  let y := 4*p+3
  let A := ∑ q ∈ Ioc 0 V, Λ q / (q : ℝ)
  let B := ∑ q ∈ Ioc 0 V, Λ q
  5 * (p : ℝ) / 2 ≤ ∑ d ∈ Ioc 0 U,
    let b := min ((μ d : ℝ) * Real.log (N / (d : ℝ)))
      ((μ d : ℝ) * Real.log ((N+y : ℕ) / (d : ℝ)))
    (b - (μ d : ℝ) * A) * ((y : ℝ) / d) - |b| - |(μ d : ℝ)| * B

/-- A one-sided Type II estimate. Both factors are above their cutoffs,
and the signed divisor coefficient depends on the first factor alone. -/
def H2 : Prop := ∀ p : ℕ, 1024 ≤ p → p.Prime → (p+2).Prime →
  let U := 2 ^ (Nat.log 2 p.sqrt + 1)
  let V := p.sqrt.sqrt
  (∑ n ∈ Ioo (p^2) ((p+2)^2),
    ∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
      (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) ≤ 3 * (p : ℝ) / 2

/-- The only possible square in this interval is the square of the even
midpoint of the two odd endpoints. All higher prime powers have small base. -/
lemma base_bound (p n : ℕ) (h : 1024 ≤ p) (hp : p.Prime)
    (hn : n ∈ Ioo (p^2) ((p+2)^2)) (hw : IsPrimePow n) (hc : ¬ n.Prime) :
    n.minFac ≤ p / 8 := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hn
  have hn1 : n ≠ 1 := by nlinarith
  have hb := Nat.minFac_prime hn1
  let k := n.factorization n.minFac
  have he : n.minFac ^ k = n := hw.minFac_pow_factorization_eq
  have h3 : 3 ≤ k := by
    by_contra! hsmall
    interval_cases k
    · simp only [pow_zero] at he
      exact hn1 he.symm
    · rw [pow_one] at he
      exact hc (he ▸ hb)
    · have hmid : n.minFac = p + 1 := by
        have h1 : p < n.minFac := by nlinarith
        have h2 : n.minFac < p + 2 := by nlinarith
        omega
      have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have odd' := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
      omega
  have hcube := Nat.pow_le_pow_right hb.pos h3
  rw [he] at hcube
  apply Nat.le_div_iff_mul_le (by decide : 0 < 8) |>.mpr
  by_contra! hlarge
  have hpow := Nat.pow_le_pow_left hlarge.le 3
  nlinarith [Nat.mul_le_mul_right (p^2) h]

/-- At most one power of a fixed prime can occur, since the ratio of
the endpoints is strictly below two. -/
lemma same_base {p m n : ℕ} (h : 1024 ≤ p)
    (hm : m ∈ Ioo (p^2) ((p+2)^2)) (hn : n ∈ Ioo (p^2) ((p+2)^2))
    (wm : IsPrimePow m) (wn : IsPrimePow n) (eq : m.minFac = n.minFac) : m = n := by
  obtain ⟨ml,mu⟩ := mem_Ioo.mp hm
  obtain ⟨nl,nu⟩ := mem_Ioo.mp hn
  have hm' := wm.minFac_pow_factorization_eq
  have hn' := wn.minFac_pow_factorization_eq
  rw [eq] at hm'
  have two := (Nat.minFac_prime (n := n) (by nlinarith)).two_le
  rcases lt_trichotomy (m.factorization n.minFac) (n.factorization n.minFac) with e|e|e
  · have mul := Nat.pow_le_pow_right (Nat.minFac_pos n) (Nat.succ_le_of_lt e)
    rw [pow_succ, hm', hn'] at mul
    nlinarith
  · rw [e, hn'] at hm'
    exact hm'.symm
  · have mul := Nat.pow_le_pow_right (Nat.minFac_pos n) (Nat.succ_le_of_lt e)
    rw [pow_succ, hn', hm'] at mul
    nlinarith

/-- A local Chebyshev bound for the contribution of proper prime powers. -/
lemma composite_mass (p : ℕ) (h : 1024 ≤ p) (hp : p.Prime) :
    (∑ n ∈ Ioo (p^2) ((p+2)^2) with ¬ n.Prime, Λ n) ≤ 3 * (p : ℝ) / 8 := by
  classical
  let C := (Ioo (p^2) ((p+2)^2)).filter (fun n => ¬ n.Prime)
  let S := C.filter IsPrimePow
  have inj : Set.InjOn Nat.minFac S := by
    intro m hm n hn he
    obtain ⟨hm,wm⟩ := mem_filter.mp (show m ∈ S from hm)
    obtain ⟨hn,wn⟩ := mem_filter.mp (show n ∈ S from hn)
    exact same_base h (mem_filter.mp hm).1 (mem_filter.mp hn).1 wm wn he
  have sub : S.image Nat.minFac ⊆ Nat.primesLE (p / 8) := by
    intro b hb
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
    obtain ⟨hc,hw⟩ := mem_filter.mp hn
    obtain ⟨hi,hc⟩ := mem_filter.mp hc
    have hl := (mem_Ioo.mp hi).1
    rw [Nat.mem_primesLE]
    exact ⟨base_bound p n h hp hi hw hc, Nat.minFac_prime (by nlinarith)⟩
  calc
    (∑ n ∈ C, Λ n) = ∑ n ∈ S, Λ n := by
      symm
      exact sum_filter_of_ne fun _ _ hn => vonMangoldt_ne_zero_iff.mp hn
    _ = ∑ b ∈ S.image Nat.minFac, Real.log b := by
      rw [sum_image inj]
      exact sum_congr rfl fun n hn => by
        rw [vonMangoldt_apply, if_pos (mem_filter.mp hn).2]
    _ ≤ ∑ b ∈ Nat.primesLE (p / 8), Real.log b := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro b hb _
      have hpr := (Nat.mem_primesLE.mp hb).2
      exact Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    _ = Chebyshev.theta (↑(p / 8 : ℕ)) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * (↑(p / 8 : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 3 * (p : ℝ) / 8 := by
      have hb : (↑(p / 8 : ℕ) : ℝ) * 8 ≤ p := by exact_mod_cast Nat.div_mul_le_self p 8
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      nlinarith [Nat.cast_nonneg (α := ℝ) (p / 8)]

lemma psi_suffices (p : ℕ) (h : 1024 ≤ p) (hp : p.Prime)
    (hpsi : (p : ℝ) ≤ ∑ n ∈ Ioo (p^2) ((p+2)^2), Λ n) :
    4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  let I := Ioo (p^2) ((p+2)^2)
  by_contra! hcard
  have hp' : (1024 : ℝ) ≤ p := by exact_mod_cast h
  have hlog : 6 * Real.log ((p : ℝ) + 2) < 5 * p / 8 := by
    have ha := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)
    have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < ((p : ℝ) + 2) / 32)
    rw [Real.log_div (by positivity) (by norm_num)] at hb
    linarith
  have hmass : (∑ n ∈ I with n.Prime, Λ n) < 5 * (p : ℝ) / 8 := by
    calc
      _ ≤ ∑ _n ∈ I with _n.Prime, Real.log (((p+2)^2 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hi,hprime⟩ := mem_filter.mp hn
        apply vonMangoldt_le_log.trans
        exact Real.log_le_log (by exact_mod_cast hprime.pos)
          (by exact_mod_cast (mem_Ioo.mp hi).2.le)
      _ ≤ 3 * Real.log (((p+2)^2 : ℕ) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast Nat.le_of_lt_succ hcard
        · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ (p+2)^2 by nlinarith))
      _ < _ := by
        push_cast
        rw [Real.log_pow]
        norm_num
        linarith
  have hsplit := sum_filter_add_sum_filter_not I Nat.Prime (fun n => Λ n)
  have hc := composite_mass p h hp
  change (p : ℝ) ≤ ∑ n ∈ I, Λ n at hpsi
  change (∑ n ∈ I with ¬ n.Prime, Λ n) ≤ _ at hc
  linarith

/- A table of four witnesses for each possible small twin start. The
kernel checks both coverage and the primality of the witnesses. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma small_twins (p : ℕ) (h : 40 ≤ p) (b : p < 1024) (hp : p.Prime) (hq : (p+2).Prime) :
    4 ≤ ((Ioo (p^2) ((p+2)^2)).filter Nat.Prime).card := by
  let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [(41, 1693, 1697, 1699, 1709),
     (59, 3491, 3499, 3511, 3517),
     (71, 5051, 5059, 5077, 5081),
     (101, 10211, 10223, 10243, 10247),
     (107, 11467, 11471, 11483, 11489),
     (137, 18773, 18787, 18793, 18797),
     (149, 22229, 22247, 22259, 22271),
     (179, 32051, 32057, 32059, 32063),
     (191, 36493, 36497, 36523, 36527),
     (197, 38821, 38833, 38839, 38851),
     (227, 51539, 51551, 51563, 51577),
     (239, 57131, 57139, 57143, 57149),
     (269, 72367, 72379, 72383, 72421),
     (281, 78977, 78979, 78989, 79031),
     (311, 96731, 96737, 96739, 96749),
     (347, 120413, 120427, 120431, 120473),
     (419, 175573, 175601, 175621, 175631),
     (431, 185767, 185789, 185797, 185813),
     (461, 212557, 212561, 212573, 212579),
     (521, 271451, 271463, 271471, 271483),
     (569, 323767, 323789, 323797, 323801),
     (599, 358811, 358829, 358847, 358859),
     (617, 380707, 380713, 380729, 380753),
     (641, 410899, 410903, 410929, 410953),
     (659, 434293, 434297, 434303, 434311),
     (809, 654491, 654499, 654509, 654527),
     (821, 674057, 674059, 674071, 674083),
     (827, 683933, 683939, 683957, 683983),
     (857, 734471, 734473, 734477, 734479),
     (881, 776173, 776177, 776179, 776183),
     (1019, 1038383, 1038391, 1038409, 1038421)]
  have cover : (List.range 1024).all (fun i =>
      decide (i < 40) || !(i.gcd (Nat.factorial 32) == 1) ||
      !((i+2).gcd (Nat.factorial 32) == 1) || (rows.map Prod.fst).contains i) = true := by
    decide +kernel
  have found : p ∈ rows.map Prod.fst := by
    have chk := List.all_eq_true.mp cover p (List.mem_range.mpr b)
    have h1 : p.gcd (Nat.factorial 32) = 1 := hp.coprime_factorial_of_lt (by omega)
    have h2 : (p+2).gcd (Nat.factorial 32) = 1 := hq.coprime_factorial_of_lt (by omega)
    simpa [not_lt.mpr h, h1, h2] using chk
  have valid : ∀ t ∈ rows, let (i,a,b,c,d) := t
                          i^2 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < (i+2)^2 ∧
                          a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime := by
    simp only [rows, List.forall_mem_cons]
    norm_num
  obtain ⟨⟨i,a,b,c,d⟩, ht, he⟩ := List.mem_map.mp found
  change i = p at he
  subst i
  obtain ⟨ha,hab,hbc,hcd,hd,pa,pb,pc,pd⟩ := valid _ ht
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ (Ioo (p^2) ((p+2)^2)).filter Nat.Prime := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, by assumption⟩
  have four : ({a,b,c,d} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_pair (by omega)]
  exact four ▸ card_le_card sub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1210.erdos_1210.R3.H2.lean#L402-L412 (via LTS Wiki)
lemma card_filter_dvd_Ioc (N y m : ℕ) :
    ((Ioc N (N + y)).filter (m ∣ ·)).card + N / m = (N + y) / m := by
  have hu : Ioc 0 N ∪ Ioc N (N + y) = Ioc 0 (N + y) :=
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _)
  have hdisj : Disjoint (Ioc 0 N) (Ioc N (N + y)) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_Ioc] at ha hb
    omega
  rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div, ← hu, filter_union,
    card_union_of_disjoint (disjoint_filter_filter hdisj), add_comm]
/-- A window of length y has y/m multiples of m, with error at most one. -/
lemma multiple_error (N y m : ℕ) (hm : 0 < m) :
    |((((Ioc N (N+y)).filter (m ∣ ·)).card : ℝ) - (y : ℝ) / m)| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx (a : ℕ) : (↑(a / m) : ℝ) * m ≤ a ∧
      (a : ℝ) < (↑(a / m) + 1 : ℝ) * m := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self a m
    · exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (a/m))
  have he : (((Ioc N (N+y)).filter (m ∣ ·)).card : ℝ) + ↑(N/m : ℕ) =
      ↑((N+y)/m : ℕ) := by exact_mod_cast card_filter_dvd_Ioc N y m
  have hlo := hx N
  have hhi := hx (N+y)
  push_cast at hhi
  rw [eq_sub_of_add_eq he, abs_le]
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hm']
    linarith
  · rw [sub_le_iff_le_add, add_comm (1 : ℝ), ← sub_le_iff_le_add, le_div_iff₀ hm']
    linarith

lemma divisors_cut {n : ℕ} (hn : 0 < n) (U : ℕ) :
    n.divisors.filter (· ≤ U) = (Ioc 0 U).filter (· ∣ n) := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, h.1.1⟩,
    fun h => ⟨⟨h.2,hn.ne'⟩,h.1.2⟩⟩

/-- Swap the sum over multiples with the sum over small divisors. -/
lemma sum_short_divisors (N y U : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Ioc N (N+y), ∑ d ∈ n.divisors.filter (· ≤ U), f d n) =
    ∑ d ∈ Ioc 0 U, ∑ n ∈ (Ioc N (N+y)).filter (d ∣ ·), f d n := by
  simp_rw [sum_filter (s := Ioc N (N+y))]
  rw [sum_comm (s := Ioc 0 U)]
  refine sum_congr rfl fun n hn => ?_
  rw [divisors_cut (Nat.zero_le N |>.trans_lt (mem_Ioc.mp hn).1), sum_filter]

/-- For either sign of w, the cost of replacing a count by its mean is
at most the absolute value of the weight. -/
lemma weighted_count (N y m : ℕ) (hm : 0 < m) (w : ℝ) :
    |w * (((Ioc N (N+y)).filter (m ∣ ·)).card : ℝ) - w * ((y : ℝ) / m)| ≤ |w| := by
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg w) (multiple_error N y m hm)

/-- In the logarithmic term take the worse endpoint for each Möbius sign. -/
lemma lower_log (N y d : ℕ) (hN : 0 < N) (hd : 0 < d) (w : ℝ) :
    let b := min (w * Real.log (N / (d : ℝ))) (w * Real.log ((N + y : ℕ) / (d : ℝ)))
    b * ((y : ℝ) / d) - |b| ≤
      ∑ n ∈ (Ioc N (N+y)).filter (d ∣ ·), w * Real.log (n / d : ℕ) := by
  intro b
  have he := (abs_le.mp (weighted_count N y d hd b)).1
  calc
    _ ≤ b * (((Ioc N (N+y)).filter (d ∣ ·)).card : ℝ) := by linarith
    _ = ∑ _n ∈ (Ioc N (N+y)).filter (d ∣ ·), b := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hI,hdiv⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hI
      have hn' := hN.trans lo
      rw [Nat.cast_div hdiv (by positivity : (d : ℝ) ≠ 0)]
      rcases le_total 0 w with hw|hw
      · apply (min_le_left _ _).trans
        apply mul_le_mul_of_nonneg_left _ hw
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast lo.le) (by positivity)
      · apply (min_le_right _ _).trans
        apply mul_le_mul_of_nonpos_left _ hw
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)

/-- Reindex the small prime-power correction by q and d. -/
lemma small_correction (n U V : ℕ) (hn : 0 < n) :
    (∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
      (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) =
    ∑ d ∈ Ioc 0 U, ∑ q ∈ Ioc 0 V, if d*q ∣ n then (μ d : ℝ) * Λ q else 0 := by
  rw [sum_filter, ← Nat.sum_div_divisors n, sum_comm (s := Ioc 0 U)]
  have he : (∑ q ∈ n.divisors, if n / (n / q) ≤ V then
      (∑ d ∈ (n / q).divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / (n / q)) else 0) =
      ∑ q ∈ n.divisors.filter (· ≤ V), (∑ d ∈ (n/q).divisors.filter (· ≤ U),
        (μ d : ℝ)) * Λ q := by
    rw [sum_filter]
    refine sum_congr rfl fun q hq => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hq) hn.ne']
  rw [he, divisors_cut hn, sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : q ∣ n
  · have hpos := Nat.div_pos (Nat.le_of_dvd hn h) (mem_Ioc.mp hq).1
    rw [if_pos h, divisors_cut hpos, sum_mul, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp only [Nat.dvd_div_iff_mul_dvd h, mul_comm q d]
  · rw [if_neg h]
    symm
    exact sum_eq_zero fun d _ => if_neg (fun hd => h ((dvd_mul_left q d).trans hd))

/-- A lower bound for the full Type I contribution using only sums up to
U and V. All rounding errors are included, without cancellation. -/
lemma typeI_lower (N y U V : ℕ) (hN : 0 < N) :
    (∑ d ∈ Ioc 0 U,
      let b := min ((μ d : ℝ) * Real.log (N / (d : ℝ)))
        ((μ d : ℝ) * Real.log ((N+y : ℕ) / (d : ℝ)))
      b * ((y : ℝ) / d) - |b| -
        ∑ q ∈ Ioc 0 V, ((μ d : ℝ) * Λ q * ((y : ℝ) / (d*q : ℕ)) + |(μ d : ℝ) * Λ q|)) ≤
    ∑ n ∈ Ioc N (N+y),
      ((∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ)) -
       ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
         (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
  rw [sum_sub_distrib (s := Ioc N (N+y)), sum_short_divisors N y U
    (fun d n => (μ d : ℝ) * Real.log (n / d : ℕ))]
  rw [sum_congr (s₁ := Ioc N (N+y)) rfl (fun n hn =>
    small_correction n U V (hN.trans (mem_Ioc.mp hn).1)), sum_comm (s := Ioc N (N+y)),
    ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  have hdp := (mem_Ioc.mp hd).1
  apply sub_le_sub (lower_log N y d hN hdp (μ d : ℝ))
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hpos := Nat.mul_pos hdp (mem_Ioc.mp hq).1
  have he := (abs_le.mp (weighted_count N y (d*q) hpos ((μ d : ℝ) * Λ q))).2
  linarith

lemma collect_correction (V y d : ℕ) (w b : ℝ) :
    (b - w * (∑ q ∈ Ioc 0 V, Λ q / (q : ℝ))) * ((y : ℝ) / d) - |b| -
      |w| * (∑ q ∈ Ioc 0 V, Λ q) =
    b * ((y : ℝ) / d) - |b| -
      ∑ q ∈ Ioc 0 V, (w * Λ q * ((y : ℝ) / (d*q : ℕ)) + |w * Λ q|) := by
  rw [sub_mul, mul_sum, sum_mul, mul_sum, sum_add_distrib]
  have hw : (∑ q ∈ Ioc 0 V, w * (Λ q / (q : ℝ)) * ((y : ℝ) / d)) =
      ∑ q ∈ Ioc 0 V, w * Λ q * ((y : ℝ) / (d*q : ℕ)) := by
    refine sum_congr rfl fun q _ => ?_
    rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [hw, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  ring

lemma typeI_bound (hi : H1) (p : ℕ) (hl : 1024 ≤ p) (hp : p.Prime) (hq : (p+2).Prime) :
    let U := 2 ^ (Nat.log 2 p.sqrt + 1)
    let V := p.sqrt.sqrt
    5 * (p : ℝ) / 2 ≤ ∑ n ∈ Ioo (p^2) ((p+2)^2),
      ((∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ)) -
       ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
         (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
  intro U V
  have hw : Ioo (p^2) ((p+2)^2) = Ioc (p^2) (p^2+(4*p+3)) := by
    ext n
    rw [mem_Ioo, mem_Ioc, show (p+2)^2 = p^2+(4*p+3)+1 by ring]
    omega
  rw [hw]
  refine (hi p hl hp hq).trans (le_trans ?_ (typeI_lower _ _ U V (by positivity)))
  exact le_of_eq (sum_congr rfl fun d _ => collect_correction V (4*p+3) d (μ d : ℝ) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.lean#L69-L170 (via LTS Wiki)
lemma vaughan_identity {U V n : ℕ} (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ))
      - (∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a))
      - (∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
  let muLe : ArithmeticFunction ℝ := ⟨fun k => if k ≤ U then (μ k : ℝ) else 0, by simp⟩
  let muGt : ArithmeticFunction ℝ := ⟨fun k => if U < k then (μ k : ℝ) else 0, by simp⟩
  let lamLe : ArithmeticFunction ℝ := ⟨fun k => if k ≤ V then Λ k else 0, by simp⟩
  let lamGt : ArithmeticFunction ℝ := ⟨fun k => if V < k then Λ k else 0, by simp⟩
  have hmuLe_apply : ∀ k, muLe k = if k ≤ U then (μ k : ℝ) else 0 := fun _ => rfl
  have hmuGt_apply : ∀ k, muGt k = if U < k then (μ k : ℝ) else 0 := fun _ => rfl
  have hlamLe_apply : ∀ k, lamLe k = if k ≤ V then Λ k else 0 := fun _ => rfl
  have hlamGt_apply : ∀ k, lamGt k = if V < k then Λ k else 0 := fun _ => rfl
  have hmu : muGt = (μ : ArithmeticFunction ℝ) - muLe := by
    have hadd : muLe + muGt = (μ : ArithmeticFunction ℝ) := by
      ext k
      rw [ArithmeticFunction.add_apply, intCoe_apply, hmuLe_apply, hmuGt_apply]
      split_ifs <;> first | omega | ring
    rw [← hadd]; ring
  have hlam : lamGt = Λ - lamLe := by
    have hadd : lamLe + lamGt = Λ := by
      ext k
      rw [ArithmeticFunction.add_apply, hlamLe_apply, hlamGt_apply]
      split_ifs <;> first | omega | ring
    rw [← hadd]; ring
  have hconv : Λ = lamLe + muLe * ArithmeticFunction.log - muLe * lamLe * ζ + muGt * lamGt * ζ := by
    rw [hmu, hlam]
    have h1 : (μ : ArithmeticFunction ℝ) * Λ * ζ = Λ := by
      rw [mul_assoc, vonMangoldt_mul_zeta, moebius_mul_log_eq_vonMangoldt]
    have h2 : (μ : ArithmeticFunction ℝ) * lamLe * ζ = lamLe := by
      rw [mul_right_comm, coe_moebius_mul_coe_zeta, one_mul]
    have h3 : muLe * Λ * ζ = muLe * ArithmeticFunction.log := by
      rw [mul_assoc, vonMangoldt_mul_zeta]
    calc
      Λ = lamLe + muLe * ArithmeticFunction.log - muLe * lamLe * ζ
            + ((μ : ArithmeticFunction ℝ) * Λ * ζ - (μ : ArithmeticFunction ℝ) * lamLe * ζ
               - muLe * Λ * ζ + muLe * lamLe * ζ) := by
            rw [h1, h2, h3]; ring
      _ = lamLe + muLe * ArithmeticFunction.log - muLe * lamLe * ζ
            + ((μ : ArithmeticFunction ℝ) - muLe) * (Λ - lamLe) * ζ := by
            ring
  have happly : Λ n = (muLe * ArithmeticFunction.log) n
      - (muLe * lamLe * ζ) n + (muGt * lamGt * ζ) n := by
    have h := congr_fun (congr_arg DFunLike.coe hconv) n
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
      hlamLe_apply, if_neg (not_le.mpr hn), zero_add] at h
    simpa only [sub_eq_add_neg] using h
  have hmuLe_log : (muLe * ArithmeticFunction.log) n =
      ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ) := by
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => muLe d * ArithmeticFunction.log m)]
    simp only [hmuLe_apply, log_apply, ite_mul, zero_mul, sum_ite,
      sum_const_zero, add_zero]
  have hmuLe_zeta : ∀ a : ℕ, (muLe * ζ) a = ∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ) := by
    intro a
    rw [coe_mul_zeta_apply]
    simp only [hmuLe_apply, sum_ite, sum_const_zero, add_zero]
  have hmuGt_zeta : ∀ a : ℕ, (muGt * ζ) a = ∑ d ∈ a.divisors.filter (U < ·), (μ d : ℝ) := by
    intro a
    rw [coe_mul_zeta_apply]
    simp only [hmuGt_apply, sum_ite, sum_const_zero, add_zero]
  have hmuGt_zero : ∀ {a : ℕ}, a ≤ U → (muGt * ζ) a = 0 := by
    intro a ha
    rw [hmuGt_zeta]
    apply sum_eq_zero
    intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    have hda : d ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    omega
  have hmuGt_neg : ∀ {a : ℕ}, U < a →
      (muGt * ζ) a = -(∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) := by
    intro a ha
    have hc : muGt * ζ = 1 - muLe * ζ := by
      rw [hmu, sub_mul, coe_moebius_mul_coe_zeta]
    have ha1 : a ≠ 1 := by omega
    have h := congr_fun (congr_arg DFunLike.coe hc) a
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
      ArithmeticFunction.one_apply, if_neg ha1, zero_add, hmuLe_zeta] at h
    exact h
  have hterm2 : (muLe * lamLe * ζ) n =
      ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a) := by
    rw [mul_right_comm, mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a c => (muLe * ζ) a * lamLe c)]
    simp only [hmuLe_zeta, hlamLe_apply, mul_ite, mul_zero,
      sum_ite, sum_const_zero, add_zero]
  have hterm3 : (muGt * lamGt * ζ) n =
      -(∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
    rw [mul_right_comm, mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a c => (muGt * ζ) a * lamGt c),
      ← sum_neg_distrib, sum_filter]
    apply sum_congr rfl
    intro a _
    simp only [hlamGt_apply]
    by_cases hUa : U < a
    · by_cases hVa : V < n / a
      · simp only [hUa, hVa, and_self, ↓reduceIte, hmuGt_neg hUa, neg_mul]
      · simp only [hUa, hVa, and_false, ↓reduceIte, mul_zero]
    · simp only [hUa, false_and, ↓reduceIte, hmuGt_zero (not_lt.mp hUa), zero_mul]
  rw [happly, hmuLe_log, hterm2, hterm3, ← sub_eq_add_neg]
theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R2_H2_R1.H1 := by
  intro hi hii n hn
  let p := n.nth Nat.Prime
  have hp : p.Prime := Nat.prime_nth_prime n
  have hp40 : 40 ≤ p := hn.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n)
  change (n+1).nth Nat.Prime = p + 2 → _
  intro ht
  have hq := Nat.prime_nth_prime (n+1)
  rw [ht] at hq ⊢
  by_cases h : p < 1024
  · exact small_twins p hp40 h hp hq
  have hl := le_of_not_gt h
  apply psi_suffices p hl hp
  let V := p.sqrt.sqrt
  let U := 2 ^ (Nat.log 2 p.sqrt + 1)
  have he : ∀ m ∈ Ioo (p^2) ((p+2)^2), V < m := by
    intro m hm
    have low := (mem_Ioo.mp hm).1
    exact ((Nat.sqrt_le_self p.sqrt).trans (Nat.sqrt_le_self p)).trans_lt (by nlinarith)
  rw [sum_congr rfl (fun m hm => vaughan_identity (show 1 ≤ U by unfold U; exact Nat.one_le_pow _ _ (by decide))
    (he m hm)), sum_sub_distrib]
  exact le_trans (by linarith : (p : ℝ) ≤ 5 * p / 2 - 3 * p / 2)
    (sub_le_sub (typeI_bound hi p hl hp hq) (hii p hl hp hq))

end OMA.R_Brocard_brocard_conjecture_R2_H2_R1_H1_R1
