import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1
import Mathlib

/-!
Reduction of step R1.H1.R1.H1 (a divisor-rich K with uniform progression bounds) to
H1, the pure analytic input of Prachar 1955 (his Hilfssatz 1, a theorem of Rodosskii 1954
and Tatuzawa 1951: primes are well distributed in the progressions 1 mod d for every modulus
d up to exp(c log x / log log x), outside the multiples of a bounded set of exceptional primes),
and H2, Chebyshev's lower bound theta(y) at least y/2.
H1 is implied by Alford-Granville-Pomerance, Annals of Math. 140 (1994), statement (0.3)
with y = x (their Theorem 2.1), and by the step R1.H1.R2.H1 (moduli d with d^10 at most x).
Construction: y = 2^m, x = 2^(K m y) with c K at least 8, K = product of the primes up to y
outside the exceptional set; every divisor of K is at most 4^y, inside the range of H1.
-/

namespace OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1

open Filter Finset

/-- Prachar's Hilfssatz 1 (Rodosskii 1954, Tatuzawa 1951), lower-bound form: for large x, outside
the multiples of at most B exceptional primes, every modulus d up to exp(c log x / log log x)
satisfies pi(x) at most A phi(d) pi(x; d, 1). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A B : ℕ, ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, E.card ≤ B ∧
    (∀ q ∈ E, q.Prime) ∧ ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ Real.exp (c * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) →
      (∀ q ∈ E, ¬ q ∣ d) →
      (Nat.primesLE x).card ≤ A * d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card

/-- Chebyshev: theta(y) is at least y/2 for all large y. -/
def H2 : Prop :=
  ∀ᶠ y : ℕ in atTop, (y : ℝ) ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p

theorem cube_le_two_pow (m : ℕ) (h : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have a := Nat.mul_le_mul_right (m ^ 2) (by omega : 5 ≤ m)
    have b := Nat.mul_le_mul_right m (by omega : 5 ≤ m)
    have step : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by nlinarith only [a, b, hm]
    rw [pow_succ 2]; omega

theorem dyadicPrimeCount (m : ℕ) (hm : 10 ≤ m) :
    2 ^ m ≤ 2 * (Nat.primesLE (2 ^ m)).card * m := by
  let y := 2 ^ m
  have big : 1 < y := one_lt_pow₀ (by decide) (by omega)
  have hy : (1 : ℝ) < y := by exact_mod_cast big
  have atY := (div_le_iff₀ (Real.log_pos hy)).mp (Chebyshev.pi_ge y)
  have logY : Real.log (y : ℝ) = (m : ℝ) * Real.log 2 := by simp [y, Real.log_pow]
  have up : Real.log ((y : ℝ) + 1) ≤ ((m : ℝ) + 1) * Real.log 2 := calc
    _ ≤ Real.log ((2 : ℝ) ^ (m + 1)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_succ]
      have eqy : (y : ℝ) = (2 : ℝ) ^ m := by simp [y]
      linarith [hy, eqy]
    _ = _ := by rw [Real.log_pow]; push_cast; rfl
  rw [logY] at atY
  have hr : (y : ℝ) ≤ (y.primeCounting : ℝ) * m + (m + 1) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    nlinarith only [atY, up]
  have hn : y ≤ y.primeCounting * m + (m + 1) := by exact_mod_cast hr
  have cube := cube_le_two_pow m hm
  have tiny : 2 * (m + 1) ≤ m ^ 3 := by
    nlinarith [sq_nonneg (m : ℤ), Nat.mul_le_mul_right (m ^ 2) hm]
  change y ≤ 2 * (Nat.primesLE y).card * m
  rw [Nat.primesLE_card_eq_primeCounting]
  change m ^ 3 ≤ y at cube
  rw [Nat.mul_assoc]
  omega


theorem apRange {c : ℝ} {K m y h : ℕ} (hK : 8 ≤ c * K) (hKm : K ≤ m) (hm : 1 ≤ m)
    (hy : y = 2 ^ m) (hh : h = K * m * y) :
    (4 : ℝ) ^ y ≤ Real.exp (c * Real.log ((2 ^ h : ℕ) : ℝ) /
      Real.log (Real.log ((2 ^ h : ℕ) : ℝ))) := by
  have K1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0] at hK; simp at hK; linarith
    · exact h0
  have my : m ≤ y := by rw [hy]; exact (Nat.lt_two_pow_self (n := m)).le
  have y2 : 2 ≤ y := by
    rw [hy]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h2 : 2 ≤ h := by
    rw [hh]
    have : 1 ≤ K * m := Nat.mul_le_mul K1 hm
    nlinarith
  have hle : h ≤ y * y * y := by
    rw [hh]
    have a : K * m ≤ y * y := Nat.mul_le_mul (hKm.trans my) my
    nlinarith
  have logx : Real.log ((2 ^ h : ℕ) : ℝ) = h * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  rw [logx]
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hR2 : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have Lx1 : 1 < (h : ℝ) * Real.log 2 := by nlinarith
  have hLL : Real.log ((h : ℝ) * Real.log 2) ≤ 3 * m * Real.log 2 := by
    have hb : (h : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (3 * m) := by
      have hR : (h : ℝ) ≤ (y : ℝ) * y * y := by exact_mod_cast hle
      have yy : (y : ℝ) * y * y = (2 : ℝ) ^ (3 * m) := by rw [hy]; push_cast; ring
      have h0 : (0 : ℝ) ≤ h := by positivity
      nlinarith
    calc Real.log ((h : ℝ) * Real.log 2) ≤ Real.log ((2 : ℝ) ^ (3 * m)) :=
          Real.log_le_log (by positivity) hb
      _ = 3 * m * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have LLpos : 0 < Real.log ((h : ℝ) * Real.log 2) := Real.log_pos Lx1
  rw [show (4 : ℝ) ^ y = Real.exp (y * Real.log 4) by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 ^ y), Real.log_pow]]
  apply Real.exp_le_exp.2
  rw [le_div_iff₀ LLpos]
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [log4]
  have hR : (h : ℝ) = K * m * y := by rw [hh]; push_cast; ring
  have pos : (0 : ℝ) ≤ (m : ℝ) * y * Real.log 2 := by positivity
  calc (y : ℝ) * (2 * Real.log 2) * Real.log ((h : ℝ) * Real.log 2)
      ≤ y * (2 * Real.log 2) * (3 * m * Real.log 2) :=
        mul_le_mul_of_nonneg_left hLL (by positivity)
    _ = 6 * Real.log 2 * ((m : ℝ) * y * Real.log 2) := by ring
    _ ≤ 8 * ((m : ℝ) * y * Real.log 2) := by nlinarith
    _ ≤ (c * K) * ((m : ℝ) * y * Real.log 2) := by gcongr
    _ = c * (h * Real.log 2) := by rw [hR]; ring


lemma card_filter_eq (x d : ℕ) :
    ((Nat.primesLE x).filter (fun p => d ∣ p - 1)) =
      (range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p - 1) := by
  ext p
  simp only [mem_filter, Nat.mem_primesLE, mem_range, Nat.lt_succ_iff, and_assoc]

lemma log_sum_sdiff {y m B : ℕ} {E : Finset ℕ} (eb : E.card ≤ B) (hy : y = 2 ^ m)
    (hm : 100 ≤ m) (hB : B ≤ m)
    (hθ : (y : ℝ) ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p) :
    (y : ℝ) / 4 ≤ ∑ p ∈ Nat.primesLE y \ E, Real.log p := by
  have hsub : Nat.primesLE y ∩ E ⊆ Nat.primesLE y := inter_subset_left
  have hsplit : ∑ p ∈ Nat.primesLE y \ (Nat.primesLE y ∩ E), Real.log (p : ℝ) +
      ∑ p ∈ Nat.primesLE y ∩ E, Real.log (p : ℝ) = ∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) :=
    Finset.sum_sdiff hsub
  rw [sdiff_inter_self_left] at hsplit
  have ly : Real.log (y : ℝ) = m * Real.log 2 := by
    rw [hy]; push_cast; rw [Real.log_pow]
  have hsmall : ∑ p ∈ Nat.primesLE y ∩ E, Real.log (p : ℝ) ≤ B * (m * Real.log 2) := by
    calc ∑ p ∈ Nat.primesLE y ∩ E, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Nat.primesLE y ∩ E, Real.log (y : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hp1 := Nat.mem_primesLE.mp (mem_inter.mp hp).1
          exact Real.log_le_log (by exact_mod_cast hp1.2.pos) (by exact_mod_cast hp1.1)
      _ = (Nat.primesLE y ∩ E).card * Real.log y := by simp
      _ ≤ B * (m * Real.log 2) := by
          have c1 : ((Nat.primesLE y ∩ E).card : ℝ) ≤ B := by
            exact_mod_cast (card_le_card inter_subset_right).trans eb
          rw [ly]
          have : (0 : ℝ) ≤ m * Real.log 2 := by positivity
          exact mul_le_mul_of_nonneg_right c1 this
  have cube : m ^ 3 ≤ y := by rw [hy]; exact cube_le_two_pow m (by omega)
  have h1 : 4 * (B * m) ≤ y := calc
    4 * (B * m) ≤ 4 * (m * m) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right m hB)
    _ ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) (by omega : 4 ≤ m)
    _ = m ^ 3 := by ring
    _ ≤ y := cube
  have h1R : 4 * ((B : ℝ) * m) ≤ y := by exact_mod_cast h1
  have l2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have l2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBm : (B : ℝ) * (m * Real.log 2) ≤ B * m := by
    have : (0 : ℝ) ≤ B * m := by positivity
    nlinarith
  linarith

lemma natFacts {m y B Pc pi : ℕ} (hm : 100 ≤ m) (hB : B ≤ m) (cube : m ^ 3 ≤ y)
    (py : y ≤ 2 * pi * m) (cP : pi - B ≤ Pc) : 9 * m ≤ Pc ∧ y ≤ 8 * m * Pc := by
  have many : 10 * m ≤ pi := by
    by_contra! small
    have psmall := Nat.mul_le_mul_right m (by omega : 2 * pi ≤ 20 * m)
    have mbig := Nat.mul_le_mul_right (m ^ 2) hm
    nlinarith only [psmall, mbig, py, cube, hm]
  have Pbig : 9 * m ≤ Pc := by omega
  refine ⟨Pbig, ?_⟩
  have a1 : pi ≤ Pc + B := by omega
  have a2 : 2 * pi * m ≤ 2 * (Pc + B) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 a1)
  have a3 : B * m ≤ Pc * m := Nat.mul_le_mul_right m (by omega)
  nlinarith only [a2, a3, py]

lemma loglogBound {L : ℝ} {y m : ℕ} (hy : y = 2 ^ m) (hm : 100 ≤ m) (LK_ge : (y : ℝ) / 4 ≤ L) :
    (m : ℝ) / 2 ≤ Real.log L := by
  have l2 := Real.log_two_gt_d9
  have mR : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have y4pos : (0 : ℝ) < (y : ℝ) / 4 := by
    have : (0 : ℝ) < y := by rw [hy]; positivity
    linarith
  have a := Real.log_le_log y4pos LK_ge
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have b : Real.log ((y : ℝ) / 4) = m * Real.log 2 - 2 * Real.log 2 := by
    have ypos : (0 : ℝ) < y := by linarith
    rw [Real.log_div ypos.ne' (by norm_num), log4, hy]; push_cast; rw [Real.log_pow]
  rw [b] at a
  nlinarith only [a, l2, mR]

lemma logxBound {L LL A' K m y lx : ℝ} (A'0 : 0 ≤ A') (K0 : 0 ≤ K) (m0 : 0 ≤ m) (y0 : 0 ≤ y)
    (LK_ge : y / 4 ≤ L) (LLge : m / 2 ≤ LL) (logx : lx = K * m * y * Real.log 2) :
    lx ≤ (3 * A' + 6 * K + 1) * L * LL := by
  have l2 := Real.log_two_lt_d9
  have L0 : 0 ≤ L := le_trans (by positivity) LK_ge
  have LL0 : 0 ≤ LL := le_trans (by positivity) LLge
  have q1 : y / 4 * (m / 2) ≤ L * LL := mul_le_mul LK_ge LLge (by positivity) L0
  have q2 : (6 * K) * (y / 4 * (m / 2)) ≤ (3 * A' + 6 * K + 1) * (L * LL) :=
    mul_le_mul (by linarith) q1 (by positivity) (by linarith)
  have kmy : 0 ≤ K * m * y := by positivity
  have q3 : K * m * y * Real.log 2 ≤ (6 * K) * (y / 4 * (m / 2)) := by
    have e : (6 * K) * (y / 4 * (m / 2)) = (K * m * y) * (3 / 4) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) kmy
  rw [logx, mul_assoc]
  linarith

lemma divBound {L LL Pc m y : ℝ} (Pc0 : 0 ≤ Pc) (LLpos : 0 < LL) (LK_le : L ≤ y * (2 * Real.log 2))
    (hyR : y ≤ 8 * m * Pc) (LLge : m / 2 ≤ LL) :
    (1 / 32 : ℝ) * L / LL ≤ Pc * Real.log 2 := by
  have l2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ LLpos]
  calc (1 / 32 : ℝ) * L ≤ (1 / 32) * (y * (2 * Real.log 2)) := by linarith
    _ = y * Real.log 2 / 16 := by ring
    _ ≤ (8 * m * Pc) * Real.log 2 / 16 := by
        have := mul_le_mul_of_nonneg_right hyR l2p.le
        linarith
    _ = (Pc * Real.log 2) * (m / 2) := by ring
    _ ≤ (Pc * Real.log 2) * LL := mul_le_mul_of_nonneg_left LLge (by positivity)

lemma apBound {x pi cnt lx h A' K d tot : ℝ} (A'0 : 0 ≤ A') (K0 : 0 ≤ K) (cnt0 : 0 ≤ cnt)
    (h0 : 0 ≤ h) (pi0 : 0 ≤ pi) (d0 : 0 ≤ d) (tot_le : tot ≤ d)
    (hap : pi ≤ A' * tot * cnt) (px : x ≤ 2 * pi * h) (lxh : lx = h * Real.log 2) :
    x ≤ (3 * A' + 6 * K + 1) * d * lx * cnt := by
  have l2 := Real.log_two_gt_d9
  have hπ : pi ≤ A' * d * cnt := by
    have : A' * tot * cnt ≤ A' * d * cnt :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tot_le A'0) cnt0
    linarith
  have hcheb : x ≤ 3 * lx * pi := by
    rw [lxh]
    have e : 2 * h ≤ 3 * (h * Real.log 2) := by nlinarith only [h0, l2]
    have := mul_le_mul_of_nonneg_right e pi0
    linarith
  have lx0 : 0 ≤ lx := by rw [lxh]; positivity
  calc x ≤ 3 * lx * pi := hcheb
    _ ≤ 3 * lx * (A' * d * cnt) := mul_le_mul_of_nonneg_left hπ (by positivity)
    _ = (3 * A') * d * lx * cnt := by ring
    _ ≤ (3 * A' + 6 * K + 1) * d * lx * cnt := by
        have : 0 ≤ d * lx * cnt := by positivity
        have e : (3 * A' + 6 * K + 1) * d * lx * cnt = (3 * A') * d * lx * cnt + (6 * K + 1) * (d * lx * cnt) := by ring
        rw [e]
        have : 0 ≤ (6 * K + 1) * (d * lx * cnt) := by positivity
        linarith

theorem mainA
    (h1 : ∃ c : ℝ, 0 < c ∧ ∃ A B : ℕ, ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, E.card ≤ B ∧
      (∀ q ∈ E, q.Prime) ∧ ∀ d : ℕ, 0 < d →
        (d : ℝ) ≤ Real.exp (c * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) →
        (∀ q ∈ E, ¬ q ∣ d) →
        (Nat.primesLE x).card ≤ A * d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card)
    (h2 : ∀ᶠ y : ℕ in atTop, (y : ℝ) ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p) :
    ∃ a A : ℝ, 0 < a ∧ 1 ≤ A ∧ ∃ᶠ K : ℕ in atTop, ∃ X : ℕ, K ≤ X ∧
      Real.log X ≤ A * Real.log K * Real.log (Real.log K) ∧
      Real.exp (a * Real.log K / Real.log (Real.log K)) ≤ (K.divisors.card : ℝ) ∧
      (∀ d ∈ K.divisors, (X : ℝ) ≤ A * d * Real.log X *
        (((range (X + 1)).filter (fun p => p.Prime ∧ d ∣ p - 1)).card : ℝ)) := by
  classical
  obtain ⟨c, hc, A', B, dist⟩ := h1
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp dist
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp h2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 8 ≤ c * K := by
    obtain ⟨K, hK⟩ := exists_nat_gt (8 / c)
    exact ⟨K, by rw [div_lt_iff₀ hc] at hK; linarith⟩
  have K1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0] at hK; simp at hK; linarith
    · exact h0
  have A'0 : (0 : ℝ) ≤ A' := Nat.cast_nonneg _
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  refine ⟨1 / 32, 3 * A' + 6 * K + 1, by norm_num, by linarith, frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = N + X0 + Y0 + A' + B + K + 100 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = 2 ^ m := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = K * m * y := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = 2 ^ h := ⟨_, rfl⟩
  have hm : 100 ≤ m := by omega
  have hB : B ≤ m := by omega
  have hKm : K ≤ m := by omega
  have hNm : N ≤ m := by omega
  have hX0m : X0 ≤ m := by omega
  have hY0m : Y0 ≤ m := by omega
  clear hmdef
  have my : m ≤ y := by rw [hy]; exact (Nat.lt_two_pow_self (n := m)).le
  have hyh : 100 * y ≤ h := by
    rw [hh]
    have : 100 ≤ K * m := le_trans hm (Nat.le_mul_of_pos_left m K1)
    exact Nat.mul_le_mul_right y this
  have Xx : X0 ≤ x := by
    have a := Nat.lt_two_pow_self (n := h)
    rw [hx]; omega
  have Yy : Y0 ≤ y := by omega
  obtain ⟨E, eb, ep, ap⟩ := hX0 x Xx
  have hθ := hY0 y Yy
  clear hX0 hY0
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = Nat.primesLE y \ E := ⟨_, rfl⟩
  have Pprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    rw [hP] at hp
    exact (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℕ, Kn = ∏ p ∈ P, p := ⟨_, rfl⟩
  have Kpos : 0 < Kn := by
    rw [hKn]; exact prod_pos (fun p hp => (Pprime p hp).pos)
  have Kdvd : Kn ∣ primorial y := by
    rw [hKn]
    have incl : P ⊆ Nat.primesLE y := by rw [hP]; exact sdiff_subset
    exact prod_dvd_prod_of_subset P (Nat.primesLE y) (fun p => p) incl
  have Kle : Kn ≤ 4 ^ y := (Nat.le_of_dvd (primorial_pos y) Kdvd).trans (primorial_le_four_pow y)
  have cP : (Nat.primesLE y).card - B ≤ P.card := by
    have := Finset.card_le_card_sdiff_add_card (s := Nat.primesLE y) (t := E)
    rw [hP]; omega
  have Kge : 2 ^ P.card ≤ Kn := by
    rw [hKn]; exact Finset.pow_card_le_prod _ _ _ (fun p hp => (Pprime p hp).two_le)
  have tau : 2 ^ P.card ≤ Kn.divisors.card := by
    let f := fun S : Finset ℕ => ∏ p ∈ S, p
    have identity : ∀ S ∈ P.powerset, (f S).primeFactors = S := fun S hS =>
      Nat.primeFactors_prod (fun p hp => Pprime p (mem_powerset.mp hS hp))
    have inj : (P.powerset : Set (Finset ℕ)).InjOn f := by
      intro A hA C hC eqn
      rw [← identity A hA, ← identity C hC, eqn]
    have sub : P.powerset.image f ⊆ Kn.divisors := by
      intro d hd
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
      refine Nat.mem_divisors.mpr ⟨?_, Kpos.ne'⟩
      rw [hKn]
      exact prod_dvd_prod_of_subset S P (fun p => p) (mem_powerset.mp hS)
    calc 2 ^ P.card = (P.powerset.image f).card := by rw [card_image_of_injOn inj, card_powerset]
      _ ≤ Kn.divisors.card := card_le_card sub
  have py : y ≤ 2 * (Nat.primesLE y).card * m := by rw [hy]; exact dyadicPrimeCount m (by omega)
  have px : x ≤ 2 * (Nat.primesLE x).card * h := by rw [hx]; exact dyadicPrimeCount h (by omega)
  have cube : m ^ 3 ≤ y := by rw [hy]; exact cube_le_two_pow m (by omega)
  obtain ⟨Pbig, hPc⟩ := natFacts hm hB cube py cP
  have KposR : (0 : ℝ) < Kn := by exact_mod_cast Kpos
  have hlogK : Real.log (Kn : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [hKn, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Pprime p hp).ne_zero
  have LK_ge : (y : ℝ) / 4 ≤ Real.log (Kn : ℝ) := by
    rw [hlogK, hP]; exact log_sum_sdiff eb hy hm hB hθ
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have LK_le : Real.log (Kn : ℝ) ≤ y * (2 * Real.log 2) := by
    have h4 : (Kn : ℝ) ≤ (4 : ℝ) ^ y := by exact_mod_cast Kle
    have := Real.log_le_log KposR h4
    rwa [Real.log_pow, log4] at this
  have LLge := loglogBound hy hm LK_ge
  have mR : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have LLpos : 0 < Real.log (Real.log (Kn : ℝ)) := by linarith
  have NK : N ≤ Kn := by
    have a := Nat.lt_two_pow_self (n := P.card)
    omega
  have Kx : Kn ≤ x := by
    calc Kn ≤ 4 ^ y := Kle
      _ = 2 ^ (2 * y) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = x := hx.symm
  have logx : Real.log (x : ℝ) = (K : ℝ) * m * y * Real.log 2 := by
    rw [hx]; push_cast; rw [Real.log_pow, hh]; push_cast; ring
  refine ⟨Kn, NK, x, Kx, ?_, ?_, ?_⟩
  · exact logxBound A'0 K0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) LK_ge LLge logx
  · have hyR : (y : ℝ) ≤ 8 * m * P.card := by exact_mod_cast hPc
    have r1 := divBound (Nat.cast_nonneg P.card) LLpos LK_le hyR LLge
    calc Real.exp (1 / 32 * Real.log Kn / Real.log (Real.log Kn))
        ≤ Real.exp (P.card * Real.log 2) := Real.exp_le_exp.2 r1
      _ = (2 : ℝ) ^ P.card := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ (Kn.divisors.card : ℝ) := by exact_mod_cast tau
  · intro d hd
    obtain ⟨hdK, -⟩ := Nat.mem_divisors.mp hd
    have d0 : 0 < d := Nat.pos_of_dvd_of_pos hdK Kpos
    have range4 : (4 : ℝ) ^ y ≤ Real.exp (c * Real.log ((2 ^ h : ℕ) : ℝ) /
        Real.log (Real.log ((2 ^ h : ℕ) : ℝ))) := apRange hK hKm (by omega) hy hh
    rw [← hx] at range4
    have dle : (d : ℝ) ≤ Real.exp (c * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
      have a : (d : ℝ) ≤ (4 : ℝ) ^ y := by exact_mod_cast (Nat.le_of_dvd Kpos hdK).trans Kle
      exact a.trans range4
    have dE : ∀ q ∈ E, ¬ q ∣ d := by
      intro q hq hqd
      have hmem : q ∈ Kn.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨ep q hq, hqd.trans hdK, Kpos.ne'⟩
      rw [hKn, Nat.primeFactors_prod Pprime, hP] at hmem
      exact (mem_sdiff.mp hmem).2 hq
    have hap := ap d d0 dle dE
    rw [card_filter_eq] at hap
    have hapR : ((Nat.primesLE x).card : ℝ) ≤ A' * d.totient *
        (((range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p - 1)).card : ℝ) := by
      exact_mod_cast hap
    have tot : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have pxR : (x : ℝ) ≤ 2 * (Nat.primesLE x).card * h := by exact_mod_cast px
    have lxh : Real.log (x : ℝ) = h * Real.log 2 := by
      rw [hx]; push_cast; rw [Real.log_pow]
    exact apBound A'0 K0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) tot hapR pxR lxh


theorem main : H1 → H2 → OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1.H1 :=
  fun h1 h2 => mainA h1 h2

end OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1
