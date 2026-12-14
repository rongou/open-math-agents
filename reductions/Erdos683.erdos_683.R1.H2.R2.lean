import OMAReductions.R_Erdos683_erdos_683_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Exact smooth - gap criterion for the binomial prime - factor bound

The block viewpoint is classical. For a discussion of its power - saving form see
https://www.erdosproblemaday.com/report/683 (section 2) and Erdős problem 961.
Here both directions use only integer powers and the actual definition of
`Erdos961Prop`. No prime - factor or smooth - gap conjecture is invoked.

For width k, write x = n - k + 1. The last threshold strictly below both
alternatives is min (x - 1) (nthRoot m (k ^ (m + 1) - 1)). A prime exceeding that
threshold survives cancellation of k! and witnesses the desired alternative.
Small widths can use any prime greater than k, by increasing the common exponent.
-/

namespace E683Factors

private theorem dvd_descFactorial_iff {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime) :
    p ∣ n.descFactorial k ↔ ∃ t, n - k + 1 ≤ t ∧ t ≤ n ∧ p ∣ t := by
  induction k with
  | zero =>
      simp only [Nat.descFactorial_zero, Nat.sub_zero]
      constructor
      · intro h
        exact (hp.not_dvd_one h).elim
      · rintro ⟨t, hlo, hhi, _⟩
        omega
  | succ k ih =>
      rw [Nat.descFactorial_succ, hp.dvd_mul, ih (by omega)]
      constructor
      · rintro (h | ⟨t, hlo, hhi, ht⟩)
        · exact ⟨n - k, by omega, by omega, h⟩
        · exact ⟨t, by omega, hhi, ht⟩
      · rintro ⟨t, hlo, hhi, ht⟩
        by_cases heq : t = n - k
        · exact Or.inl (heq ▸ ht)
        · exact Or.inr ⟨t, by omega, hhi, ht⟩

theorem dvd_choose_interval {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime)
    (hdvd : p ∣ n.choose k) : ∃ t, n - k + 1 ≤ t ∧ t ≤ n ∧ p ∣ t := by
  apply (dvd_descFactorial_iff hkn hp).mp
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right hdvd _

theorem large_dvd_choose_iff {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime) (hkp : k < p) :
    p ∣ n.choose k ↔ ∃ t, n - k + 1 ≤ t ∧ t ≤ n ∧ p ∣ t := by
  rw [← dvd_descFactorial_iff hkn hp, Nat.descFactorial_eq_factorial_mul_choose, hp.dvd_mul]
  simp [hp.dvd_factorial, Nat.not_le.mpr hkp]

end E683Factors

namespace E683Gap

private abbrev top (m n k : ℕ) := ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
    (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

lemma not_smooth_iff {i y : ℕ} (hi : 0 < i) :
    i ∉ Nat.smoothNumbers (y + 1) ↔ ∃ p, Nat.Prime p ∧ p ∣ i ∧ y < p := by
  rw [Nat.mem_smoothNumbers]
  constructor
  · intro h
    push Not at h
    obtain ⟨p, hp, hpy⟩ := h (by omega)
    obtain ⟨pr, dv⟩ := (Nat.mem_primeFactorsList (by omega : i ≠ 0)).mp hp
    exact ⟨p, pr, dv, by omega⟩
  · rintro ⟨p, pr, dv, hpy⟩ ⟨_, h⟩
    have := h p ((Nat.mem_primeFactorsList (by omega : i ≠ 0)).mpr ⟨pr, dv⟩)
    omega

/-- A fixed exponent gives the sharp integral test length at every smoothness threshold. -/
lemma gap_of_bound {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ n k, 2 ≤ k → 2 * k ≤ n → top m n k) (y : ℕ) (hy : 2 ≤ y) :
    Erdos961.Erdos961Prop y (Nat.nthRoot (m + 1) (y ^ m) + 1) := by
  let k := Nat.nthRoot (m + 1) (y ^ m) + 1
  have pos : 0 < y ^ m := by positivity
  have hle : 1 ≤ Nat.nthRoot (m + 1) (y ^ m) :=
    (Nat.le_nthRoot_iff (by omega)).2 (by simpa using (show 1 ≤ y ^ m by omega))
  have hpow : y ^ m < y ^ (m + 1) := by
    rw [pow_succ]; nlinarith
  have hky : k ≤ y := (Nat.nthRoot_lt_iff (by omega)).2 hpow
  have limit : y ^ m < k ^ (m + 1) := Nat.lt_pow_nthRoot_add_one (by omega) _
  intro x hx
  let n := x + k - 1
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hn : 2 * k ≤ n := by dsimp [n]; omega
  have base : n - k + 1 = x := by dsimp [n]; omega
  obtain ⟨p, hp, hpc, adv⟩ := h n k hk hn
  have hpy : y < p := by
    rcases adv with L|R
    · omega
    · by_contra! bad
      exact (not_lt_of_ge (Nat.pow_le_pow_left bad m)) (lt_of_lt_of_le limit R)
  obtain ⟨t, lo, hi, dv⟩ := (E683Factors.large_dvd_choose_iff (by omega) hp (by omega)).1 hpc
  exact ⟨t, ⟨by omega, by dsimp [n] at hi; omega⟩,(not_smooth_iff (by omega)).2 ⟨p, hp, dv, hpy⟩⟩

lemma of_gap {m k n : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (gap : ∀ y≥k, Erdos961.Erdos961Prop y (Nat.nthRoot (m + 1) (y ^ m) + 1)) : top m n k := by
  let x := n - k + 1
  let b := Nat.nthRoot m (k ^ (m + 1) - 1)
  let y := min (x - 1) b
  have pos : 0 < k ^ m := by positivity
  have grow : k ^ m < k ^ (m + 1) := by rw [pow_succ]; nlinarith
  have kb : k ≤ b := (Nat.le_nthRoot_iff (by omega)).2 (by omega)
  have ky : k ≤ y := le_min (by dsimp [x]; omega) kb
  have yx : y < x := by have := min_le_left (x - 1) b; dsimp [y, x] at *; omega
  have yp : y ^ m < k ^ (m + 1) := by
    have yy : y ≤ b := min_le_right _ _
    have z := (Nat.le_nthRoot_iff (by omega : m ≠ 0)).1 yy
    omega
  have len : Nat.nthRoot (m + 1) (y ^ m) < k := (Nat.nthRoot_lt_iff (by omega)).2 yp
  obtain ⟨t, ⟨lt, rt⟩, bad⟩ := gap y ky x (by omega)
  obtain ⟨p, hp, dv, py⟩ := (not_smooth_iff (by omega : 0 < t)).1 bad
  have hi : t ≤ n := by dsimp [x] at rt; omega
  refine ⟨p, hp,(E683Factors.large_dvd_choose_iff (by omega) hp (by omega)).2 ⟨t, lt, hi, dv⟩, ?_⟩
  by_cases xp : x ≤ p
  · exact Or.inl xp
  · right
    have bp : b < p := by dsimp [y] at py; omega
    have pp := (Nat.nthRoot_lt_iff (by omega : m ≠ 0)).1 bp
    omega

lemma raise_exponent {m M k p : ℕ} (h : k ^ (m + 1) ≤ p ^ m) (hkp : k ≤ p) (hm : m ≤ M) :
    k ^ (M + 1) ≤ p ^ M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show m + d + 1 = (m + 1) + d by omega, pow_add k (m + 1) d, pow_add p m d]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hkp d)

lemma absorb {k p M : ℕ} (hk : 2 ≤ k) (hkp : k < p) (hM : k * k ≤ M) :
    k ^ (M + 1) ≤ p ^ M := by
  have b := pow_add_mul_le_add_pow (a:=k) (b:=1) (by omega) (by omega) M
  have hpos : 0 < M := by nlinarith
  obtain ⟨j, hj⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
  have pp := Nat.pow_le_pow_left (show k + 1 ≤ p by omega) M
  apply le_trans _ pp
  apply le_trans _ b
  rw [hj, Nat.add_sub_cancel]
  simp only [pow_succ, mul_one, Nat.cast_id]
  rw [hj] at hM
  calc k ^ j * k * k = (k * k) * k ^ j := by ring
       _ ≤ (j + 1) * k ^ j := Nat.mul_le_mul_right _ hM
       _ ≤ _ := Nat.le_add_left _ _
end E683Gap
namespace OMA.R_Erdos683_erdos_683_R1_H2_R2

/-- The finite range of widths still covers arbitrary upper endpoints. -/
def H1 : Prop := ∀ n k : ℕ, 2 ≤ k → k ≤ 100 → 2 * k ≤ n →
  ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ k < p

/-- Power - saving smooth gaps, with the exact integral length at threshold y. -/
def H2 : Prop := ∃ m : ℕ, 1 ≤ m ∧ ∀ y : ℕ, 101 ≤ y →
  Erdos961.Erdos961Prop y (Nat.nthRoot (m + 1) (y ^ m) + 1)

theorem main : H1 → H2 → OMA.R_Erdos683_erdos_683_R1.H2 := by
  rintro finite ⟨m, hm, gap⟩
  let M := max m 10000
  refine ⟨M, by dsimp [M]; omega, ?_⟩
  intro n k hk hn
  by_cases small : k ≤ 100
  · obtain ⟨p, hp, dv, big⟩ := finite n k hk small hn
    refine ⟨p, hp, dv, Or.inr (E683Gap.absorb hk big ?_)⟩
    have h := Nat.mul_le_mul small small
    dsimp [M]; omega
  · obtain ⟨p, hp, dv, h|h⟩ := E683Gap.of_gap hm hk hn (fun y hy => gap y (by omega))
    · exact ⟨p, hp, dv, Or.inl h⟩
    · have grow : k ^ m < k ^ (m + 1) := by
        have pos : 0 < k ^ m := by positivity
        rw [pow_succ]; nlinarith
      have kp : k ≤ p := by
        by_contra! lt
        have := Nat.pow_le_pow_left lt.le m
        omega
      exact ⟨p, hp, dv, Or.inr (E683Gap.raise_exponent h kp (le_max_left ..))⟩

/-- Both new hypotheses are necessary. In H2 the original exponent itself works. -/
theorem necessary (parent : OMA.R_Erdos683_erdos_683_R1.H2) : H1 ∧ H2 := by
  obtain ⟨m, hm, h⟩ := parent
  constructor
  · intro n k hk _ hn
    obtain ⟨p, hp, dv, hx|hpow⟩ := h n k hk hn
    · exact ⟨p, hp, dv, by omega⟩
    · refine ⟨p, hp, dv, ?_⟩
      by_contra! le
      have := Nat.pow_le_pow_left le m
      have pos : 0 < k ^ m := by positivity
      rw [pow_succ] at hpow
      nlinarith
  · exact ⟨m, hm, fun y hy => E683Gap.gap_of_bound hm h y (by omega)⟩

end OMA.R_Erdos683_erdos_683_R1_H2_R2
