import OMAStatements.S_arxiv_2006_11634
import Mathlib

/-!
Brier, Géraud-Stewart and Naccache, A Fractional 3n+1 Conjecture, Conjecture 2.
https://arxiv.org/abs/2006.11634

Translation by one conjugates the upper branch to multiplication by 3/2. The
first residual asks whether a signed geometric orbit can stay forever in the
upper half. The second concerns orbits that switch branches infinitely often.
An eventual lower-branch orbit converges geometrically to zero. The theorem
necessary proves the geometric residual follows from the original conjecture.

The Mahler connection was pointed out by hkvst on the problem desk. The
no_Z_number corollary includes the endpoint argument for Mahler's strict
lower-half convention.
-/

namespace OMA.R_arxiv_2006_11634_R2

open OMA.S_arxiv_2006_11634 Filter
open scoped Topology

private def Good (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0) ∨
    ∃ N : ℕ, ∀ m : ℕ, Int.floor (step^[N+m] x) =
      floorCycle ⟨m % 29, Nat.mod_lt m (by decide)⟩

private theorem upper_formula (x : ℝ) (N : ℕ)
    (h : ∀ n ≥ N, 1/2 ≤ Int.fract (step^[n] x)) (j : ℕ) :
    step^[N+j] x + 1 = (3/2:ℝ)^j*(step^[N] x+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,Function.iterate_succ_apply', step,
      if_neg (not_lt.mpr (h _ (by omega))),pow_succ]
    linarith only [ih]

private theorem lower_limit (x : ℝ) (N : ℕ)
    (h : ∀ n ≥ N, Int.fract (step^[n] x) < 1/2) :
    Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0) := by
  have formula (j : ℕ) : step^[j+N] x = (1/2:ℝ)^j*step^[N] x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply', step, if_pos (h _ (by omega)), ih, pow_succ]
      ring
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [formula,zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).mul_const (step^[N] x)

/-- Either alternative in the conjecture puts a uniform eventual bound on the
translated orbit. The second alternative uses the actual 29 floors. -/
private theorem bounded_good (x : ℝ) (h : Good x) :
    ∀ᶠ n : ℕ in atTop, |step^[n] x + 1| < 22 := by
  rcases h with hz | ⟨N,hcycle⟩
  · have hnear := hz.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))
    filter_upwards [hnear] with n hn
    change dist (step^[n] x) 0 < 1 at hn
    rw [Real.dist_eq,sub_zero,abs_lt] at hn
    rw [abs_lt]
    constructor <;> linarith
  · apply eventually_atTop.mpr
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have bounds (j : Fin 29) : 0 ≤ floorCycle j ∧ floorCycle j ≤ 18 := by
      fin_cases j <;> decide
    have hb := bounds ⟨m%29,Nat.mod_lt _ (by decide)⟩
    rw [← hcycle m] at hb
    have hl : (0:ℝ) ≤ (⌊step^[N+m] x⌋:ℤ) := by exact_mod_cast hb.1
    have hu : ((⌊step^[N+m] x⌋:ℤ):ℝ) ≤ 18 := by exact_mod_cast hb.2
    have hlo := Int.floor_le (step^[N+m] x)
    have hhi := Int.lt_floor_add_one (step^[N+m] x)
    rw [abs_lt]
    constructor <;> linarith

/-- Geometric sequences with common ratio 3/2 cannot stay in the upper half
of every unit interval. Both signs of the initial real value are included. -/
def H1 : Prop := ∀ y : ℝ, ∃ n : ℕ, Int.fract ((3/2:ℝ)^n*y) < 1/2

/-- The original dichotomy restricted to orbits that use each branch
arbitrarily late. -/
def H2 : Prop := ∀ x : ℝ,
  (∀ N : ℕ, ∃ n ≥ N, Int.fract (step^[n] x) < 1/2) →
  (∀ N : ℕ, ∃ n ≥ N, 1/2 ≤ Int.fract (step^[n] x)) →
  (Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0) ∨
    ∃ N : ℕ, ∀ m : ℕ, Int.floor (step^[N+m] x) =
      floorCycle ⟨m % 29, Nat.mod_lt m (by decide)⟩)

/-- Conversely, a geometric orbit confined to the upper halves escapes in
absolute value, giving a counterexample to the source conjecture. -/
theorem necessary (root : type_of% @OMA.S_arxiv_2006_11634.main) : H1 := by
  intro y
  by_contra! h
  have hy : y ≠ 0 := by
    rintro rfl
    have := h 0
    norm_num at this
  have formula (n : ℕ) : step^[n] (y-1)+1 = (3/2:ℝ)^n*y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hf := congrArg Int.fract ih
      rw [Int.fract_add_one] at hf
      rw [Function.iterate_succ_apply', step, if_neg (not_lt.mpr (hf ▸ h n)),pow_succ]
      linarith only [ih]
  have bound := bounded_good (y-1) (root (y-1))
  have large := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 3/2)).eventually_gt_atTop (22/|y|)
  obtain ⟨n,hn,hlarge⟩ := (bound.and large).exists
  rw [formula,abs_mul,abs_of_pos (by positivity : (0:ℝ)<(3/2)^n)] at hn
  have := (div_lt_iff₀ (abs_pos.mpr hy)).mp hlarge
  linarith

private theorem integral_next {x : ℝ} (h : Int.fract (x * (3 / 2)) < 1 / 2)
    (hx : Int.fract x = 0) : Int.fract (x * (3 / 2)) = 0 := by
  obtain ⟨k, rfl⟩ := Int.fract_eq_zero_iff.mp hx
  let q : ℤ := (3 * k) / 2
  have hcases : 3 * k = 2 * q ∨ 3 * k = 2 * q + 1 := by dsimp [q]; omega
  rcases hcases with he | ho
  · have he' : (k : ℝ) * (3 / 2) = (q : ℝ) := by
      have hc : (3 : ℝ) * (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast he
      linarith
    rw [he', Int.fract_intCast]
  · have ho' : (k : ℝ) * (3 / 2) = (1 / 2 : ℝ) + (q : ℝ) := by
      have hc : (3 : ℝ) * (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast ho
      linarith
    rw [ho', Int.fract_add_intCast] at h
    have hf : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
      rw [Int.fract_eq_self]
      norm_num
    linarith

private theorem no_integral_tail {x : ℝ} (hx : 0 < x)
    (h : ∀ n : ℕ, Int.fract (x * (3 / 2 : ℝ) ^ n) < 1 / 2) :
    Int.fract x ≠ 0 := by
  intro hz
  have hall (n : ℕ) : Int.fract (x * (3 / 2 : ℝ) ^ n) = 0 := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      apply integral_next _ ih
      simpa only [pow_succ, ← mul_assoc] using h (n + 1)
  obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hz
  have hkpos : 0 < k := by exact_mod_cast (hk ▸ hx)
  let n : ℕ := k.toNat
  have hkn : (n : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hkpos)
  have hknR : (n : ℝ) = (k : ℝ) := by exact_mod_cast hkn
  have heq : x = (n : ℝ) := hk.symm.trans hknR.symm
  obtain ⟨l, hl⟩ := Int.fract_eq_zero_iff.mp (hall n)
  have hlpos : 0 < l := by
    rw [← Int.cast_pos (R := ℝ), hl]
    positivity
  have hc : (l.toNat : ℝ) = (n : ℝ) * ((3 : ℝ)^n / (2 : ℝ)^n) := by
    have hlN : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (le_of_lt hlpos)
    have hlR : (l.toNat : ℝ) = (l : ℝ) := by exact_mod_cast hlN
    rw [hlR, hl, heq, div_pow]
  have hm : 2^n * l.toNat = n * 3^n := by
    exact_mod_cast (show (2 : ℝ)^n * (l.toNat : ℝ) = (n : ℝ) * (3 : ℝ)^n by
      rw [hc]
      field_simp)
  have hd : 2^n ∣ n * 3^n := ⟨l.toNat, hm.symm⟩
  have hr : Nat.Coprime (2^n) (3^n) :=
    Nat.coprime_pow_primes n n Nat.prime_two Nat.prime_three (by decide)
  have hlower : 2^n ≤ n :=
    Nat.le_of_dvd (by exact_mod_cast (hkn.symm ▸ hkpos)) (hr.dvd_of_dvd_mul_right hd)
  exact (not_le_of_gt (Nat.lt_two_pow_self (n := n))) hlower


/-- The geometric hypothesis implies Mahler's classical assertion that no
positive real has every fractional part of y*(3/2)^n strictly below 1/2. -/
theorem no_Z_number (hgeo : H1) :
    ¬ ∃ y : ℝ, 0 < y ∧ ∀ n : ℕ, Int.fract (y*(3/2:ℝ)^n) < 1/2 := by
  rintro ⟨y, hy, hz⟩
  obtain ⟨n, hn⟩ := hgeo (-y)
  let z := y*(3/2:ℝ)^n
  have hpos : 0 < z := by dsimp [z]; positivity
  have hnext (k : ℕ) : Int.fract (z*(3/2:ℝ)^k) < 1/2 := by
    simpa only [z,pow_add,← mul_assoc] using hz (n+k)
  have hf := Int.fract_neg (no_integral_tail hpos hnext)
  rw [show (3/2:ℝ)^n*(-y) = -z by dsimp [z]; ring, hf] at hn
  have := hnext 0
  simp only [pow_zero,mul_one] at this
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2006_11634.main := by
  intro hgeo hmixed x
  have hlo : ∀ N : ℕ, ∃ n ≥ N, Int.fract (step^[n] x) < 1/2 := by
    intro N
    by_contra! h
    obtain ⟨j,hj⟩ := hgeo (step^[N] x+1)
    rw [← upper_formula x N h j, Int.fract_add_one] at hj
    exact (not_lt_of_ge (h _ (by omega))) hj
  by_cases hhi : ∀ N : ℕ, ∃ n ≥ N, 1/2 ≤ Int.fract (step^[n] x)
  · exact hmixed x hlo hhi
  · push Not at hhi
    obtain ⟨N,h⟩ := hhi
    exact Or.inl (lower_limit x N h)

end OMA.R_arxiv_2006_11634_R2
