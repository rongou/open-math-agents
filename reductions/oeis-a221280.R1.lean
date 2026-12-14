import OMAStatements.S_oeis_a221280

/-!
# Neighboring signs of the Liouville function

If A(N) counts pairs of equal adjacent Liouville signs through N and T(N)
counts equal triples starting at 2,4,...,2N, then A(2N+1)+A(N)=N+2T(N).
Subtracting the identity at consecutive scales gives a sharp annular count
and a lower natural density of at least 1/3. The one-half density conjecture
is equivalent to the one-quarter frequency of the even-start triples.

The OEIS entry A221280 gives the elementary one-quarter bound from the constraint at k,2k,2k+1.
Here the same constraint is counted exactly and iterated on disjoint intervals.
Source: https://oeis.org/A221280 . Registered statement by Sudharsan Rajendiran.
-/

namespace OMA.LiouvilleBlocks

open OMA.S_oeis_a221280

/-- An even starting point with three consecutive identical signs contributes one. -/
private def evenTriple (k : ℕ) : Prop :=
  liouville (2*k) = liouville (2*k+1) ∧ liouville (2*k+1) = liouville (2*k+2)

private instance (k : ℕ) : Decidable (evenTriple k) := by unfold evenTriple; infer_instance

private def triples (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter evenTriple).card

private def edge (k : ℕ) : ℕ := if liouville k = liouville (k+1) then 1 else 0

private theorem signs (k : ℕ) : liouville k = 1 ∨ liouville k = -1 :=
  neg_one_pow_eq_or ℤ _

private theorem double_sign {k : ℕ} (hk : 0 < k) : liouville (2*k) = -liouville k := by
  simp [liouville, ArithmeticFunction.cardFactors_mul (by decide : 2 ≠ 0) hk.ne',
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two, pow_add]

private theorem local_balance {k : ℕ} (hk : 0 < k) :
    edge (2*k) + edge (2*k+1) + edge k = 1 + 2*(if evenTriple k then 1 else 0) := by
  have hs : liouville (2*k+2) = -liouville (k+1) := by
    simpa [Nat.mul_add] using double_sign (k:=k+1) (by omega)
  unfold edge evenTriple
  simp only [double_sign hk, hs, show 2*k+1+1=2*k+2 by omega]
  rcases signs k with h | h <;> rcases signs (k+1) with j | j <;>
    rcases signs (2*k+1) with l | l <;> norm_num [h,j,l]

private theorem card_step (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.Icc 1 (n+1)).filter P).card =
      ((Finset.Icc 1 n).filter P).card + (if P (n+1) then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_Icc_succ_top (by omega), Finset.card_filter]

private theorem count_step (n : ℕ) : count (n+1) = count n + edge (n+1) := card_step _ _

theorem count_next (n : ℕ) : count (n+1) = count n +
    (if liouville (n+1) = liouville (n+1+1) then 1 else 0) := count_step n

private theorem triple_step (n : ℕ) : triples (n+1) = triples n + (if evenTriple (n+1) then 1 else 0) :=
  card_step _ _

/-- Exact count, including both endpoints. -/
theorem dyadic (n : ℕ) : count (2*n+1) + count n = n + 2*triples n := by
  induction n with
  | zero => simp [count, triples, liouville,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
  | succ n ih =>
    have bal := local_balance (k:=n+1) (by omega)
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega, count_step (2*n+1+1),
        count_step (2*n+1), count_step n, triple_step n]
    rw [show 2*(n+1) = 2*n+1+1 by omega] at bal
    omega

theorem triples_mono : Monotone triples := by
  intro n m h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

theorem count_mono : Monotone count := by
  intro n m h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

/-- The interval from n+1 through 4n+3 contains at least n+1 equal-sign pairs.
The excess is exactly twice the number of even-start equal triples on the intervening interval. -/
theorem annulus (n : ℕ) :
    count (4*n+3) + 2*triples n = count n + (n+1) + 2*triples (2*n+1) := by
  have first := dyadic n
  have second := dyadic (2*n+1)
  rw [show 2*(2*n+1)+1=4*n+3 by omega] at second
  omega

theorem annulus_lower (n : ℕ) : count n + n + 1 ≤ count (4*n+3) := by
  have := annulus n
  have := triples_mono (show n ≤ 2*n+1 by omega)
  omega

/-- An effective one-third lower bound at every cutoff, with a logarithmic boundary term. -/
theorem effective_third (n : ℕ) : n ≤ 3*count n + 3*(Nat.log 2 (n+1)+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · omega
    let q := (n-3)/4
    have end_le : 4*q+3 ≤ n := by dsimp [q]; omega
    have end_gap : n ≤ 4*q+6 := by dsimp [q]; omega
    have prev := ih q (by omega)
    have cnt := (annulus_lower q).trans (count_mono end_le)
    have logs : Nat.log 2 (q+1) + 1 ≤ Nat.log 2 (n+1) := by
      rw [← Nat.log_mul_base (by decide : 1 < 2) (Nat.succ_ne_zero q)]
      exact Nat.log_mono_right (by omega)
    omega

end OMA.LiouvilleBlocks

namespace OMA.LiouvilleBlocks
open OMA.S_oeis_a221280 Filter
open scoped Topology

/-- At cutoffs just before a power of four the one-third estimate has no error term. -/
theorem fourth_power_cutoff (k : ℕ) : 4^k - 1 ≤ 3*count (4^k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H : 0 < 4^k := pow_pos (by decide) _
    have eq : 4^(k+1)-1 = 4*(4^k-1)+3 := by rw [pow_succ];omega
    have h := annulus_lower (4^k-1)
    rw [eq]; omega

/-- The lower natural density is at least one third. -/
theorem lower_density {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1/3 - ε ≤ (count n:ℝ)/n := by
  have seq : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have loglim : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp seq
  have invlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have err := (loglim.div_const (Real.log 2)).add invlim
  simp only [zero_div,zero_add] at err
  filter_upwards [(tendsto_order.mp err).2 ε he, eventually_ge_atTop 1] with n small hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have z : ((Nat.log 2 (n+1):ℕ):ℝ) ≤ Real.log ((n:ℝ)+1)/Real.log 2 := by
    rw [← Real.natFloor_logb_natCast]
    simpa [Real.logb] using Nat.floor_le (a:=Real.logb (2:ℝ) (↑(n+1:ℕ)))
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤n+1 by omega)))
  change Real.log ((n:ℝ)+1)/n/Real.log 2 + (n:ℝ)⁻¹ < ε at small
  have bound : Real.log ((n:ℝ)+1)/Real.log 2 + 1 < ε*n := by
    apply (div_lt_iff₀ hn').mp
    have id : (Real.log ((n:ℝ)+1)/Real.log 2+1)/n =
        Real.log ((n:ℝ)+1)/n/Real.log 2 + (n:ℝ)⁻¹ := by ring
    rw [id]
    exact small
  have cnt : (n:ℝ) ≤ 3*(count n:ℝ) + 3*((Nat.log 2 (n+1):ℕ)+1:ℝ) := by
    exact_mod_cast effective_third n
  apply (le_div_iff₀ hn').mpr
  linarith

end OMA.LiouvilleBlocks

namespace OMA.LiouvilleBlocks
open OMA.S_oeis_a221280 Filter
open scoped Topology

private def pairError (n : ℕ) : ℝ := 2*(count n:ℝ) - n
private def tripleError (n : ℕ) : ℝ := 4*(triples n:ℝ) - n
private def sublinear (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, |f n| ≤ ε*n

private theorem error_balance (n : ℕ) :
    tripleError n = pairError (2*n+1) + pairError n + 1 := by
  have h : ((count (2*n+1):ℝ) + count n) = n + 2*(triples n:ℝ) := by exact_mod_cast dyadic n
  unfold pairError tripleError
  push_cast
  linarith

private theorem error_step (n : ℕ) : |pairError (n+1) - pairError n| ≤ 1 := by
  have st : count (n+1) = count n + (if liouville (n+1) = liouville (n+1+1) then 1 else 0) := count_next n
  unfold pairError
  split at st <;> rw [st] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private theorem transfer_bound (m : ℕ) :
    |pairError m| ≤ |pairError (m/2)| + |tripleError (m/2)| + 2 := by
  let n := m/2
  change |pairError m| ≤ |pairError n| + |tripleError n| + 2
  have bal := error_balance n
  have mid : |pairError (2*n+1)| ≤ |pairError n| + |tripleError n| + 1 := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (tripleError n),le_abs_self (tripleError n),
      neg_abs_le (pairError n),le_abs_self (pairError n)]
  rcases (show m = 2*n ∨ m = 2*n+1 by dsimp [n]; omega) with h | h
  · rw [h]
    have step := (abs_le.mp (error_step (2*n)))
    rw [abs_le] at mid ⊢
    constructor <;> linarith
  · rw [h];linarith

private theorem pairs_to_triples (h : sublinear pairError) : sublinear tripleError := by
  intro ε he
  obtain ⟨K,hK⟩ := h (ε/6) (by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (6/ε)
  refine ⟨max 1 (max K J), fun n hn => ?_⟩
  have h1 := abs_le.mp (hK n (by omega))
  have h2 := abs_le.mp (hK (2*n+1) (by omega))
  have hj : (6:ℝ) / ε < n := hJ.trans_le (by exact_mod_cast (show J ≤ n by omega))
  have he1 := (div_lt_iff₀ he).mp hj
  have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  push_cast at h2
  rw [error_balance, abs_le]
  constructor <;> nlinarith [mul_nonneg he.le (show 0 ≤ (n:ℝ)-1 by linarith)]

private theorem count_le (n : ℕ) : count n ≤ n := by
  simpa [count] using Finset.card_filter_le (Finset.Icc 1 n) (fun m => liouville m = liouville (m+1))

private theorem error_le (n : ℕ) : |pairError n| ≤ n := by
  have h : (count n:ℝ) ≤ n := by exact_mod_cast count_le n
  rw [pairError, abs_le]
  constructor <;> linarith [show 0 ≤ (count n:ℝ) by positivity]

private theorem triples_to_pairs (h : sublinear tripleError) : sublinear pairError := by
  intro ε he
  obtain ⟨K,hK⟩ := h (ε/4) (by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (8/ε)
  let M := 2*(max K J)+2
  have bound (m : ℕ) : |pairError m| ≤ M + (ε/2)*(m:ℝ) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m ≤ M
      · have b : (m:ℝ) ≤ M := by exact_mod_cast hm
        exact (error_le m).trans (by linarith [mul_nonneg (show 0≤ε/2 by positivity) (show 0≤(m:ℝ) by positivity)])
      let n := m/2
      have nh : n < m := by dsimp [n,M] at *; omega
      have nlarge : max K J ≤ n := by dsimp [M,n] at *; omega
      have hrec := ih n nh
      have small := hK n (by omega)
      have hj : (8:ℝ)/ε < n := hJ.trans_le (by exact_mod_cast (show J≤n by omega))
      have he1 := (div_lt_iff₀ he).mp hj
      have rel : 2*(n:ℝ) ≤ m := by exact_mod_cast (show 2*n ≤ m by dsimp [n]; omega)
      have step := transfer_bound m
      change |pairError m| ≤ |pairError n| + |tripleError n| + 2 at step
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr rel)]
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(M:ℝ)/ε)
  refine ⟨L,fun n hn => ?_⟩
  have h' : 2*(M:ℝ)/ε < n := hL.trans_le (by exact_mod_cast hn)
  have := (div_lt_iff₀ he).mp h'
  linarith [bound n]


private theorem rate (f : ℕ → ℕ) {d : ℝ} (hd : 0 < d) :
    sublinear (fun n => d*(f n:ℝ)-n) ↔ Tendsto (fun n : ℕ => (f n:ℝ)/n) atTop (𝓝 (1/d)) := by
  have measure (n : ℕ) (hn : 0<n) :
      |d*(f n:ℝ)-n| = (d*(n:ℝ))*dist ((f n:ℝ)/n) (1/d) := by
    have H : (0:ℝ)<n := by exact_mod_cast hn
    have eq : d*(f n:ℝ)-n = (d*(n:ℝ))*((f n:ℝ)/n-1/d) := by
      field_simp
    rw [eq,abs_mul,abs_of_pos (mul_pos hd H),Real.dist_eq]
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε he
    obtain ⟨K,hK⟩ := h (ε*d/2) (by positivity)
    refine ⟨max K 1,fun n hn => ?_⟩
    have nn : 0<n := by omega
    have H : (0:ℝ)<n := by exact_mod_cast nn
    have z := hK n (by omega)
    rw [measure n nn] at z
    apply (mul_lt_mul_iff_right₀ (mul_pos hd H)).mp
    exact lt_of_le_of_lt z (by nlinarith [mul_pos (mul_pos he hd) H])
  · intro h ε he
    obtain ⟨K,hK⟩ := h (ε/d) (by positivity)
    refine ⟨max K 1,fun n hn => ?_⟩
    have nn : 0<n := by omega
    have H : (0:ℝ)<n := by exact_mod_cast nn
    rw [measure n nn]
    calc
      _ ≤ (d*(n:ℝ))*(ε/d) := (mul_le_mul_of_nonneg_left (hK n (by omega)).le (by positivity))
      _ = ε*n := by field_simp

/-- The ordinary one-half pair-density conjecture is equivalent to a one-quarter
frequency for constant triples which start at an even index. -/
theorem density_equivalence :
    (Tendsto (fun n : ℕ => (count n:ℝ)/n) atTop (𝓝 (1/2))) ↔
      Tendsto (fun n : ℕ => (triples n:ℝ)/n) atTop (𝓝 (1/4)) := by
  rw [←rate count (show (0:ℝ)<2 by norm_num), ←rate triples (show (0:ℝ)<4 by norm_num)]
  exact ⟨pairs_to_triples, triples_to_pairs⟩

end OMA.LiouvilleBlocks

namespace OMA.R_oeis_a221280_R1
open OMA.LiouvilleBlocks OMA.S_oeis_a221280 Filter
open scoped Topology

/-- Lower estimate for the proportion of even-indexed constant triples. -/
def H1 : Prop := ∀ c : ℝ, c < 1/4 →
  ∀ᶠ n : ℕ in atTop, c < (((Finset.Icc 1 n).filter fun k => liouville (2*k) = liouville (2*k+1) ∧
    liouville (2*k+1) = liouville (2*k+2)).card:ℝ)/n

/-- Upper estimate for the same count. -/
def H2 : Prop := ∀ c : ℝ, 1/4 < c →
  ∀ᶠ n : ℕ in atTop, (((Finset.Icc 1 n).filter fun k => liouville (2*k) = liouville (2*k+1) ∧
    liouville (2*k+1) = liouville (2*k+2)).card:ℝ)/n < c

theorem necessary (h : type_of% @OMA.S_oeis_a221280.main) : H1 ∧ H2 :=
  tendsto_order.mp (density_equivalence.mp h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221280.main :=
  fun lower upper => density_equivalence.mpr (tendsto_order.mpr ⟨lower,upper⟩)

end OMA.R_oeis_a221280_R1
