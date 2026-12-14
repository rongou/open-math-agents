import OMAReductions.R_oeis_a225128_R1

-- Parent proof proofs/oeis-a225128.lean by @Mapika reused below (OMA.solution renamed OMA.reusedParent).
/-! A full proof of the registered reciprocal coefficient limit for the primes congruent to 3 modulo 4. The arithmetic estimate uses finite real character sums and the ordinary Chebyshev bound. The analytic estimate certifies a finite multiplier, divides out the negative real zero and controls the inverse by absolute sums of coefficients. -/
/-!
Clark Kimberling proposed the limits in 2013. Robert Leshner already excluded
the quoted decimals for the reduced integer numerators (#55273). This file
proves the registered limit for the rational inverse coefficients.
Flajolet's Backhouse calculation and Sarvesh Kapre's inverse-nonprime and
Thue–Morse proofs (#75158, #48306) are related dominant-root calculations.
The explicit prime estimates of Bennett, Martin, O'Bryant and Rechnitzer
already imply the needed arithmetic bound. Here it is derived inside Lean.
The factorial bounds also appear in Steven Enamakel and Medulla's Erdős 238
proof (#2570). The original statements and their authors are in the registration.
-/


/-! Enumerating the zero-based prime prefix -/

namespace PrimeReciprocal
theorem enumeration_prefix (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    (List.range (Nat.count p N)).map (Nat.nth p) = (List.range N).filter (fun n => decide (p n)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,List.range_succ (n:=n), List.filter_append]
    by_cases h : p n
    · simp [h,List.range_succ,ih,Nat.nth_count h]
    · simp [h,ih]

def primeTest (q n : ℕ) : Bool := decide (n%q=q-1) && decide n.Prime

theorem prefix_get (q N : ℕ) (seq : ℕ → ℕ) (seq_eq : seq = Nat.nth (fun n => n.Prime ∧ n%q=q-1))
    (xs : List ℕ) (data_eq : (List.range N).filter (primeTest q) = xs)
    {i : ℕ} (hi : i < xs.length) : seq i = xs[i] := by
  let p := fun n : ℕ => n.Prime ∧ n%q=q-1
  have alg : (fun n => decide (p n)) = primeTest q := by
    funext n
    simp [primeTest,p,Bool.and_comm]
  have e := enumeration_prefix p N
  rw [alg,data_eq] at e
  obtain h : i < (List.range (Nat.count p N)).length := by simpa [←e] using hi
  have v := List.getElem_of_eq e (i:=i) (by simpa using h)
  simpa [seq_eq,p] using v
end PrimeReciprocal
/-! Correctness of finite trial division -/
namespace PrimeReciprocal

def trial (n : ℕ) : Bool := decide (1 < n) && (List.range 27).all
  (fun i => decide (n = 2 * i + 3) || decide (n % (2 * i + 3) ≠ 0))

theorem trial_iff {n : ℕ} (hodd : n % 2 = 1) (hn : n < 3025) : trial n = true ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h, hall⟩
    by_contra hnot
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hne2 : n.minFac ≠ 2 := by
      intro e; have := Nat.minFac_dvd n; rw [e] at this; omega
    have hodd_m : n.minFac % 2 = 1 := by
      rcases hmin.eq_two_or_odd with h2 | ho
      · exact absurd h2 hne2
      · exact ho
    have low : 3 ≤ n.minFac := by have := hmin.two_le; omega
    have hi : n.minFac < 57 := by nlinarith [sq_nonneg ((n.minFac : ℤ) - 55)]
    have s := hall ((n.minFac - 3) / 2) (by omega)
    rw [show 2 * ((n.minFac - 3) / 2) + 3 = n.minFac by omega] at s
    rcases s with e | bad
    · exact hnot (e ▸ hmin)
    · exact bad (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro h
    refine ⟨h.one_lt, ?_⟩
    intro i _
    by_contra! bad
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero bad.2) with e | e <;> omega

def sieve (q n : ℕ) : Bool := decide (n % q = q - 1) && trial n
theorem filter_sieve (N : ℕ) (hN : N ≤ 3025) :
    (List.range N).filter (primeTest 4) = (List.range N).filter (sieve 4) := by
  apply List.filter_congr
  intro n hn
  have h : n < 3025 := (List.mem_range.mp hn).trans_le hN
  by_cases hm : n % 4 = 3
  · have eqb : trial n = decide n.Prime :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using trial_iff (by omega) h)
    simp only [sieve, primeTest, eqb]
  · simp [sieve, primeTest, hm]
end PrimeReciprocal
/-! Exact finite prime table and its match with Nat.nth -/

namespace PrimeReciprocal
namespace Mod4

def primes : List ℕ := (List.range 3020).filter (sieve 4)

theorem length_primes : primes.length = 220 := by decide +kernel

theorem exact_prime (i : ℕ) (hi : i < 220) :
    OMA.S_oeis_a225128.q i = primes[i]'(length_primes ▸ hi) := by
  apply prefix_get 4 3020 _ rfl
  rw [filter_sieve _ (by decide)]
  rfl

end Mod4
end PrimeReciprocal
/-! Integer verification of the endpoint signs -/

namespace PrimeReciprocal
namespace Certificate

def eval (x : ℚ) : List ℕ → ℚ
  | [] => 0
  | a::as => a + x*eval x as

def scaledEval (z : ℤ) (d : ℕ) : List ℕ → ℤ × ℕ
  | [] => (0,1)
  | a::as =>
    let (s,b) := scaledEval z d as
    (a*(b*d : ℕ) + z*s,b*d)

theorem scaledEval_correct (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) :
    0 < (scaledEval z d xs).2 ∧
    ((scaledEval z d xs).1 : ℚ) = (scaledEval z d xs).2 * eval ((z:ℚ)/d) xs := by
  induction xs with
  | nil => simp [scaledEval,eval]
  | cons a as ih =>
    simp only [scaledEval,eval]
    refine ⟨Nat.mul_pos ih.1 hd,?_⟩
    push_cast
    rw [ih.2]
    field_simp

theorem sign_guard (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) (s : ℤ)
    (margin : ((scaledEval z d xs).2 : ℤ) < 10^12*s*(scaledEval z d xs).1) :
    (1:ℚ)/10^12 < s*eval ((z:ℚ)/d) xs := by
  obtain ⟨hb,hv⟩ := scaledEval_correct z d hd xs
  have hm : ((scaledEval z d xs).2 : ℚ) < (10:ℚ)^12*s*(scaledEval z d xs).1 := by exact_mod_cast margin
  rw [hv] at hm
  have pos : 0 < ((scaledEval z d xs).2 : ℚ) := by exact_mod_cast hb
  apply (mul_lt_mul_iff_left₀ pos).mp
  linarith only [hm]

theorem endpoint_4_0 : (1:ℚ)/10^12 < (1:ℤ)*eval ((-50000000000:ℚ)/68540970293) Mod4.primes := by
  apply sign_guard (-50000000000) 68540970293 (by decide) _ (1)
  decide +kernel

theorem endpoint_4_1 : (1:ℚ)/10^12 < (-1:ℤ)*eval ((-20000000000:ℚ)/27416388117) Mod4.primes := by
  apply sign_guard (-20000000000) 27416388117 (by decide) _ (-1)
  decide +kernel

end Certificate
end PrimeReciprocal
/-! Analytic bound on all coefficients beyond the prime table -/

namespace PrimeReciprocal
open Finset
theorem polynomial_tail (q : ℕ → ℕ) {R x : ℝ} (hR : 0<R) (hx : |x|≤R)
    (ratio : R*(222/221)^2 < 1)
    (bound : ∀ n, 220 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    Summable (fun i : ℕ => (q (i+220) : ℝ) * x^(i+220)) ∧
    ‖∑' i : ℕ, (q (i+220) : ℝ) * x^(i+220)‖ ≤
      10^10*221^2*R^220/(1-R*(222/221)^2) := by
  let r := R*(222/221)^2
  let C := 10^10*221^2*R^220
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs := summable_geometric_of_lt_one hr ratio
  have maj (i : ℕ) : (10:ℝ)^10*((i:ℝ)+221)^2*R^(i+220) ≤ C*r^i := by
    induction i with
    | zero => simp [C]
    | succ i ih =>
      have hl : (i:ℝ)+222 ≤ ((i:ℝ)+221)*(222/221) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+222) hl 2
      have step := mul_le_mul_of_nonneg_right ih hr
      simp only [Nat.cast_succ,pow_succ r]
      rw [show i+1+220=i+220+1 by omega,pow_succ R]
      dsimp only [r] at step
      calc
        _ ≤ (10:ℝ)^10 * (((i:ℝ)+221)*(222/221))^2 * (R^(i+220)*R) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          convert hsq using 1 <;> ring
        _ = (10:ℝ)^10 *((i:ℝ)+221)^2*R^(i+220)*(R*(222/221)^2) := by ring
        _ ≤ _ := by simpa [mul_assoc] using step
  have hb (i : ℕ) : ‖(q (i+220):ℝ)*x^(i+220)‖ ≤ C*r^i := by
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    refine le_trans (mul_le_mul (bound (i+220) (by omega))
      (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by positivity)) ?_
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (220:ℝ)+1=221 by norm_num] using maj i
  have hsn := (hs.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hsn.of_norm,(norm_tsum_le_tsum_norm hsn).trans ?_⟩
  apply (hsn.tsum_mono (hs.mul_left C) hb).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr ratio,div_eq_mul_inv]

end PrimeReciprocal
/-! Absolute convergence of a divided series at a zero -/

namespace PrimeReciprocal
open PowerSeries Finset

theorem summable_linear_factor (F : PowerSeries ℝ) (at_one : HasSum (fun n => coeff n F) 0)
    {A r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (bound : ∀ n, ‖coeff n F‖ ≤ A * r^n) :
    ∃ D : PowerSeries ℝ, (1-X)*D = F ∧ Summable (fun n => ‖coeff n D‖) := by
  let D : PowerSeries ℝ := mk (fun n => ∑ i ∈ range (n+1), coeff i F)
  have eq_coeff (n : ℕ) : coeff n D = ∑ i ∈ range (n+1), coeff i F := coeff_mk _ _
  refine ⟨D, ?_, ?_⟩
  · ext n
    cases n with
    | zero => simp only [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,eq_coeff,Nat.zero_add,Finset.sum_range_one]
    | succ n => simp [sub_mul,coeff_succ_X_mul,eq_coeff,Finset.sum_range_succ]
  have hs := summable_geometric_of_lt_one hr hr'
  have tail_bound (n : ℕ) :
      ‖coeff n D‖ ≤ (A / (1-r)) * r^(n+1) := by
    have split := at_one.summable.sum_add_tsum_nat_add (n+1)
    rw [at_one.tsum_eq,←eq_coeff] at split
    have neg : coeff n D = -(∑' i, coeff (i+(n+1)) F) := eq_neg_of_add_eq_zero_left split
    have s : Summable (fun i : ℕ => (A * r^(n+1)) * r^i) := hs.mul_left _
    have h (i : ℕ) : ‖coeff (i+(n+1)) F‖ ≤ (A * r^(n+1)) * r^i := by
      simpa [pow_add,mul_comm,mul_assoc,mul_left_comm] using bound (i+(n+1))
    rw [neg,norm_neg]
    calc
      _ ≤ ∑' i, ‖coeff (i+(n+1)) F‖ := norm_tsum_le_tsum_norm (s.of_nonneg_of_le (fun _ => norm_nonneg _) h)
      _ ≤ ∑' i : ℕ, (A*r^(n+1))*r^i := (s.of_nonneg_of_le (fun _ => norm_nonneg _) h).tsum_mono s h
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr'];ring
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) tail_bound
  simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hs.mul_left ((A/(1-r))*r)

end PrimeReciprocal
/-! Endpoint signs for the complete infinite series -/
namespace PrimeReciprocal
open Finset Certificate

private theorem eval_range (x : ℚ) (q : ℕ → ℕ) (l n : ℕ) :
    eval x ((List.range' l n).map q) = ∑ i ∈ range n, (q (l+i) : ℚ)*x^i := by
  induction n generalizing l with
  | zero => simp [eval]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, eval]
    rw [ih, sum_range_succ',mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    apply congrArg₂ (·+·) _ rfl
    apply sum_congr rfl
    intro i _
    rw [show l+(i+1)=l+1+i by omega,pow_succ]
    ring

theorem eval_prefix (x : ℚ) (q : ℕ → ℕ) (xs : List ℕ) (N : ℕ)
    (hl : xs.length=N) (h : ∀ (i : ℕ) (hi : i<N), q i=xs[i]'(hl ▸ hi)) :
    eval x xs = ∑ i ∈ range N, (q i:ℚ)*x^i := by
  have e : (List.range' 0 N).map q = xs := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simpa using h i (hl ▸ hj)
  rw [← e,eval_range]
  simp

theorem full_sign (q : ℕ → ℕ) (xs : List ℕ) (hl : xs.length=220)
    (data : ∀ i (hi : i<220), q i=xs[i]'(hl ▸ hi))
    (growth : ∀ n, 220 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (R : ℝ) (x : ℚ) (s : ℤ) (sg : s=1 ∨ s= -1) (hr : 0<R) (hx : |(x:ℝ)|≤R)
    (hratio : R*(222/221)^2 < 1)
    (tail_size : 10^10*221^2*R^220/(1-R*(222/221)^2) ≤ (1:ℝ)/10^12)
    (margin : (1:ℚ)/10^12 < s*eval x xs) :
    0 < (s:ℝ) * ∑' n, (q n:ℝ)*(x:ℝ)^n := by
  obtain ⟨hs,bd⟩ := polynomial_tail q hr hx hratio growth
  have sum : Summable (fun n : ℕ => (q n:ℝ)*(x:ℝ)^n) := (summable_nat_add_iff 220).1 hs
  have split := sum.sum_add_tsum_nat_add 220
  rw [eval_prefix x q xs 220 hl data] at margin
  have finite : (1:ℝ)/10^12 < (s:ℝ)*∑ i ∈ range 220,(q i:ℝ)*(x:ℝ)^i := by
    have hcast := (Rat.cast_lt (K:=ℝ)).2 margin
    push_cast at hcast
    exact hcast
  have lim := bd.trans tail_size
  rw [Real.norm_eq_abs,abs_le] at lim
  rw [←split]
  rcases sg with rfl|rfl <;> push_cast at * <;> linarith

private theorem four_size : 10^10*221^2*(0.74:ℝ)^220/(1-0.74*(222/221)^2) ≤ 1/10^12 := by
  norm_num
theorem full_sign_4_0
    (growth : ∀ n, 220 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225128.q n : ℝ) * (((-50000000000/68540970293 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod4.length_primes Mod4.exact_prime growth 0.74 ((-50000000000:ℚ)/68540970293) (1)
  all_goals first | exact four_size | exact Certificate.endpoint_4_0 | norm_num

theorem full_sign_4_1
    (growth : ∀ n, 220 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((-1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225128.q n : ℝ) * (((-20000000000/27416388117 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod4.length_primes Mod4.exact_prime growth 0.74 ((-20000000000:ℚ)/27416388117) (-1)
  all_goals first | exact four_size | exact Certificate.endpoint_4_1 | norm_num

end PrimeReciprocal
/-! Intermediate-value construction of a negative root -/
namespace PrimeReciprocal
open PowerSeries Set

theorem root_factor (q : ℕ → ℕ) (a b R : ℝ) (hab : a≤b)
    (inside : ∀ t ∈ Icc a b, |t|<R) (hR : 0<R)
    (growth : ∀ n, 220 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (ratio : R*(222/221)^2<1)
    (sa : (∑' n, (q n : ℝ)*a^n) ≤ 0) (sb : 0 ≤ ∑' n, (q n : ℝ)*b^n) :
    ∃ t ∈ Icc a b, ∃ D : PowerSeries ℝ,
      (1-X)*D = rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n : ℚ))) ∧
      Summable (fun n => ‖coeff n D‖) := by
  let u (n : ℕ) := (q n:ℝ)*R^n
  have su : Summable u := (summable_nat_add_iff 220).1
    (polynomial_tail q hR (abs_le.mpr ⟨by linarith,le_rfl⟩ : |R|≤R) ratio growth).1
  have un (n : ℕ) : 0≤u n := by dsimp [u]; positivity
  let f (t : ℝ) := ∑' n, (q n:ℝ)*t^n
  have cont : ContinuousOn f (Icc a b) := by
    apply continuousOn_tsum (u:=u) (fun i => (continuous_const.mul (continuous_id.pow i)).continuousOn) su
    intro n x hx
    change ‖(q n:ℝ)*x^n‖ ≤ (q n:ℝ)*R^n
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (inside x hx).le n) (Nat.cast_nonneg _)
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc hab cont (show 0∈Icc (f a) (f b) from ⟨sa,sb⟩)
  let F := rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n:ℚ)))
  have fc (n : ℕ) : coeff n F = (q n:ℝ)*t^n := by simp [F,coeff_map,mul_comm]
  have sumt : Summable (fun n : ℕ => (q n:ℝ)*t^n) := (summable_nat_add_iff 220).1 (polynomial_tail q hR (inside t ht).le ratio growth).1
  have zer : HasSum (fun n => coeff n F) 0 := by
    simpa only [fc] using (show HasSum (fun n => (q n:ℝ)*t^n) 0 from zero ▸ sumt.hasSum)
  have bd (n : ℕ) : ‖coeff n F‖ ≤ (∑' i, u i) * (|t|/R)^n := by
    rw [fc,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    have h : u n ≤ ∑' i, u i := su.le_tsum n (fun j _ => un j)
    calc
      _ = u n * (|t|/R)^n := by dsimp [u];rw [div_pow];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  exact ⟨t,ht,summable_linear_factor F zer (by positivity) ((div_lt_one hR).2 (inside t ht)) bd⟩
end PrimeReciprocal
/-! Location of the root in the registered interval -/
namespace PrimeReciprocal
open Set

theorem factor_4_of_growth (growth : ∀ n, 220 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    OMA.R_oeis_a225128_R1.H1 := by
  let a : ℝ := (((-20000000000/27416388117:ℚ)):ℝ)
  let b : ℝ := (((-50000000000/68540970293:ℚ)):ℝ)
  have minus := full_sign_4_1 growth
  have plus := full_sign_4_0 growth
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,Left.neg_pos_iff] at minus plus
  have inside : ∀ t ∈ Icc a b, |t| < 0.74 := by
    intro t ht
    rcases ht with ⟨l,h⟩
    norm_num [a,b] at l h
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨t,⟨l,h⟩,D,fac,sd⟩ := root_factor OMA.S_oeis_a225128.q a b 0.74 (by norm_num [a,b])
    inside (by norm_num) growth (by norm_num) minus.le plus.le
  norm_num [a,b] at l h
  have neg : t < 0 := by linarith
  refine ⟨t⁻¹,?_,?_,D,?_,sd⟩
  · rw [inv_eq_one_div,lt_div_iff_of_neg neg];linarith
  · rw [inv_eq_one_div,div_le_iff_of_neg neg];linarith
  · simpa only [inv_inv] using fac

end PrimeReciprocal

namespace KimberlingGrowth
open Finset

def primes (m x : ℕ) := (range (x+1)).filter (fun p => Nat.Prime p ∧ p % m = m-1)

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

def char (m d : ℕ) : ℝ :=
  let c := if m = 6 then 3 else 4
  if d%c = 1 then 1 else if d%c = c-1 then -1 else 0

noncomputable def H (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j / j
noncomputable def S (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Real.log j / j)
noncomputable def D (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Λ j / j)
noncomputable def A (t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, Λ j / j

end KimberlingGrowth

namespace KimberlingGrowth
open Finset

private def state (m i : ℕ) : ℝ :=
  if m=6 then (if i%3=1 then 1 else 0)
  else if i%4=1 ∨ i%4=2 then 1 else 0

private theorem state_range (m i : ℕ) : state m i=0 ∨ state m i=1 := by
  unfold state
  split_ifs <;> simp

private theorem transit (m i : ℕ) : char m (i+1) = state m (i+1) - state m i := by
  by_cases h : m=6
  · simp only [char,state,if_pos h]
    split_ifs <;> norm_num <;> omega
  · simp only [char,state,if_neg h]
    split_ifs <;> norm_num <;> omega

theorem char_mul (m a b : ℕ) : char m (a*b) = char m a * char m b := by
  by_cases h : m=6
  · simp only [char, if_pos h, Nat.mul_mod a b 3]
    have := Nat.mod_lt a (by decide : 0<3)
    have := Nat.mod_lt b (by decide : 0<3)
    interval_cases a%3 <;> interval_cases b%3 <;> norm_num
  · simp only [char, if_neg h, Nat.mul_mod a b 4]
    have := Nat.mod_lt a (by decide : 0<4)
    have := Nat.mod_lt b (by decide : 0<4)
    interval_cases a%4 <;> interval_cases b%4 <;> norm_num

theorem char_abs (m j : ℕ) : |char m j| ≤ 1 := by
  by_cases h : m=6 <;> simp only [char,h,if_false,if_true] <;> split_ifs <;> norm_num

private theorem weight_bounds (m s t : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j, s < j → 0 ≤ w j) (down : ∀ j, s < j → w (j+1) ≤ w j) :
    -state m s * w (s+1) ≤ ∑ j ∈ Ioc s t, char m j*w j ∧
    ∑ j ∈ Ioc s t, char m j*w j ≤ (1-state m s)*w (s+1) := by
  by_cases hst : s < t
  · rw [← insert_Ioc_add_one_left_eq_Ioc hst, sum_insert (by simp),transit]
    obtain ⟨L,U⟩ := weight_bounds m (s+1) t w (fun j h => hw j (by omega))
      (fun j h => down j (by omega))
    have hw' := down (s+1) (by omega)
    rcases state_range m (s+1) with z|o
    · rw [z] at L U ⊢
      constructor <;> nlinarith
    · rw [o] at L U ⊢
      constructor <;> nlinarith
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]
    rcases state_range m s with eqs|eqs <;> rw [eqs] <;> have := hw (s+1) (by omega) <;> constructor <;> linarith
termination_by t-s

private theorem difference_sum (f : ℕ → ℝ) {s t : ℕ} (h : s≤t) :
    (∑ j ∈ Ioc 0 t, f j) - ∑ j ∈ Ioc 0 s, f j = ∑ j ∈ Ioc s t, f j := by
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le s) h,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  ring

theorem H_error (m : ℕ) {s t : ℕ} (hst : s ≤ t) :
    |H m t - H m s| ≤ 1/((s:ℝ)+1) := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,hi⟩ := weight_bounds m s t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have interval : H m t - H m s = ∑ j ∈ Ioc s t, char m j*w j := by
    rw [H,H,difference_sum _ hst]
    simp only [w,div_eq_mul_inv, one_mul]
  rw [interval,abs_le]
  have : (0:ℝ) ≤ 1/((s:ℝ)+1) := by positivity
  rcases state_range m s with eqs|eqs <;> rw [eqs] at lo hi <;> dsimp [w] at lo hi ⊢ <;> push_cast at lo hi <;> constructor <;> linarith

theorem H_lower (m t : ℕ) (ht : 3≤t) : 1/2 ≤ H m t := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,_⟩ := weight_bounds m 3 t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have first : (1/2:ℝ) ≤ H m 3 := by
    rw [H,show Ioc 0 3 = ({1,2,3} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h]
  have z : state m 3=0 := by simp [state]
  rw [z,neg_zero, zero_mul] at lo
  have eq := difference_sum (fun j => char m j / j) ht
  change H m t - H m 3 = _ at eq
  simp only [w,one_div,←div_eq_mul_inv] at lo
  linarith

theorem S_abs (m t : ℕ) (ht : 2≤t) : |S m t| ≤ 1 := by
  let w : ℕ → ℝ := fun j => Real.log j / j
  have hlog : Real.log (3:ℝ) ≤ 3/2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤2^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have bounds := weight_bounds m 2 t w (fun j hj => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (by omega : 1≤j))) (Nat.cast_nonneg _))
    (fun j hj => by
      apply Real.log_div_self_antitoneOn
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j by omega)))
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j+1 by omega)))
      · exact_mod_cast Nat.le_succ j)
  have small : |S m 2| ≤ 1/2 := by
    rw [S,show Ioc 0 2 = ({1,2} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h,abs_of_nonneg (by positivity : 0≤Real.log 2 / 2)] <;> linarith [Real.log_two_lt_d9]
  have eq := difference_sum (fun j => char m j*w j) ht
  change S m t - S m 2 = _ at eq
  rcases bounds with ⟨L,U⟩
  rcases state_range m 2 with eqs|eqs <;> rw [eqs] at L U <;>
    norm_num only [w,Nat.cast_ofNat] at L U <;> rw [abs_le] at small ⊢ <;>
    constructor <;> linarith

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction
open Real

theorem psi_bound (t : ℕ) (ht : 16^4≤t) : Chebyshev.psi t ≤ 2*t := by
  have h1 : (1:ℝ)≤t := by exact_mod_cast (by omega : 1≤t)
  have hpos : (0:ℝ)<t := by linarith
  let u := Real.sqrt (Real.sqrt t)
  have hu : 0<u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos)
  have hu4 : u^4=(t:ℝ) := by
    dsimp [u]
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hpos.le]
  have u16 : (16:ℝ)≤u := by
    by_contra! h
    have := pow_lt_pow_left₀ h hu.le (by decide : (4:ℕ)≠0)
    rw [hu4] at this
    exact (not_lt_of_ge (by exact_mod_cast ht)) this
  have hlog : Real.log t ≤ 4*u := by
    rw [←hu4,Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu
    norm_num; linarith
  have log4 : Real.log (4:ℝ) ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le h1).trans ?_
  have su : Real.sqrt t = u^2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  rw [su,←hu4] at *
  have z1 := mul_le_mul_of_nonneg_right log4 (pow_nonneg hu.le 4)
  have z2 := mul_le_mul_of_nonneg_left hlog (show 0≤ 2*u^2 by positivity)
  have z3 := mul_nonneg (sub_nonneg.mpr u16) (pow_nonneg hu.le 3)
  nlinarith only [z1,z2,z3]

private theorem log_fact (t : ℕ) : (∑ j ∈ Ioc 0 t, Real.log j) = Real.log t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (by omega : 0≤t),ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul] <;>
      first | positivity | ring

private theorem factorial_sum (t : ℕ) :
    Real.log t.factorial = ∑ d ∈ Ioc 0 t, Λ d * (t / d : ℕ) := by
  rw [← log_fact]
  simpa only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
    ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.vonMangoldt) t

theorem ordinary_bounds (t : ℕ) (ht : 16^4 ≤ t) :
    Real.log t - 1 ≤ A t ∧ A t ≤ Real.log t + 2 := by
  have htpos : 0 < t := by omega
  have htr : (0:ℝ)<t := by positivity
  have p := psi_bound t ht
  rw [Chebyshev.psi,Nat.floor_natCast] at p
  have blo : Real.log t.factorial ≤ A t * t := by
    rw [factorial_sum,A,sum_mul]
    apply sum_le_sum
    intro d hd
    have hd0 : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have fl : ((t/d:ℕ):ℝ) ≤ t/d := (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self t d)
    calc _ ≤ Λ d * ((t:ℝ)/d) := mul_le_mul_of_nonneg_left fl ArithmeticFunction.vonMangoldt_nonneg
         _ = _ := by ring
  have bup : A t * t ≤ Real.log t.factorial + ∑ d ∈ Ioc 0 t, Λ d := by
    rw [factorial_sum,A,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := (mem_Ioc.mp hd).1
    have hdr : (0:ℝ)<d := by positivity
    have hfloor : (t:ℝ)/d ≤ ((t/d:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hdr).mpr
      rw [add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
    have zz := mul_le_mul_of_nonneg_left hfloor (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    linarith only [show Λ d / d * (t:ℝ) = Λ d * ((t:ℝ)/d) by ring,zz]
  have fup : Real.log t.factorial ≤ t * Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow t)
  have flo : t * Real.log t - t ≤ Real.log t.factorial := by
    have z := Real.pow_div_factorial_le_exp (t:ℝ) htr.le t
    have hh := Real.log_le_log (by positivity) z
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
    linarith
  constructor
  · exact le_of_mul_le_mul_right (by linarith) htr
  · exact le_of_mul_le_mul_right (by linarith) htr

end KimberlingGrowth
/-! Finite twisted divisor convolution -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem convolution (m t : ℕ) :
    S m t = ∑ d ∈ Ioc 0 t, (char m d * (Λ d / d)) * H m (t/d) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => char m d*(Λ d/d),by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun j => char m j/j,by simp⟩
  change _ = ∑ d ∈ Ioc 0 t, F d * ∑ j ∈ Ioc 0 (t/d), G j
  rw [←ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro j _
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)]
  rw [show char m j*(Real.log j/j) = (char m j/j) * (∑ d ∈ j.divisors, Λ d) by
    rw [ArithmeticFunction.vonMangoldt_sum]; ring, mul_sum]
  apply sum_congr rfl
  intro d hd
  have fac : d*(j/d)=j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  change char m j / j * Λ d = (char m d*(Λ d/d)) * (char m (j/d)/(j/d:ℕ))
  rw [←fac, char_mul, Nat.cast_mul]
  simp only [fac]
  field_simp

theorem twisted_bounds (m t X : ℕ) (ht : 16^4≤t) (hX : t≤X) : |D m t| ≤ 6 := by
  have htpos : 0<t := by omega
  have htr : (0:ℝ)<t := by positivity
  have heq : D m t * H m X - S m t =
      ∑ d ∈ Ioc 0 t, char m d * (Λ d / d) * (H m X - H m (t/d)) := by
    rw [D,convolution,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have err : |D m t * H m X - S m t| ≤ 2 := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Ioc 0 t, Λ d / t := by
             apply sum_le_sum
             intro d hd
             have hd0 := (mem_Ioc.mp hd).1
             have hdr : (0:ℝ)<d := by positivity
             have err := H_error m (s:=t/d) (t:=X) ((Nat.div_le_self t d).trans hX)
             have rat : (1:ℝ)/((t/d:ℕ)+1:ℝ) ≤ (d:ℝ)/t := by
               apply (div_le_div_iff₀ (by positivity) htr).mpr
               have hh : (t:ℝ) ≤ ((t/d:ℕ):ℝ)*d + d := by exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
               linarith
             rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)]
             calc _ ≤ (1*(Λ d / d))*((d:ℝ)/t) := by
                       gcongr
                       · exact char_abs m d
                       · exact err.trans rat
                  _ = _ := by field_simp
         _ ≤ 2 := by
             rw [←sum_div,div_le_iff₀ htr]
             simpa only [Chebyshev.psi,Nat.floor_natCast] using psi_bound t ht
  have mulbound : |D m t*H m X| ≤ 3 := by
    simpa only [sub_add_cancel] using (abs_add_le (D m t*H m X - S m t) (S m t)).trans
      (show |D m t*H m X - S m t| + |S m t| ≤ 3 by linarith [S_abs m t (by omega)])
  have hs := H_lower m X (by omega)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ H m X)] at mulbound
  nlinarith [mul_nonneg (abs_nonneg (D m t)) (sub_nonneg.mpr hs)]

end KimberlingGrowth
/-! Grouping prime powers by their actual prime base -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

theorem reciprocal_doubling (s : Finset ℕ) (Y : ℕ) (hY : 0 < Y)
    (lo : ∀ d∈s, Y≤d) (sep : ∀ a∈s, ∀ b∈s, a<b → 2*a≤b) :
    (∑ d∈s, (1:ℝ)/d) ≤ 2/Y := by
  induction s using Finset.strongInductionOn generalizing Y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · simp [le_of_lt (show (0:ℝ)<2/Y by positivity)]
    let a := s.min' ns
    have ha : a∈s := s.min'_mem ns
    have pos : 0 < a := hY.trans_le (lo _ ha)
    have er : ∀ b∈s.erase a, 2*a≤b := by
      intro b hb
      obtain ⟨ne,bs⟩ := mem_erase.mp hb
      exact sep a ha b bs (lt_of_le_of_ne (s.min'_le _ bs) ne.symm)
    have tail := ih (s.erase a) (erase_ssubset ha) (2*a) (by omega) er
      (fun _ hx _ hy => sep _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy))
    rw [←s.add_sum_erase (fun d : ℕ => (1:ℝ)/d) ha]
    have positive : (0:ℝ)<a := by exact_mod_cast pos
    calc
      _ ≤ 1/(a:ℝ) + 2/(2*a:ℕ) := add_le_add_right tail _
      _ = 2/(a:ℝ) := by push_cast; field_simp; ring
      _ ≤ 2/(Y:ℝ) := by gcongr; exact_mod_cast lo a ha

private theorem pow_separated {p i j : ℕ} (hp : 2≤p) (hlt : p^i<p^j) : 2*p^i≤p^j := by
  have hij : i<j := by
    by_contra! h
    exact hlt.not_ge (Nat.pow_le_pow_right (by omega) h)
  calc 2*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp
       _ = p^(i+1) := by rw [pow_succ']; 
       _ ≤ p^j := Nat.pow_le_pow_right (by omega) hij

private theorem base_support {m Y X d : ℕ} (hm : m=4 ∨ m=6) (hy : 0<Y)
    (h : d∈Ioc Y X) (hd : IsPrimePow d) (hc : char m d≠1) :
    d.minFac∈insert 2 (insert 3 (primes m X)) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have small : p≤X := (Nat.minFac_le (by omega : 0<d)).trans hi
  have eqn : p^(d.factorization p)=d := hd.minFac_pow_factorization_eq
  by_cases two : p=2
  · exact mem_insert.mpr (.inl two)
  by_cases three : p=3
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl three)))
  refine mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega : p<X+1), hp, ?_⟩))))
  have odd := hp.eq_two_or_odd.resolve_left two
  rcases hm with rfl|rfl
  · change p%4=3
    have one : p%4≠1 := by
      intro a
      apply hc
      have e : d%4=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega
  · change p%6=5
    have nz : p%3≠0 := by
      intro h
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have one : p%3≠1 := by
      intro a
      apply hc
      have e : d%3=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega

theorem mass_upper (m Y X : ℕ) (hm : m=4 ∨ m=6) (hy : 0<Y) (hxy : Y≤X) :
    (∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d)) ≤
      4*(((primes m X).card:ℝ)+2)*Real.log X/Y := by
  classical
  let S := (Ioc Y X).filter (fun d=> IsPrimePow d ∧ char m d≠1)
  let B := insert 2 (insert 3 (primes m X))
  let w (d : ℕ) := (1-char m d)*(Λ d / d)
  have hx : 0<X := hy.trans_le hxy
  have lx : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have selected : ∑ d∈S, w d = ∑ d∈Ioc Y X, w d := by
    refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ (fun _ _ => rfl)
    intro d hd
    obtain ⟨mem,neg⟩ := mem_sdiff.mp hd
    by_cases pp : IsPrimePow d
    · have e : char m d=1 := by
        by_contra n
        exact neg (mem_filter.mpr ⟨mem,pp,n⟩)
      simp [w,e]
    · simp [w,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]
  have maps (d) (h : d∈S) : d.minFac∈B := by
    obtain ⟨hi,pp,c⟩ := mem_filter.mp h
    exact base_support hm hy hi pp c
  have fiber (p : ℕ) : (∑ d∈S.filter (fun d=>d.minFac=p), w d) ≤ 4*Real.log X/Y := by
    let F := S.filter (fun d=>d.minFac=p)
    have desc {d} (h : d∈F) : Y<d ∧ d≤X ∧ IsPrimePow d ∧ d.minFac=p := by
      obtain ⟨hs,base⟩ := mem_filter.mp h
      obtain ⟨hi,pp,-⟩ := mem_filter.mp hs
      exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,pp,base⟩
    have sep : ∀ a∈F, ∀ b∈F, a<b → 2*a≤b := by
      intro a ha b hb h
      obtain ⟨aY,_,pa,ea⟩ := desc ha
      obtain ⟨_,_,pb,eb⟩ := desc hb
      have hp : 2≤p := ea ▸ (Nat.minFac_prime (by omega : a≠1)).two_le
      have ai := pa.minFac_pow_factorization_eq
      have bj := pb.minFac_pow_factorization_eq
      rw [ea] at ai
      rw [eb] at bj
      exact ai ▸ bj ▸ pow_separated hp (show p^(a.factorization p)<p^(b.factorization p) by simpa only [ai,bj])
    have mass := reciprocal_doubling F Y hy (fun d h => (desc h).1.le) sep
    have single (d) (h : d∈F) : w d ≤ (2*Real.log X) * (1/d) := by
      obtain ⟨l,u,pp,_⟩ := desc h
      have dpos : 0<d := by omega
      have lp : Real.log (d.minFac:ℝ) ≤ Real.log X := Real.log_le_log
        (by exact_mod_cast Nat.minFac_pos d) (by exact_mod_cast (Nat.minFac_le dpos).trans u)
      have char_bound : 1-char m d ≤ 2 := by
        unfold char
        by_cases e : m=6 <;> simp only [e,if_true,if_false] <;> split_ifs <;> norm_num
      have den : (0:ℝ) ≤ d := by positivity
      calc
        w d ≤ 2*(Λ d / d) := mul_le_mul_of_nonneg_right char_bound (div_nonneg ArithmeticFunction.vonMangoldt_nonneg den)
        _ ≤ 2*(Real.log X / d) := by rw [ArithmeticFunction.vonMangoldt_apply,if_pos pp]; gcongr
        _ = _ := by ring
    calc
      _ ≤ ∑ d∈F,(2*Real.log X)*(1/d) := sum_le_sum single
      _ = (2*Real.log X)*∑ d∈F,(1/(d:ℝ)) := (mul_sum ..).symm
      _ ≤ (2*Real.log X)*(2/Y) := mul_le_mul_of_nonneg_left mass (by positivity)
      _ = _ := by ring
  have bd : B.card≤(primes m X).card+2 := by
    have h₁ := card_insert_le 2 (insert 3 (primes m X))
    have h₂ := card_insert_le 3 (primes m X)
    dsimp [B];omega
  change (∑ d∈Ioc Y X,w d) ≤ _
  rw [←selected,←sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _p∈B, (4*Real.log X/(Y:ℝ)) := sum_le_sum (fun p _ => fiber p)
    _ = (B.card:ℝ)*(4*Real.log X/Y) := by simp
    _ ≤ (((primes m X).card:ℝ)+2)*(4*Real.log X/Y) := by gcongr; exact_mod_cast bd
    _ = _ := by ring

end KimberlingGrowth
/-! Unconditional quadratic growth of the registered prime stream -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem mass_lower (m Y X : ℕ) (hy : 16^4≤Y) (hxy : Y≤X) :
    Real.log X - Real.log Y - 15 ≤ ∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d) := by
  have z1 := (ordinary_bounds X (hy.trans hxy)).1
  have z2 := (ordinary_bounds Y hy).2
  have z3 := (abs_le.mp (twisted_bounds m X X (hy.trans hxy) le_rfl)).2
  have z4 := (abs_le.mp (twisted_bounds m Y X hy hxy)).1
  have e1 := sum_Ioc_consecutive (fun d : ℕ => Λ d / (d:ℝ)) (Nat.zero_le Y) hxy
  have e2 := sum_Ioc_consecutive (fun d : ℕ => char m d*(Λ d / (d:ℝ))) (Nat.zero_le Y) hxy
  change A Y + _ = A X at e1
  change D m Y + _ = D m X at e2
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [z1,z2,z3,z4,e1,e2]

private theorem numeric_impossible (y n c L : ℝ) (hn : 0≤n)
    (hy : y=100000*(n+1)) (hc : c≤n) (hl : 16<L)
    (bad : L-15 ≤ 4*(c+2)*(2*L)/y) : False := by
  have hy0 : 0<y := by linarith
  have z := (le_div_iff₀ hy0).mp bad
  have a := mul_le_mul_of_nonneg_right hc (by linarith : 0≤8*L)
  have g1 := mul_nonneg hn (by linarith : 0 ≤ L - 16)
  rw [hy] at z
  nlinarith only [z,a,g1,hn,hl]

theorem elementary_growth (m : ℕ) (hm : m=4 ∨ m=6) (n : ℕ) (hn : 220≤n) :
    (Nat.nth (fun p => Nat.Prime p ∧ p%m=m-1) n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := by
  let Y : ℕ := 100000*(n+1)
  let X : ℕ := Y^2
  have hy : 16^4≤Y := by dsimp [Y]; omega
  have yp : 0<Y := by omega
  have hxy : Y≤X := by dsimp [X]; nlinarith
  have ep : (X:ℝ) = (Y:ℝ)^2 := by simp [X]
  have logX : Real.log X = 2*Real.log Y := by rw [ep,Real.log_pow];norm_num
  have ly : 16 < Real.log (Y:ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 16 < (2.72 : ℝ) ^ 16 :=
          pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (by positivity) (by norm_num)
      _ ≤ (Y : ℝ) := by
          have h1 : (2.72 : ℝ) ^ 16 ≤ 9000000 := by norm_num
          have h2 : (9000000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by dsimp [Y]; omega : 9000000 ≤ Y)
          linarith
  have enough : n < (primes m X).card := by
    by_contra! hc
    have bad := (mass_lower m Y X hy hxy).trans (mass_upper m Y X hm yp hxy)
    rw [logX] at bad
    apply numeric_impossible (Y:ℝ) (n:ℝ) ((primes m X).card:ℝ) (Real.log Y) (Nat.cast_nonneg _)
      (by norm_num [Y]) (by exact_mod_cast hc) ly
    linarith only [bad]
  have low := Nat.nth_lt_of_lt_count (p := fun p => Nat.Prime p ∧ p%m=m-1)
    (by simpa only [Nat.count_eq_card_filter_range,primes] using enough : n < Nat.count (fun p => Nat.Prime p ∧ p%m=m-1) (X+1))
  have e : (X:ℝ)=10^10*((n:ℝ)+1)^2 := by rw [ep]; push_cast [Y]; ring
  rw [←e]
  exact_mod_cast Nat.le_of_lt_succ low

theorem growth4_unconditional (n : ℕ) (hn : 220≤n) :
    (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := elementary_growth 4 (Or.inl rfl) n hn

end KimberlingGrowth

-- Step oeis-a225128.R1.H1 (reduction by @Mapika): the parent proof above proves the same proposition as
-- PrimeReciprocal.Transfer.H1 (a verbatim copy of this H1) in PrimeReciprocal.factor_4_of_growth.
theorem OMA.solution : OMA.R_oeis_a225128_R1.H1 :=
  PrimeReciprocal.factor_4_of_growth KimberlingGrowth.growth4_unconditional
