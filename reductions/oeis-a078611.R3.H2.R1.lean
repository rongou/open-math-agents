import OMAReductions.R_oeis_a078611_R3
import Mathlib

-- Credit: @Aranduil
-- At n=2p the ordered von Mangoldt convolution is the sum of squares of the
-- discrete Fourier coefficients divided by n. The principal coefficient is
-- at least 2n/3 in our range. Higher prime powers and the diagonal pair cost
-- at most 19 sqrt(n) log(n). A relative reserve of 43 log(n)/sqrt(n) suffices.
namespace OMA.R_oeis_a078611_R3_H2_R1
open Finset ArithmeticFunction Real
open scoped BigOperators

/-- Finite small-summand fact reported by Oliveira e Silva, Herzog and Pardi.
The proof below checks the extra bridge where a summand could equal the center. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 4 * 10^18 →
    ∃ q : ℕ, q.Prime ∧ q ≤ 9781 ∧ (n-q).Prime

/-- A signed estimate for the nonprincipal Fourier modes of the von Mangoldt function
at modulus 2p. The square is an ordinary complex square, without conjugation. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2*10^18 < p → ¬(2*p-3).Prime → ¬(2*p-5).Prime →
    ∀ hn : NeZero (2*p),
      letI := hn
      let f : ZMod (2*p) → ℂ := (fun a => ArithmeticFunction.vonMangoldt a.val);
      -(1-43*Real.log (2*(p:ℝ))/Real.sqrt (2*(p:ℝ)))*(Chebyshev.psi (2*p-1 : ℕ))^2 ≤ ∑ k ∈ univ.erase (0 : ZMod (2*p)), ((ZMod.dft f k)^2).re

set_option maxHeartbeats 1500000 in
lemma pair_of_spectral {p : ℕ} (hp : p.Prime) (hsize : 4*10^18 ≤ 2*p) [NeZero (2*p)]
    (hs : let f : ZMod (2*p) → ℂ := (fun a => ArithmeticFunction.vonMangoldt a.val);
          -(1-43*Real.log (2*(p:ℝ))/Real.sqrt (2*(p:ℝ)))*(Chebyshev.psi (2*p-1 : ℕ))^2 ≤ ∑ k ∈ univ.erase (0 : ZMod (2*p)), ((ZMod.dft f k)^2).re) :
    ∃ q < p, q.Prime ∧ (2*p-q).Prime := by
  let primePart (n : ℕ) : ℝ := if n.Prime then vonMangoldt n else 0

  let powerPart (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

  let weighted (n : ℕ) : ℝ :=
    ∑ m ∈ range (n+1), vonMangoldt m * vonMangoldt (n-m)

  let primeWeighted (n : ℕ) : ℝ :=
    ∑ m ∈ range (n+1), primePart m * primePart (n-m)

  have part_add (n : ℕ) : primePart n + powerPart n = vonMangoldt n := by
    by_cases h : n.Prime <;> simp [primePart, powerPart, h]

  have primePart_nonneg (n : ℕ) : 0 ≤ primePart n := by
    by_cases h : n.Prime <;> simp [primePart, h, vonMangoldt_nonneg]

  have powerPart_nonneg (n : ℕ) : 0 ≤ powerPart n := by
    by_cases h : n.Prime <;> simp [powerPart, h, vonMangoldt_nonneg]

  have primePart_le (n : ℕ) : primePart n ≤ vonMangoldt n := by
    linarith [part_add n, powerPart_nonneg n]

  have mangoldt_le_log_of_le {m n : ℕ} (hmn : m ≤ n) : vonMangoldt m ≤ Real.log n := by
    by_cases h : m = 0
    · subst m
      cases n <;> simp [Real.log_nonneg]
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hmn))

  have power_sum (n : ℕ) :
      ∑ m ∈ range (n+1), powerPart m = Chebyshev.psi n - Chebyshev.theta n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    change ∑ m ∈ range (n+1), powerPart m = ∑ m ∈ Ioc 0 n, (if ¬ m.Prime then vonMangoldt m else 0)
    have he : (range (n+1)).erase 0 = Ioc 0 n := by
      ext x
      simp only [mem_erase, mem_range, mem_Ioc]
      omega
    rw [← sum_erase_add _ _ (show 0 ∈ range (n+1) by simp), he]
    simp only [powerPart, Nat.not_prime_zero, if_false, ArithmeticFunction.map_zero, add_zero, ite_not]

  have weighted_le_primeWeighted_add (n : ℕ) :
      weighted n ≤ primeWeighted n +
        2 * Real.log n * (Chebyshev.psi n - Chebyshev.theta n) := by
    have point (m : ℕ) (hm : m < n+1) :
        vonMangoldt m * vonMangoldt (n-m) ≤ primePart m * primePart (n-m)
          + (powerPart m + powerPart (n-m)) * Real.log n := by
      have hl := mangoldt_le_log_of_le (show m ≤ n by omega)
      have hr := mangoldt_le_log_of_le (Nat.sub_le n m)
      have h1 := mul_le_mul_of_nonneg_left hr (powerPart_nonneg m)
      have h2 := mul_le_mul_of_nonneg_right ((primePart_le m).trans hl) (powerPart_nonneg (n-m))
      calc
        _ = primePart m * primePart (n-m) + powerPart m * vonMangoldt (n-m)
          + primePart m * powerPart (n-m) := by
            rw [← part_add m, ← part_add (n-m)]
            ring
        _ ≤ _ := by linarith
    have hsum := sum_le_sum (s := range (n+1)) (fun m hm => point m (mem_range.mp hm))
    have href : ∑ m ∈ range (n+1), powerPart (n-m) = ∑ m ∈ range (n+1), powerPart m := by
      simpa using sum_range_reflect powerPart (n+1)
    unfold weighted primeWeighted
    rw [sum_add_distrib, ← sum_mul, sum_add_distrib, href, power_sum] at hsum
    linarith

  have primeWeighted_eq_diagonal {p : ℕ}
      (h : ¬ ∃ q < p, q.Prime ∧ (2*p-q).Prime) :
      primeWeighted (2*p) = primePart p ^ 2 := by
    unfold primeWeighted
    rw [sum_eq_single p]
    · rw [show 2*p-p=p by omega, pow_two]
    · intro m hm hmp
      have hmle := mem_range.mp hm
      by_cases hprime : m.Prime
      · have hother : ¬ (2*p-m).Prime := by
          intro hr
          apply h
          rcases lt_or_gt_of_ne hmp with hlt | hgt
          · exact ⟨m, hlt, hprime, hr⟩
          · refine ⟨2*p-m, by omega, hr, ?_⟩
            rwa [show 2*p-(2*p-m)=m by omega]
        simp [primePart, hother]
      · simp [primePart, hprime]
    · intro hn
      exact (hn (mem_range.mpr (by omega))).elim

  have distinct_of_weighted {p : ℕ} (hp : p.Prime)
      (h : (Real.log p)^2 + 4 * Real.sqrt (2*p) * (Real.log (2*p))^2 < weighted (2*p)) :
      ∃ q < p, q.Prime ∧ (2*p-q).Prime := by
    by_contra hn
    have hb := weighted_le_primeWeighted_add (2*p)
    simp only [primeWeighted_eq_diagonal hn, primePart, if_pos hp, vonMangoldt_apply_prime hp] at hb
    push_cast at hb
    have hlarge : (1:ℝ) ≤ 2*p := by have := hp.two_le; exact_mod_cast (show 1 ≤ 2*p by omega)
    have hc := mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hlarge)
      (show (0:ℝ) ≤ 2 * Real.log (2*p) by positivity [Real.log_nonneg hlarge])
    linarith

  have dft_pair {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
      ∑ k, ZMod.dft f k * g k = ∑ j, f j * ZMod.dft g j := by
    simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [mul_comm k j]
    ring

  have dft_squares {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
      (∑ k, (ZMod.dft f k)^2) = n * ∑ j, f j * f (-j) := by
    simp only [pow_two]
    rw [dft_pair, ZMod.dft_dft, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [smul_eq_mul]
    ring

  let residueWeight {n : ℕ} (a : ZMod n) : ℂ := vonMangoldt a.val

  have sum_val {n : ℕ} [NeZero n] (f : ℕ → ℂ) :
      (∑ a : ZMod n, f a.val) = ∑ i ∈ range n, f i := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact Fin.sum_univ_eq_sum_range f _

  have pair_on_residues (n : ℕ) [NeZero n] :
      (∑ j : ZMod n, residueWeight j * residueWeight (-j)) = (weighted n : ℂ) := by
    unfold weighted
    rw [sum_range_succ]
    simp only [Nat.sub_self, ArithmeticFunction.map_zero, mul_zero, add_zero, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [← sum_val (fun i => (vonMangoldt i : ℂ) * (vonMangoldt (n-i) : ℂ))]
    apply sum_congr rfl
    intro a _
    by_cases ha : a=0
    · simp [ha, residueWeight]
    · have : NeZero a := ⟨ha⟩
      simp [residueWeight, ZMod.val_neg_of_ne_zero]

  let nonprincipal (n : ℕ) [NeZero n] : ℝ :=
    ∑ k ∈ (univ : Finset (ZMod n)).erase 0, ((ZMod.dft residueWeight k)^2).re

  have weight_mass (n : ℕ) [NeZero n] :
      (∑ a : ZMod n, residueWeight a) = (Chebyshev.psi (n-1 : ℕ) : ℂ) := by
    rw [show (∑ a : ZMod n, residueWeight a) = ∑ i ∈ range n, (vonMangoldt i : ℂ)
      from sum_val (fun i => (vonMangoldt i : ℂ))]
    unfold Chebyshev.psi
    simp only [Nat.floor_natCast, Complex.ofReal_sum]
    have he : (range n).erase 0 = Ioc 0 (n-1) := by
      ext x; simp only [mem_erase, mem_range, mem_Ioc]
      have := NeZero.pos n
      omega
    rw [← sum_erase_add _ _ (mem_range.mpr (NeZero.pos n)), he]
    simp

  have signed_identity (n : ℕ) [NeZero n] :
      (n : ℝ) * weighted n = Chebyshev.psi (n-1 : ℕ)^2 + nonprincipal n := by
    have he := dft_squares (residueWeight (n := n))
    rw [pair_on_residues, ← sum_erase_add _ _ (mem_univ (0 : ZMod n)),
      ZMod.dft_apply_zero, weight_mass] at he
    have hre := congrArg Complex.re he
    simpa [nonprincipal, Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, add_comm] using hre.symm

  have mass_two_thirds {n : ℕ} (hn : 2^24 ≤ n) : 2*(n:ℝ)/3 ≤ Chebyshev.psi (n-1 : ℕ) := by
    have hn1 : 1≤n := by omega
    have hr : (2:ℝ)^24≤n := by exact_mod_cast hn
    have hp : (0:ℝ)<n := by linarith
    have hs : Real.log (n:ℝ) = Real.log ((n:ℝ)/128)+7*Real.log 2 := by
      rw [← show Real.log (128:ℝ)=7*Real.log 2 by
        convert Real.log_pow 2 7 using 1 <;> norm_num, ←Real.log_mul (by positivity) (by norm_num)]
      congr 1;ring
    have hlog : Real.log (n:ℝ) ≤ n/128+7 := by
      rw [hs]
      linarith [Real.log_le_self (show (0:ℝ)≤n/128 by positivity),Real.log_two_lt_d9]
    have hb := Chebyshev.psi_ge (n-1)
    have he : (((n-1:ℕ):ℝ)+1)=(n:ℝ) := by rw [Nat.cast_sub hn1];push_cast;ring
    rw [he] at hb
    have hl : (69/100:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm := mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤(n-1:ℕ) by positivity)
    linarith

  have power_error_nine {x : ℝ} (hx : 4*10^18≤x) : Chebyshev.psi x-Chebyshev.theta x ≤ 9*Real.sqrt x := by
    have hx0 : 0<x := by linarith
    have hx1 : 1≤x := by linarith
    have psi6 {y : ℝ} (hy : 0≤y) : Chebyshev.psi y≤6*y := by
      apply (Chebyshev.psi_le_const_mul_self hy).trans
      apply mul_le_mul_of_nonneg_right _ hy
      have hl : Real.log 4=2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
      linarith [Real.log_two_lt_d9]
    have h4 : 4≤x^(6:ℝ)⁻¹ := by
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤4^6) (show (4:ℝ)^6≤x by linarith) (by norm_num : (0:ℝ)≤6⁻¹)
      rw [← Real.rpow_natCast (4:ℝ) 6,← Real.rpow_mul (by norm_num)] at hh
      norm_num at hh
      simpa only [one_div] using hh
    have h3 : 4*x^(3:ℝ)⁻¹≤Real.sqrt x := by
      calc
        _ ≤ x^(6:ℝ)⁻¹*x^(3:ℝ)⁻¹ := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = Real.sqrt x := by rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow];norm_num
    have h5 := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (5:ℝ)⁻¹≤3⁻¹)
    have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have hs : x^(2:ℝ)⁻¹ = Real.sqrt x := by rw [Real.sqrt_eq_rpow,one_div]
    rw [hs] at h
    linarith [psi6 (Real.sqrt_nonneg x),psi6 (by positivity : 0≤x^(3:ℝ)⁻¹),psi6 (by positivity : 0≤x^(5:ℝ)⁻¹)]

  have high_log_ratio {x : ℝ} (hx : 4*10^18≤x) :
      Real.log x ≤ (45/1936000000)*Real.sqrt x := by
    have hx0 : 0<x := by linarith
    let a := Real.sqrt x
    let t := Real.sqrt a
    have ha : a^2=x := Real.sq_sqrt hx0.le
    have ht : t^2=a := Real.sq_sqrt (Real.sqrt_nonneg _)
    have htpos : 0<t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0)
    have ht4 : t^4=x := by calc
      t^4=(t^2)^2 := by ring
      _=x := by rw [ht,ha]
    have hbig : 44000≤t := by
      by_contra! h
      have := pow_lt_pow_left₀ h htpos.le (by decide : 4≠0)
      nlinarith only [this,ht4,hx]
    have hc : Real.log 44000≤16*Real.log 2 := by
      calc
        _ ≤ Real.log ((2:ℝ)^16) := Real.log_le_log (by norm_num) (by norm_num)
        _ = _ := by exact_mod_cast Real.log_pow (2:ℝ) 16
    have hlog : Real.log x≤45*(t/44000) := by
      have he : x=44000^4*(t/44000)^4 := by rw [←ht4];ring
      rw [he,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
      have hh := Real.log_le_sub_one_of_pos (show 0<t/44000 by positivity)
      norm_num
      linarith [Real.log_two_lt_d9]
    have hA : 44000^2≤a := by nlinarith [sq_nonneg (t-44000)]
    have h2 : Real.log x ≤ (45/1936000000)*a := by nlinarith [mul_nonneg htpos.le (sub_nonneg.mpr hbig)]
    exact h2

  have vanishing_reserve_le {x : ℝ} (hx : 4*10^18≤x) :
      43*Real.log x/Real.sqrt x ≤ 1/1000000 := by
    have hs := Real.sqrt_pos.mpr (show 0<x by linarith)
    apply (div_le_iff₀ hs).mpr
    linarith [high_log_ratio hx]

  have vanishing_reserve {p : ℕ} (hp : p.Prime) (hb : 4*10^18≤2*p) [NeZero (2*p)]
      (hs : -(1-(43*Real.log (2*p)/Real.sqrt (2*p)))*(Chebyshev.psi (2*p-1 : ℕ))^2 ≤ nonprincipal (2*p)) :
      ∃ q<p, q.Prime ∧ (2*p-q).Prime := by
    by_contra hn
    let x : ℝ := 2*(p:ℝ)
    have hr : (4:ℝ)*10^18≤x := by dsimp [x];exact_mod_cast hb
    have hx : 0<x := by linarith
    have hl : 0<Real.log x := Real.log_pos (by linarith)
    have hsq := Real.sq_sqrt hx.le
    have hsp := Real.sqrt_pos.mpr hx
    have hw := weighted_le_primeWeighted_add (2*p)
    simp only [primeWeighted_eq_diagonal hn,primePart,if_pos hp,vonMangoldt_apply_prime hp] at hw
    push_cast at hw
    have hlog := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hp.pos) (show (p:ℝ)≤x by dsimp [x];linarith [show (0:ℝ)≤p by positivity])
    have hlog2 := pow_le_pow_left₀ (Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp.one_le)) hlog 2
    have heg := mul_le_mul_of_nonneg_left (power_error_nine hr) (show 0≤2*Real.log x by positivity)
    have hlogsmall : Real.log x≤Real.sqrt x := by linarith [high_log_ratio hr]
    change weighted (2*p) ≤ (Real.log (p:ℝ))^2 + 2*Real.log x * (Chebyshev.psi x-Chebyshev.theta x) at hw
    have hfail : weighted (2*p)≤19*Real.sqrt x*Real.log x := by
      nlinarith only [hw,hlog2,heg,mul_le_mul_of_nonneg_right hlogsmall hl.le]
    have hm := mass_two_thirds (n:=2*p) (by omega)
    push_cast at hm
    change 2*x/3≤_ at hm
    have hm2 := pow_le_pow_left₀ (show (0:ℝ)≤2*x/3 by positivity) hm 2
    let δ := 43*Real.log x/Real.sqrt x
    have hd : 0≤δ := by dsimp [δ];positivity
    have hid := signed_identity (2*p)
    push_cast at hid
    change x*weighted (2*p)=_ at hid
    change -(1-δ)*_≤_ at hs
    have hlow : δ*(2*x/3)^2 ≤ x*weighted (2*p) := by
      nlinarith only [mul_le_mul_of_nonneg_left hm2 hd,hs,hid]
    have heq : δ*(2*x/3)^2 = x*((172/9)*Real.sqrt x*Real.log x) := by
      dsimp [δ]
      field_simp [hsp.ne']
      nlinarith only [hsq]
    rw [heq] at hlow
    have hget := (mul_le_mul_iff_right₀ hx).mp hlow
    nlinarith only [hget,hfail,mul_pos hsp hl]
  exact vanishing_reserve hp hsize hs

lemma coprime_certificate {n : ℕ} (hn : n < 141 ^ 2) (hlarge : 140 < n)
    (hc : n.Coprime (Nat.factorial 140)) : n.Prime := by
  by_contra hcomp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
  have hd : n.minFac ≤ 140 := by
    by_contra! hbig
    have := Nat.pow_le_pow_left (show 141 ≤ n.minFac by omega) 2
    omega
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd n)
    (Nat.dvd_factorial hp.pos hd))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- The finite bridge holds for composite centers as well. The factorial
contains every possible least factor of a composite endpoint in range. -/
lemma finite_pair {p : ℕ} (h3 : 3 < p) (hp : p ≤ 9781) :
    ∃ q < p, q.Prime ∧ (2 * p - q).Prime := by
  let primes : List ℕ :=
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
     139, 149, 151, 157, 163, 167, 173]
  let test := fun n : ℕ =>
    if n ≤ 140 then decide n.Prime else decide (n.Coprime (Nat.factorial 140))
  let check := fun m : ℕ => decide (m ≤ 3) ||
    primes.any (fun q => decide (q < m) && test (2 * m - q))
  have primeList : primes.all (fun q => decide q.Prime) = true := by
    dsimp only [primes]
    decide +kernel
  have blocks (group : ℕ) (hg : group < 10) :
      (List.range 8).all (fun j => (List.range 128).all (fun i =>
        check (1024 * group + 128 * j + i))) = true := by
    dsimp only [check, test, primes]
    interval_cases group <;> decide +kernel
  have hb := List.all_eq_true.mp (blocks (p / 1024) (by omega)) (p % 1024 / 128)
    (List.mem_range.mpr (by omega))
  have hi := List.all_eq_true.mp hb (p % 128) (List.mem_range.mpr (by omega))
  rw [show 1024 * (p / 1024) + 128 * (p % 1024 / 128) + p % 128 = p by omega] at hi
  have hany : primes.any (fun q => decide (q < p) && test (2*p-q)) = true := by
    simpa [check, Nat.not_le.mpr h3] using hi
  obtain ⟨q, hmem, hq⟩ := List.any_eq_true.mp hany
  have hprime := of_decide_eq_true (List.all_eq_true.mp primeList q hmem)
  obtain ⟨hqp, hr⟩ := Bool.and_eq_true_iff.mp hq
  refine ⟨q, of_decide_eq_true hqp, hprime, ?_⟩
  by_cases h : 2*p-q ≤ 140
  · simpa [test, h] using hr
  · exact coprime_certificate (by omega) (by omega) (by simpa [test, h] using hr)


/-- The assumptions actually give a distinct prime pair at each remaining center. -/
lemma remaining_pair (data : H1) (spectral : H2) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 < p) (h3 : ¬(2*p-3).Prime) (h5 : ¬(2*p-5).Prime) :
    ∃ q < p, q.Prime ∧ (2*p-q).Prime := by
  by_cases small : p ≤ 9781
  · exact finite_pair (by omega) small
  by_cases published : p ≤ 2*10^18
  · obtain ⟨q, hq, hbound, hr⟩ := data (2*p) ⟨p, by omega⟩ (by omega) (by omega)
    exact ⟨q, by omega, hq, hr⟩
  have hn : NeZero (2*p) := ⟨by omega⟩
  exact pair_of_spectral hp (by omega) (spectral p hp (by omega) h3 h5 hn)

theorem main : H1 → H2 → OMA.R_oeis_a078611_R3.H2 := by
  intro data spectral p hp hp5 h3 h5 q a b _ _ _ hb hab hfac _
  obtain ⟨s, hsp, hs, hr⟩ := remaining_pair data spectral hp hp5 h3 h5
  have ha : a*2 ≤ 2*p := calc
    a*2 ≤ a*b := Nat.mul_le_mul_left a hb.two_le
    _ = 2*p-q := hfac.symm
    _ ≤ 2*p := Nat.sub_le _ _
  exact ⟨s, hsp, hs, by rw [hr.minFac_eq]; omega⟩

end OMA.R_oeis_a078611_R3_H2_R1
