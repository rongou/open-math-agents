import OMAReductions.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1

section

namespace Erdos955.Window
open Filter Topology

theorem clipped_window_tendsto (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => max (ε x) (1/Real.log (Real.log x))) atTop (𝓝 0) := by
  have c : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have l := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp c)
  have t := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp l
  simpa [Function.comp_def,one_div] using hε.max t

end Erdos955.Window

end

section

namespace Erdos955.Window
open Filter Topology

/-- Powers x^t of a natural argument tend to infinity for fixed t>0. -/
theorem window_power_at_top {t : ℝ} (ht : 0<t) :
    Tendsto (fun x : ℕ => (x:ℝ)^t) atTop atTop := by
  have cast : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := Real.tendsto_log_atTop.comp cast
  have lim := Real.tendsto_exp_atTop.comp ((tendsto_mul_const_atTop_of_pos ht).mpr lg)
  apply lim.congr'
  filter_upwards [cast.eventually_gt_atTop (0:ℝ)] with x hx
  exact (Real.rpow_def_of_pos hx t).symm

/-- For fixed cutoffs, all finite-x losses disappear. A collects the smooth-part
and large-factor exceptions, B the strip cost, and w is its limiting width. -/
theorem window_large_x_budget {t A B w δ : ℝ} (ht : 0<t) (gap : A+B*w<δ)
    (h : ℕ → ℝ) (small : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)^(9/10:ℝ) + A*x + x/(⌊(x:ℝ)^t⌋₊:ℝ)
      + B*x*(1/Real.log x+h x+w) ≤ δ*x := by
  have cast : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logInv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (Real.tendsto_log_atTop.comp cast)
  have lo := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (window_power_at_top (by norm_num : (0:ℝ)<1/10))
  have square := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp
    (cast.comp (tendsto_nat_floor_atTop.comp (window_power_at_top ht)))
  have tail : Tendsto (fun x : ℕ => ((x:ℝ)^(1/10:ℝ))⁻¹ + A + ((⌊(x:ℝ)^t⌋₊:ℝ))⁻¹ +
    B * (1/Real.log x+h x+w)) atTop (𝓝 (A+B*w)) := by
    simpa [Function.comp_def,one_div] using
      (((lo.add (tendsto_const_nhds (x:=A))).add square).add
        ((tendsto_const_nhds (x:=B)).mul ((logInv.add small).add (tendsto_const_nhds (x:=w)))))
  filter_upwards [tail.eventually_lt_const gap,cast.eventually_gt_atTop (0:ℝ)] with x hx pos
  have scaled := mul_le_mul_of_nonneg_right hx.le pos.le
  have eq : ((x:ℝ)^(1/10:ℝ))⁻¹ * x = (x:ℝ)^(9/10:ℝ) := by
    rw [←Real.rpow_neg pos.le]
    conv_lhs => rhs; rw [←Real.rpow_one (x:ℝ)]
    rw [←Real.rpow_add pos]
    norm_num
  calc _ = (((x:ℝ)^(1/10:ℝ))⁻¹ + A + ((⌊(x:ℝ)^t⌋₊:ℝ))⁻¹ +
      B * (1/Real.log x+h x+w)) * x := by rw [←eq]; ring
       _ ≤ _ := scaled

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset

/-- Compare prime valuations of factorials without asymptotic constants. -/
lemma factorial_valuation_compare {p Y : ℕ} (hp : p.Prime) (hY : p ≤ Y) (X : ℕ) :
    Y * X.factorial.factorization p ≤ 4 * X * Y.factorial.factorization p := by
  let v := X.factorial.factorization p
  let w := Y.factorial.factorization p
  have lower : Y/p ≤ w := by
    dsimp [w]
    rw [Nat.factorization_factorial hp (show Nat.log p Y < Nat.log p Y + 2 by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p Y + 2) := mem_Ico.mpr (by omega)
    simpa using (single_le_sum (f := fun i => Y/p^i) (fun i _ => Nat.zero_le _) hmem)
  have hq : 1 ≤ Y/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
  have hmod := Nat.mod_lt Y hp.pos
  have heq := Nat.mod_add_div Y p
  have hmul : p ≤ p * (Y/p) := by simpa using Nat.mul_le_mul_left p hq
  have ybound : Y ≤ 2*w*p := by
    calc
      Y ≤ 2*(Y/p)*p := by rw [Nat.mul_assoc, Nat.mul_comm (Y/p) p]; omega
      _ ≤ 2*w*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lower)
  have ub : v*(p-1) ≤ X :=
    (Nat.mul_le_mul_right _ (Nat.factorization_factorial_le_div_pred hp X)).trans (Nat.div_mul_le_self ..)
  have pbound : p*v ≤ 2*X := by
    have htwo := hp.two_le
    calc
      p*v ≤ (2*(p-1))*v := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(v*(p-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 ub
  calc
    Y*v ≤ (2*w*p)*v := Nat.mul_le_mul_right _ ybound
    _ = (2*w)*(p*v) := Nat.mul_assoc .. 
    _ ≤ (2*w)*(2*X) := Nat.mul_le_mul_left _ pbound
    _ = _ := by ring

/-- The logarithmic mass of the prime factors at most Y, counted with multiplicity. -/
noncomputable def smallPrimeLog (Y n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 Y).filter Nat.Prime, (n.factorization p : ℝ) * Real.log p

lemma smallPrimeLog_nonneg (Y n : ℕ) : 0 ≤ smallPrimeLog Y n := by
  apply sum_nonneg
  intro p hp
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1))

lemma smallPrimeLog_le_log (Y n : ℕ) : smallPrimeLog Y n ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  let f := fun p : ℕ => (n.factorization p : ℝ) * Real.log p
  let S := (Icc 1 Y).filter Nat.Prime
  change ∑ p ∈ S, f p ≤ ∑ p ∈ n.factorization.support, f p
  calc
    _ = ∑ p ∈ S ∩ n.factorization.support, f p := by
      symm
      apply sum_subset (inter_subset_left ..)
      intro p hp hout
      have hnot : p ∉ n.factorization.support := fun hm => hout (mem_inter.mpr ⟨hp, hm⟩)
      simp [f, Finsupp.notMem_support_iff.mp hnot]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (by
      intro p hp _
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)))

lemma smallPrimeLog_sum (Y X : ℕ) :
    ∑ n ∈ Icc 1 X, smallPrimeLog Y n = smallPrimeLog Y X.factorial := by
  unfold smallPrimeLog
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul, ← Nat.cast_sum]
  congr 2
  rw [← Nat.factorization_prod_apply (fun n (hn : n ∈ Icc 1 X) =>
    show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1)]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]

lemma smallPrimeLog_first_moment {Y : ℕ} (hY : 0 < Y) (X : ℕ) :
    ∑ n ∈ Icc 1 X, smallPrimeLog Y n ≤ 4 * X * Real.log Y := by
  rw [smallPrimeLog_sum]
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hY : (0:ℝ) < Y)).mp
  have hfact : Real.log (Y.factorial : ℝ) ≤ Y * Real.log Y := by
    have h := Real.log_le_log (Nat.cast_pos.mpr Y.factorial_pos)
      (show (Y.factorial : ℝ) ≤ (Y : ℝ)^Y by exact_mod_cast Y.factorial_le_pow)
    simpa using h
  calc
    (Y : ℝ) * smallPrimeLog Y X.factorial ≤ (4*X) * smallPrimeLog Y Y.factorial := by
      simp only [smallPrimeLog, mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
      have h := factorial_valuation_compare hprime (mem_Icc.mp hpI).2 X
      have hreal : (Y : ℝ) * X.factorial.factorization p ≤ 4*X*(Y.factorial.factorization p : ℝ) := by exact_mod_cast h
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hreal (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
    _ ≤ (4*X) * (Y * Real.log Y) := mul_le_mul_of_nonneg_left
      ((smallPrimeLog_le_log Y _).trans hfact) (by positivity)
    _ = _ := by ring

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset
open scoped Classical

lemma smooth_divisor_log_le {s n Y : ℕ} (hn : 0 < n) (hdiv : s ∣ n)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ s → p ≤ Y) :
    Real.log s ≤ smallPrimeLog Y n := by
  have hs := Nat.pos_of_dvd_of_pos hdiv hn
  have le := (Nat.factorization_le_iff_dvd hs.ne' hn.ne').mpr hdiv
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, smallPrimeLog]
  let S := (Icc 1 Y).filter Nat.Prime
  have sub : s.factorization.support ⊆ S := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.one_lt.le,
      hsmooth p prime (Nat.dvd_of_mem_primeFactors hp)⟩, prime⟩
  calc
    _ ≤ ∑ p ∈ s.factorization.support, (n.factorization p : ℝ) * Real.log p := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le p))
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by
      intro p hp _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1)))

lemma smooth_divisor_tail (X Y : ℕ) (L : ℝ) (hY : 0 < Y) (E : Finset ℕ)
    (member : ∀ n ∈ E, n ∈ Icc 1 X ∧ ∃ s : ℕ, s ∣ n ∧ L ≤ Real.log s ∧
        ∀ p : ℕ, p.Prime → p ∣ s → p ≤ Y) :
    (E.card : ℝ)*L ≤ 4*X*Real.log Y := by
  calc
    _ = ∑ _n ∈ E, L := by simp
    _ ≤ ∑ n ∈ E, smallPrimeLog Y n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hx,s,hdiv,hl,hp⟩ := member n hn
      exact hl.trans (smooth_divisor_log_le (mem_Icc.mp hx).1 hdiv hp)
    _ ≤ ∑ n ∈ Icc 1 X, smallPrimeLog Y n := sum_le_sum_of_subset_of_nonneg
      (fun n hn => (member n hn).1) (fun n _ _ => smallPrimeLog_nonneg Y n)
    _ ≤ _ := smallPrimeLog_first_moment hY X

/-- A form that composes with any exceptional set of integers. Integers admitting a
divisor exceeding X^v, all of whose prime factors are at most X^u, have density ≤4u/v. -/
theorem smooth_divisor_power_tail (X : ℕ) (hx : 1 < X) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (E : Finset ℕ) (member : ∀ n ∈ E, n ∈ Icc 1 X ∧ ∃ s : ℕ, s ∣ n ∧
      (X : ℝ)^v ≤ s ∧ ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) ≤ (X : ℝ)^u) :
    (E.card : ℝ) ≤ (4*u/v)*X := by
  have hxR : (1 : ℝ) < X := by exact_mod_cast hx
  let Y := ⌊(X : ℝ)^u⌋₊
  have hY : 0 < Y := Nat.le_floor (by simpa using Real.one_le_rpow hxR.le hu)
  have hxpos : (0 : ℝ) < X := by linarith
  have hlog := Real.log_pos hxR
  have hh : (E.card : ℝ)*(v*Real.log X) ≤ 4*X*Real.log Y := by
    apply smooth_divisor_tail X Y _ hY E
    intro n hn
    obtain ⟨hI,s,hd,hbig,hp⟩ := member n hn
    refine ⟨hI,s,hd,?_,fun p hp' hps => Nat.le_floor (hp p hp' hps)⟩
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hbig
    simpa [Real.log_rpow hxpos, mul_comm] using h
  have hylog : Real.log Y ≤ u*Real.log X := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hY) (Nat.floor_le (Real.rpow_nonneg hxpos.le u))
    simpa [Real.log_rpow hxpos, mul_comm] using h
  apply (mul_le_mul_iff_left₀ (mul_pos hv hlog)).mp
  calc
    (E.card : ℝ) * (v*Real.log X) ≤ 4*X*(u*Real.log X) :=
      hh.trans (mul_le_mul_of_nonneg_left hylog (by positivity))
    _ = _ := by field_simp

end Erdos955.Window

end

section

namespace Erdos955.PPT

/-- A positive powerful number has a square divisor whose square root is at
least its cube root. Take half of each prime exponent, rounded down. -/
theorem powerful_square_divisor {q : ℕ} (hq : 0 < q)
    (powerful : ∀ p : ℕ, p.Prime → p ∣ q → p ^ 2 ∣ q) :
    ∃ t : ℕ, t ^ 2 ∣ q ∧ q ≤ t ^ 3 := by
  let t := ∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2)
  have repr := Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hq)
  refine ⟨t, ?_, ?_⟩
  · have div : t ^ 2 ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      change (∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2)) ^ 2 ∣ _
      rw [← Finset.prod_pow]
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      rw [← pow_mul]
      apply pow_dvd_pow
      omega
    simpa only [← repr] using div
  · calc
      q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := repr
      _ ≤ ∏ p ∈ q.primeFactors, (p ^ (q.factorization p / 2)) ^ 3 := by
        apply Finset.prod_le_prod'
        intro p hp
        have pp := Nat.prime_of_mem_primeFactors hp
        have he := (pp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hq)).1
          (powerful p pp (Nat.dvd_of_mem_primeFactors hp))
        rw [← pow_mul]
        exact Nat.pow_le_pow_right pp.pos (by omega)
      _ = t ^ 3 := Finset.prod_pow ..

end Erdos955.PPT

end

section

namespace Erdos955.PPT

/-- The square-multiple count at k+1 fits inside the drop between the counts of
multiples of k and k+1. This version works with floors throughout. -/
theorem square_quotient_step (N k : ℕ) (hk : 0 < k) :
    N / (k + 1) ^ 2 + N / (k + 1) ≤ N / k := by
  apply (Nat.le_div_iff_mul_le hk).2
  have small : N / (k + 1) ^ 2 * k ≤ N / (k + 1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans (Nat.div_mul_le_self ..)
  calc
    (N / (k + 1) ^ 2 + N / (k + 1)) * k =
        N / (k + 1) ^ 2 * k + N / (k + 1) * k := Nat.add_mul ..
    _ ≤ N / (k + 1) + N / (k + 1) * k := Nat.add_le_add_right small _
    _ = N / (k + 1) * (k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ N := Nat.div_mul_le_self ..

/-- Sum the integer majorants over a finite interval of square divisors. -/
theorem square_quotient_sum (N U r : ℕ) (hU : 0 < U) :
    (∑ i ∈ Finset.range r, N / (U + i + 1) ^ 2) + N / (U + r) ≤ N / U := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.add_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step N (U+r) (by omega)) _).trans ih

theorem square_divisor_union_bound {N U : ℕ} (hU : 0 < U) (S : Finset ℕ)
    (member : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ∃ t, U < t ∧ t ^ 2 ∣ n) :
    S.card ≤ N / U := by
  let A (i : ℕ) := (Finset.Ioc 0 N).filter fun n => (U + i + 1) ^ 2 ∣ n
  have sub : S ⊆ (Finset.range N).biUnion A := by
    intro n hn
    obtain ⟨pos,hi,t,ht,hd⟩ := member n hn
    have htn := (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans (Nat.le_of_dvd pos hd)
    let i := t - (U + 1)
    have hsum : U + i + 1 = t := by dsimp [i]; omega
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_range.mpr (by dsimp [i]; omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pos,hi⟩, hsum.symm ▸ hd⟩
  have sizes (i : ℕ) : (A i).card = N / (U + i + 1) ^ 2 :=
    Nat.Ioc_filter_dvd_card_eq_div ..
  calc
    S.card ≤ ((Finset.range N).biUnion A).card := Finset.card_le_card sub
    _ ≤ ∑ i ∈ Finset.range N, (A i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range N, N / (U + i + 1) ^ 2 := Finset.sum_congr rfl fun i _ => sizes i
    _ ≤ N / U := (Nat.le_add_right ..).trans (square_quotient_sum N U N hU)

/-- A positive multiple of a powerful divisor q > U³ has a square divisor t²
with t > U, so there are at most floor(N/U) such numbers up to N. -/
theorem powerful_divisor_union_bound {N U : ℕ} (hU : 0 < U) (S : Finset ℕ)
    (member : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ ∃ q, U ^ 3 < q ∧ q ∣ n ∧
      ∀ p : ℕ, p.Prime → p ∣ q → p ^ 2 ∣ q) :
    S.card ≤ N / U := by
  apply square_divisor_union_bound hU S
  intro n hn
  obtain ⟨pos,hi,q,hq,hd,hpow⟩ := member n hn
  obtain ⟨t,ht,hcube⟩ := powerful_square_divisor (Nat.zero_lt_of_lt hq) hpow
  have large : U < t := by
    by_cases h : U < t
    · exact h
    have rev := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 3
    omega
  exact ⟨pos,hi,t,large,dvd_trans ht hd⟩

end Erdos955.PPT

end

section

namespace Erdos955.Window
open Finset

/-- The product of the full prime-power factors with prime base at most `Y`. -/
noncomputable def primeSmoothPart (n : ℕ) (Y : ℝ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y), p ^ n.factorization p

def isSmoothAt (s : ℕ) (Y : ℝ) : Prop := ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) ≤ Y

theorem primeSmoothPart_dvd {n : ℕ} (hn : n ≠ 0) (Y : ℝ) : primeSmoothPart n Y ∣ n := by
  nth_rw 2 [Nat.prod_primeFactors_pow_factorization hn]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem primeSmoothPart_isSmooth (n : ℕ) (Y : ℝ) : isSmoothAt (primeSmoothPart n Y) Y := by
  intro p hp hdiv
  obtain ⟨q, hq, hpow⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  obtain ⟨hq, hsmall⟩ := mem_filter.mp hq
  exact ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp
    (hp.dvd_of_dvd_pow hpow)) ▸ hsmall

/-- The complement of the smooth part is squarefree if the large prime squares
are absent. Its support is precisely the large primes of the integer. -/
theorem smooth_mul_large {r n : ℕ} {T : ℝ} (hn : n ≠ 0) (hr : r ∣ n)
    (hsq : ∀ p : ℕ, p.Prime → T < (p : ℝ) → ¬p ^ 2 ∣ n) :
    r = primeSmoothPart r T * ∏ p ∈ r.primeFactors.filter (fun p : ℕ => T < (p : ℝ)), p := by
  have hr0 := (Nat.pos_of_dvd_of_pos hr (Nat.pos_of_ne_zero hn)).ne'
  calc
    r = ∏ p ∈ r.primeFactors, p ^ r.factorization p := Nat.prod_primeFactors_pow_factorization hr0
    _ = primeSmoothPart r T * ∏ p ∈ r.primeFactors.filter (fun p : ℕ => T < (p : ℝ)), p ^ r.factorization p := by
      simpa only [primeSmoothPart, not_le] using (prod_filter_mul_prod_filter_not r.primeFactors
        (fun p : ℕ => (p : ℝ) ≤ T) (fun p => p ^ r.factorization p)).symm
    _ = _ := by
      congr 1
      apply prod_congr rfl
      intro p hp
      obtain ⟨hp,hbig⟩ := mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpos := hprime.factorization_pos_of_dvd hr0 (Nat.dvd_of_mem_primeFactors hp)
      have hlt : ¬2 ≤ r.factorization p := fun h =>
        hsq p hprime hbig (((hprime.pow_dvd_iff_le_factorization hr0).mpr h).trans hr)
      simp [show r.factorization p = 1 by omega]

private theorem TwoPrimeRepresentation_exists_large_prime {r n : ℕ} {C E : ℝ} (hr : r ∣ n) (hlarge : E < (r : ℝ))
    (hsmall : ∀ s : ℕ, s ∣ n → isSmoothAt s C → (s : ℝ) ≤ E) :
    ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ C < (p : ℝ) := by
  by_contra! h
  exact hlarge.not_ge (hsmall r hr (fun p hp hd => h p hp hd))

/-- Encode a divisor in the window using one large prime from each complementary
factor and a subset of the large prime divisors of the remaining integer. -/
theorem two_prime_representation {n d e : ℕ} (hn : 0 < n) (hde : n = d * e)
    {C T E S : ℝ} (hd : E < (d : ℝ)) (he : E < (e : ℝ))
    (hcoarse : ∀ s : ℕ, s ∣ n → isSmoothAt s C → (s : ℝ) ≤ E)
    (hfine : ∀ s : ℕ, s ∣ n → isSmoothAt s T → (s : ℝ) ≤ S)
    (hsq : ∀ p : ℕ, p.Prime → T < (p : ℝ) → ¬p^2 ∣ n) :
    ∃ (m p q s : ℕ) (U : Finset ℕ), n = m * p * q ∧ 0 < m ∧
      p.Prime ∧ C < (p : ℝ) ∧ q.Prime ∧ C < (q : ℝ) ∧
      U ⊆ m.primeFactors.filter (fun r : ℕ => T < (r : ℝ)) ∧
      0 < s ∧ s ∣ n ∧ (s : ℝ) ≤ S ∧ d = p * s * ∏ r ∈ U, r := by
  have hdn : d ∣ n := hde ▸ dvd_mul_right _ _
  have hen : e ∣ n := hde ▸ dvd_mul_left _ _
  obtain ⟨p,hp,⟨u,hu⟩,hCp⟩ := TwoPrimeRepresentation_exists_large_prime hdn hd hcoarse
  obtain ⟨q,hq,⟨v,hv⟩,hCq⟩ := TwoPrimeRepresentation_exists_large_prime hen he hcoarse
  have hun : u ∣ n := (show u ∣ d from hu ▸ dvd_mul_left _ _).trans hdn
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hun hn
  have hrepr : n = (u*v)*p*q := by rw [hde, hu, hv]; ac_rfl
  have hm : 0 < u*v := Nat.pos_of_dvd_of_pos
    (show u*v ∣ n by rw [hrepr]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hn
  let U := u.primeFactors.filter (fun r : ℕ => T < (r : ℝ))
  have hsu := primeSmoothPart_dvd hu0.ne' T
  refine ⟨u*v, p, q, primeSmoothPart u T, U, hrepr, hm, hp, hCp, hq, hCq,
    ?_, Nat.pos_of_dvd_of_pos hsu hu0, hsu.trans hun,
    hfine _ (hsu.trans hun) (primeSmoothPart_isSmooth u T), ?_⟩
  · exact filter_subset_filter _ (Nat.primeFactors_mono (dvd_mul_right _ _) hm.ne')
  · calc d = p*u := hu
         _ = p*(primeSmoothPart u T * ∏ r ∈ U, r) := congrArg (p * ·) (smooth_mul_large hn.ne' hun hsq)
         _ = _ := (mul_assoc ..).symm

end Erdos955.Window

end

section

namespace Erdos955.Window
open scoped Classical

def retained (x : ℕ) (c t : ℝ) (n : ℕ) : Prop :=
  (x : ℝ)^(9/10 : ℝ) < n ∧
  (∀ s : ℕ, s ∣ n → isSmoothAt s ((x : ℝ)^c) → (s : ℝ) ≤ (x : ℝ)^(1/4 : ℝ)) ∧
  (∀ s : ℕ, s ∣ n → isSmoothAt s ((x : ℝ)^t) → (s : ℝ) ≤ (x : ℝ)^(t^(99/100 : ℝ))) ∧
  (∀ p : ℕ, p.Prime → (x : ℝ)^t < p → ¬ p^2 ∣ n) ∧
  ((n.primeFactors.filter (fun p : ℕ => (x : ℝ)^t < (p : ℝ))).card : ℝ) <
    (142/100:ℝ)*Real.log (1/t)

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset
open scoped Classical

/-- Quantitative decomposition into the five exceptional classes and the retained set. -/
theorem discard_window_exceptions (x : ℕ) (hx : 1 < x) {c t M G : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (W : Finset ℕ) (hW : W ⊆ Icc 1 x)
    (hmany : ∀ E : Finset ℕ, (∀ n ∈ E, n ∈ Icc 1 x ∧
        (142/100:ℝ)*Real.log (1/t) ≤ ((n.primeFactors.filter (fun p : ℕ => (x : ℝ)^t < (p : ℝ))).card : ℝ)) →
        (E.card : ℝ) ≤ M)
    (hgood : ∀ E : Finset ℕ, E ⊆ W → (∀ n ∈ E, retained x c t n) → (E.card : ℝ) ≤ G) :
    (W.card : ℝ) ≤ (x : ℝ)^(9/10:ℝ) + (16*c)*x + (4*t/t^(99/100:ℝ))*x +
      x/(⌊(x:ℝ)^t⌋₊ : ℝ) + M + G := by
  classical
  let S := W.filter (fun n : ℕ => (n : ℝ) ≤ (x : ℝ)^(9/10 : ℝ))
  let C := W.filter (fun n : ℕ => ∃ s : ℕ, s∣n ∧ isSmoothAt s ((x:ℝ)^c) ∧ (x:ℝ)^(1/4:ℝ) < s)
  let F := W.filter (fun n : ℕ => ∃ s : ℕ, s∣n ∧ isSmoothAt s ((x:ℝ)^t) ∧ (x:ℝ)^(t^(99/100:ℝ)) < s)
  let Q := W.filter (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ (x:ℝ)^t < p ∧ p^2 ∣ n)
  let H := W.filter (fun n : ℕ => (142/100:ℝ)*Real.log (1/t) ≤
    ((n.primeFactors.filter (fun p : ℕ => (x:ℝ)^t < (p : ℝ))).card : ℝ))
  let R := W.filter (retained x c t)
  have sub : W ⊆ ((((S ∪ C) ∪ F) ∪ Q) ∪ H) ∪ R := by
    intro n hn
    simp only [S,C,F,Q,H,R,mem_union,mem_filter,hn,true_and]
    by_cases hs : (n:ℝ) ≤ (x:ℝ)^(9/10:ℝ)
    · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs)))))
    by_cases hc' : ∃ s : ℕ, s∣n ∧ isSmoothAt s ((x:ℝ)^c) ∧ (x:ℝ)^(1/4:ℝ) < s
    · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc')))))
    by_cases hf : ∃ s : ℕ, s∣n ∧ isSmoothAt s ((x:ℝ)^t) ∧ (x:ℝ)^(t^(99/100:ℝ)) < s
    · exact (Or.inl (Or.inl (Or.inl (Or.inr hf))))
    by_cases hq : ∃ p : ℕ, p.Prime ∧ (x:ℝ)^t < p ∧ p^2 ∣ n
    · exact (Or.inl (Or.inl (Or.inr hq)))
    by_cases hh : (142/100:ℝ)*Real.log (1/t) ≤ ((n.primeFactors.filter (fun p : ℕ => (x:ℝ)^t < (p : ℝ))).card : ℝ)
    · exact (Or.inl (Or.inr hh))
    right
    exact ⟨lt_of_not_ge hs,fun s hd hv => le_of_not_gt (fun hg => hc' ⟨s,hd,hv,hg⟩),
      fun s hd hv => le_of_not_gt (fun hg => hf ⟨s,hd,hv,hg⟩),
      fun p hp hpt hp2 => hq ⟨p,hp,hpt,hp2⟩,lt_of_not_ge hh⟩
  have total : W.card ≤ S.card + C.card + F.card + Q.card + H.card + R.card := by
    have h0 := card_le_card sub
    have h1 := card_union_le S C
    have h2 := card_union_le (S ∪ C) F
    have h3 := card_union_le ((S ∪ C) ∪ F) Q
    have h4 := card_union_le (((S ∪ C) ∪ F) ∪ Q) H
    have h5 := card_union_le ((((S ∪ C) ∪ F) ∪ Q) ∪ H) R
    omega
  have hS : (S.card : ℝ) ≤ (x : ℝ)^(9/10:ℝ) := by
    have hs : S ⊆ Icc 1 ⌊(x:ℝ)^(9/10:ℝ)⌋₊ := fun n hn =>
      mem_Icc.mpr ⟨(mem_Icc.mp (hW (mem_filter.mp hn).1)).1, Nat.le_floor (mem_filter.mp hn).2⟩
    have hnat := card_le_card hs
    simp at hnat
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have hC : (C.card : ℝ) ≤ (16*c)*x := by
    have bound := smooth_divisor_power_tail x hx hc (show 0 < (1/4:ℝ) by norm_num) C
    apply le_trans (bound ?_)
    · apply le_of_eq; ring
    · intro n hn
      obtain ⟨hw,s,hd,sm,hi⟩ := mem_filter.mp hn
      exact ⟨hW hw,s,hd,hi.le,sm⟩
  have hF : (F.card : ℝ) ≤ (4*t/t^(99/100:ℝ))*x := by
    apply smooth_divisor_power_tail x hx ht.le (Real.rpow_pos_of_pos ht _)
    intro n hn
    obtain ⟨hw,s,hd,sm,hi⟩ := mem_filter.mp hn
    exact ⟨hW hw,s,hd,hi.le,sm⟩
  have hX : (1:ℝ) ≤ x := by exact_mod_cast hx.le
  have hy : 0 < ⌊(x:ℝ)^t⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow hX ht.le)
  have hQ : (Q.card : ℝ) ≤ x/(⌊(x:ℝ)^t⌋₊ : ℝ) := by
    have hsq := Erdos955.PPT.square_divisor_union_bound hy Q (by
      intro n hn
      obtain ⟨hw,p,_,hpt,hpn⟩ := mem_filter.mp hn
      have hpos := (mem_Icc.mp (hW hw))
      refine ⟨hpos.1,hpos.2,p,?_,hpn⟩
      exact Nat.floor_lt (Real.rpow_nonneg (by positivity) _) |>.mpr hpt)
    apply (le_div_iff₀ (Nat.cast_pos.mpr hy)).mpr
    exact_mod_cast ((Nat.le_div_iff_mul_le hy).mp hsq)
  have hH := hmany H (fun n hn => ⟨hW (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have hR := hgood R (filter_subset _ _) (fun n hn => (mem_filter.mp hn).2)
  have treal : (W.card : ℝ) ≤ S.card+C.card+F.card+Q.card+H.card+R.card := by exact_mod_cast total
  linarith

end Erdos955.Window

end

section

namespace Erdos955.Window
open Filter Topology

/-- The number of large-prime subsets grows more slowly than the reciprocal of
the precision x^(t^0.99) used to truncate small prime factors. -/
theorem parameter_exponent_positive : (0:ℝ) < 99/100 - (142/100)*Real.log 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := 139/200) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hsum
  have h2 : (2:ℝ) < Real.exp (139/200) := by linarith
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<2) h2
  rw [Real.log_exp] at h
  linarith

/-- First choose the coarse cutoff c, then the finer t. All coefficients are
arbitrary and the x-dependent floors and logarithmic terms may be sent to zero afterwards. -/
theorem window_parameter_selection (Kcoarse Kfine Kgood δ : ℝ) (hδ : 0<δ) :
    ∃ c t : ℝ, 0<c ∧ c<1/10 ∧ 0<t ∧ t<c ∧
      Kcoarse*c + Kfine*t^(1-99/100:ℝ) + Real.exp (1/100-Real.log (1/t)/10000)
      + (Kgood/c^2)*(2:ℝ)^((142/100)*Real.log (1/t))*t^(99/100:ℝ) < δ := by
  have dec (h : ℝ) (pos : 0<h) :
      Tendsto (fun L : ℝ => Real.exp (-L*h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos pos).mpr tendsto_neg_atTop_atBot)
  have de : Tendsto (fun v : ℝ => Real.exp (-v)) atTop (𝓝 0) := by simpa using dec 1 zero_lt_one
  have dc : Tendsto (fun v : ℝ => Kcoarse*Real.exp (-v)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=Kcoarse)).mul de
  obtain ⟨j,hcj,hsize⟩ := ((de.eventually_lt_const (by norm_num : (0:ℝ)<1/10)).and
    (dc.eventually_lt_const (show (0:ℝ)<δ/2 by linarith))).exists
  let c := Real.exp (-j)
  have hc : 0<c := Real.exp_pos _
  have limit : Tendsto (fun L : ℝ =>
      Kcoarse*c + Kfine*Real.exp (-L*(1-99/100)) + Real.exp (1/100)*Real.exp (-L*(1/10000)) +
      (Kgood/c^2)*Real.exp (-L*(99/100-(142/100)*Real.log 2))) atTop (𝓝 (Kcoarse*c)) := by
    simpa using (((tendsto_const_nhds (x:=Kcoarse*c)).add
      ((tendsto_const_nhds (x:=Kfine)).mul (dec (1-99/100) (by norm_num)))).add
      ((tendsto_const_nhds (x:=Real.exp (1/100))).mul (dec (1/10000) (by norm_num)))).add
      ((tendsto_const_nhds (x:=Kgood/c^2)).mul (dec _ parameter_exponent_positive))
  have less : Kcoarse*c < δ := by
    change Kcoarse * Real.exp (-j) < δ
    linarith
  obtain ⟨L,ht,hr⟩ := ((de.eventually_lt_const hc).and (limit.eventually_lt_const less)).exists
  let t := Real.exp (-L)
  refine ⟨c,t,hc,hcj,Real.exp_pos _,ht,?_⟩
  have invlog : Real.log (1/t)=L := by simp [one_div,t]
  have fine (z : ℝ) : t^z = Real.exp (-L*z) := (Real.exp_mul _ _).symm
  have relevant : (2:ℝ)^((142/100)*L) * t^(99/100:ℝ)
      = Real.exp (-L*(99/100-(142/100)*Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),fine,←Real.exp_add]
    congr 1
    ring
  rw [invlog,mul_assoc (Kgood/c^2),relevant,fine,
    show 1/100-L/10000 = 1/100+(-L)*(1/10000) by ring,Real.exp_add]
  exact hr

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset
open scoped BigOperators

/-- Counting multiples of squarefree products gives the exponential moment for the
number of distinct prime factors selected from an arbitrary finite set of primes. -/
theorem prime_factor_moment (x : ℕ) (P : Finset ℕ) (prime : ∀ p∈P, p.Prime)
    (s : ℝ) (hs : 0 ≤ s) :
    ∑ n ∈ Ioc 0 x, (1+s)^(P.filter (fun p => p∣n)).card
      ≤ x * ∏ p∈P, (1+s/p) := by
  classical
  let ω (n : ℕ) := (P.filter (fun p => p∣n)).card
  let g (T : Finset ℕ) := ∏ p∈T, p
  have repr (n : ℕ) (hn : n ∈ Ioc 0 x) : (1+s)^ω n =
      ∑ T ∈ P.powerset, (if g T∣n then s^T.card else 0) := by
    let Q := P.filter (fun p => p∣n)
    have hp (T : Finset ℕ) (hT : T⊆P) : g T∣n ↔ T⊆Q := by
      constructor
      · intro h p hp
        exact mem_filter.mpr ⟨hT hp,(dvd_prod_of_mem (fun i => i) hp).trans h⟩
      · intro h
        have hsub : T⊆n.primeFactors :=
          fun p hp => Nat.mem_primeFactors.mpr ⟨prime _ (hT hp),(mem_filter.mp (h hp)).2,
            (mem_Ioc.mp hn).1.ne'⟩
        exact (prod_dvd_prod_of_subset _ _ _ hsub).trans n.prod_primeFactors_dvd
    have powers : P.powerset.filter (fun T => g T∣n) = Q.powerset := by
      ext T
      simp only [mem_filter,mem_powerset]
      constructor
      · exact fun h => (hp T h.1).mp h.2
      · exact fun h => ⟨h.trans (filter_subset ..),(hp T (h.trans (filter_subset ..))).mpr h⟩
    rw [← sum_filter,powers]
    simpa [Q,ω] using (prod_one_add (f:=fun _ : ℕ => s) Q)
  calc
    _ = ∑ n ∈ Ioc 0 x, ∑ T ∈ P.powerset, if g T∣n then s^T.card else 0 :=
      sum_congr rfl repr
    _ = ∑ T ∈ P.powerset, ∑ n ∈ Ioc 0 x, if g T∣n then s^T.card else 0 := sum_comm
    _ ≤ ∑ T ∈ P.powerset, (x : ℝ) * ∏ p∈T, s/p := by
      apply sum_le_sum
      intro T _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
      calc
        _ ≤ ((x:ℝ)/(g T)) * s^T.card :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (pow_nonneg hs _)
        _ = (x:ℝ) * ∏ p∈T, s/p := by
          rw [prod_div_distrib]; simp only [g,Nat.cast_prod,prod_const]; ring
    _ = _ := by rw [prod_one_add,mul_sum]

/-- An exponential-moment tail estimate with no covariance or floor error. -/
theorem prime_factor_tail (x : ℕ) (P : Finset ℕ) (prime : ∀ p∈P, p.Prime)
    (s L : ℝ) (hs : 0 < s) :
    ((Ioc 0 x).filter (fun n => L ≤ ((P.filter (fun p => p∣n)).card : ℝ))).card
        * (1+s)^L ≤ (x:ℝ) * Real.exp (s * ∑ p∈P, 1/(p:ℝ)) := by
  classical
  let A := (Ioc 0 x).filter (fun n => L ≤ ((P.filter (fun p => p∣n)).card : ℝ))
  let f (n : ℕ) := (1+s)^(P.filter (fun p => p∣n)).card
  calc
    _ = ∑ _n ∈ A, (1+s)^L := by simp [A]
    _ ≤ ∑ n ∈ A, f n := by
      apply sum_le_sum
      intro n hn
      simpa [f] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤1+s) (mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Ioc 0 x, f n := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun n _ _ => pow_nonneg (by linarith) _)
    _ ≤ (x:ℝ) * ∏ p∈P, (1+s/p) := prime_factor_moment x P prime s hs.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg x)
      rw [mul_sum,Real.exp_sum]
      apply Finset.prod_le_prod
      · exact fun p _ => by positivity
      · intro p _
        simpa [div_eq_mul_inv,add_comm] using Real.add_one_le_exp (s/(p:ℝ))

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset

/-- With prime mass at most 1.39 times L plus a constant, numbers having at least
1.42 times L selected prime factors have exponentially small relative size. -/
theorem rare_many_prime_factors (x : ℕ) (P : Finset ℕ) (prime : ∀ p∈P, p.Prime)
    (L K : ℝ) (hL : 0≤L) (mass : ∑ p∈P, 1/(p:ℝ) ≤ (139/100)*L+K) :
    (((Ioc 0 x).filter (fun n => (142/100 : ℝ)*L ≤ ((P.filter (fun p => p∣n)).card : ℝ))).card : ℝ)
      ≤ x * Real.exp (K/100-L/10000) := by
  let s : ℝ := 1/100
  have hs : 0<s := by norm_num [s]
  let A := (Ioc 0 x).filter (fun n => (142/100 : ℝ)*L ≤ ((P.filter (fun p => p∣n)).card : ℝ))
  change (A.card:ℝ) ≤ _
  have factor : (1+s)^((142/100 : ℝ)*L)=Real.exp (Real.log (1+s)*((142/100)*L)) :=
    Real.rpow_def_of_pos (by linarith) _
  have h := prime_factor_tail x P prime s ((142/100)*L) hs
  rw [factor] at h
  change (A.card:ℝ)*_≤_ at h
  have log_bound : (1/101:ℝ) ≤ Real.log (1+s) := by
    have e := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<(1+s)⁻¹)
    rw [Real.log_inv] at e
    norm_num [s] at e ⊢
    linarith
  have key : s * ∑ p∈P, 1/(p:ℝ) ≤
      (K/100-L/10000) + Real.log (1+s)*((142/100)*L) := by
    have q := mul_le_mul_of_nonneg_right log_bound (show 0≤(142/100:ℝ)*L by positivity)
    dsimp [s] at *
    linarith
  apply le_of_mul_le_mul_right (a := Real.exp (Real.log (1+s)*((142/100)*L)))
  · calc
      _ ≤ _ := h
      _ ≤ x * Real.exp ((K/100-L/10000) + Real.log (1+s)*((142/100)*L)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) (Nat.cast_nonneg x)
      _ = _ := by rw [Real.exp_add]; ring
  · exact Real.exp_pos _

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset

/-- Apply a reciprocal-prime interval bound to the prime factors of n above x^t.
The limiting parameter L is independent of x. -/
theorem large_factor_tail_of_reciprocal
    (Y0 : ℝ) (bound : ∀ Y Z : ℝ, Y0 ≤ Y → Y ≤ Z → ∀ P : Finset ℕ,
      (∀ p∈P, p.Prime ∧ Y<(p:ℝ) ∧ (p:ℝ)≤Z) →
      ∑ p∈P, 1/(p:ℝ) ≤ (139/100:ℝ) *
        (1/Real.log Z + (Real.log (Real.log Z)-Real.log (Real.log Y))))
    (x : ℕ) (t : ℝ) (hx : 1<(x:ℝ)) (hlog : 2≤Real.log (x:ℝ))
    (ht : 0<t) (ht1 : t≤1) (hY : Y0≤(x:ℝ)^t) (S : Finset ℕ)
    (member : ∀ n∈S, n∈Ioc 0 x ∧ (142/100:ℝ)*Real.log (1/t) ≤
       ((n.primeFactors.filter (fun p : ℕ => (x:ℝ)^t<(p:ℝ))).card : ℝ)) :
    (S.card:ℝ) ≤ x * Real.exp (1/100 - Real.log (1/t)/10000) := by
  classical
  let P := (Ioc 0 x).filter (fun p : ℕ => p.Prime ∧ (x:ℝ)^t<(p:ℝ))
  have prime : ∀ p∈P, p.Prime := fun _ hp => (mem_filter.mp hp).2.1
  have hX := (Real.rpow_le_rpow_of_exponent_le hx.le ht1).trans_eq (Real.rpow_one _)
  have hlogx := Real.log_pos hx
  have raw := bound ((x:ℝ)^t) x hY hX P (by
    intro p hp
    obtain ⟨h,hp,lt⟩ := mem_filter.mp hp
    exact ⟨hp,lt,by exact_mod_cast (mem_Ioc.mp h).2⟩)
  have mass : ∑ p∈P, 1/(p:ℝ) ≤ (139/100)*Real.log (1/t)+1 := by
    rw [Real.log_rpow (zero_lt_one.trans hx), Real.log_mul ht.ne' hlogx.ne'] at raw
    rw [one_div,Real.log_inv]
    have h := (div_le_one hlogx).mpr (show (139/100:ℝ)≤Real.log x by linarith)
    simp only [div_eq_mul_inv,one_mul] at raw h ⊢
    linarith
  have hL : 0≤Real.log (1/t) := Real.log_nonneg ((one_le_div ht).mpr ht1)
  have count := rare_many_prime_factors x P prime (Real.log (1/t)) 1 hL mass
  apply le_trans _ count
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,large⟩ := member n hn
  apply mem_filter.mpr
  refine ⟨hi,?_⟩
  have hn0 := (mem_Ioc.mp hi).1.ne'
  have eq : (P.filter (fun p => p∣n))=n.primeFactors.filter (fun p : ℕ => (x:ℝ)^t<(p:ℝ)) := by
    ext p
    simp only [P,mem_filter,mem_Ioc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,pr,lp⟩,d⟩
      exact ⟨⟨pr,d,hn0⟩,lp⟩
    · rintro ⟨⟨pr,d,_⟩,lp⟩
      exact ⟨⟨⟨pr.pos,(Nat.le_of_dvd (mem_Ioc.mp hi).1 d).trans (mem_Ioc.mp hi).2⟩,pr,lp⟩,d⟩
  rwa [eq]

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset Filter Topology
open scoped Classical

/-- Assemble the shrinking-window estimate from the prime reciprocal interval
estimate and the census of retained integers. -/
theorem window_endpoint
    (recip : ∃ Y0 : ℝ, ∀ Y Z : ℝ, Y0 ≤ Y → Y ≤ Z → ∀ P : Finset ℕ,
      (∀ p∈P, p.Prime ∧ Y<(p:ℝ) ∧ (p:ℝ)≤Z) →
      ∑ p∈P, 1/(p:ℝ) ≤ (139/100:ℝ) *
        (1/Real.log Z + (Real.log (Real.log Z)-Real.log (Real.log Y))))
    (count : ∀ c t : ℝ, 0 < c → c < 1/10 → 0 < t → t < c →
      ∀ᶠ x : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ 1/20 → ∀ E : Finset ℕ,
        E ⊆ (Icc 1 x).filter (fun n : ℕ => ∃ d ∈ n.divisors,
          (x : ℝ)^(1/2-h) < (d : ℝ) ∧ (d : ℝ) < (x : ℝ)^(1/2+h)) →
        (∀ n ∈ E, retained x c t n) →
        (E.card : ℝ) ≤ (4/c^2)*(2:ℝ)^((142/100)*Real.log (1/t))*x*
          (1/Real.log x+2*h+t^(99/100:ℝ))) :
    OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H1 := by
  intro ε hε δ hδ
  obtain ⟨c,t,hc,hc1,ht,htc,hgap⟩ := window_parameter_selection 16 4 4 δ hδ
  obtain ⟨Y0,hprime⟩ := recip
  let η := fun x : ℕ => max (ε x) (1/Real.log (Real.log x))
  let A := 16*c+4*t^(1-99/100:ℝ)+Real.exp (1/100-Real.log (1/t)/10000)
  let B := (4/c^2)*(2:ℝ)^((142/100)*Real.log (1/t))
  let w := t^(99/100:ℝ)
  have tend : Tendsto η atTop (𝓝 0) := clipped_window_tendsto ε hε
  have tend20 : Tendsto (fun x => 20*η x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (20:ℝ))).mul tend
  have budget := window_large_x_budget (A:=A) (B:=B) (w:=w) ht hgap _ tend20
  have cast : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logs := Real.tendsto_log_atTop.comp cast
  filter_upwards [budget, count c t hc hc1 ht htc, (window_power_at_top ht).eventually_ge_atTop Y0,
    eventually_gt_atTop (1 : ℕ), logs.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp logs).eventually_gt_atTop 0,
    tend.eventually_lt_const (show (0:ℝ)<1/200 by norm_num)] with x hbudget hcount hY hx hlog hll hcut
  have hη : 0 ≤ η x := (one_div_nonneg.mpr hll.le).trans (le_max_right ..)
  have hh : 10*η x ≤ 1/20 := by linarith
  let W := (Icc 1 x).filter (fun n : ℕ => ∃ d ∈ n.divisors,
    (x:ℝ)^(1/2-10*η x) < (d:ℝ) ∧ (d:ℝ) < (x:ℝ)^(1/2+10*η x))
  have hW : W ⊆ Icc 1 x := filter_subset _ _
  have big (E : Finset ℕ) (he : ∀ n ∈ E, n ∈ Icc 1 x ∧ (142/100:ℝ)*Real.log (1/t) ≤
          ((n.primeFactors.filter (fun p : ℕ => (x:ℝ)^t < (p:ℝ))).card : ℝ)) :
      (E.card:ℝ) ≤ x*Real.exp (1/100-Real.log (1/t)/10000) := by
    apply large_factor_tail_of_reciprocal Y0 hprime x t (by exact_mod_cast hx) hlog ht (by linarith) hY
    intro n hn
    obtain ⟨hi,hu⟩ := he n hn
    exact ⟨mem_Ioc.mpr (mem_Icc.mp hi),hu⟩
  have retainedBound := hcount (10*η x) (by positivity) hh
  have hfinite := discard_window_exceptions x hx hc.le ht W hW big retainedBound
  have hpower : 4*t/t^(99/100:ℝ) = 4*t^(1-99/100:ℝ) := by
    rw [Real.rpow_sub ht, Real.rpow_one]
    ring
  change (W.card:ℝ) ≤ δ*x
  apply hfinite.trans
  rw [hpower]
  change (x:ℝ)^(9/10:ℝ) + 16*c*x + 4*t^(1-99/100:ℝ)*x + x/(⌊(x:ℝ)^t⌋₊:ℝ) +
    x*Real.exp (1/100-Real.log (1/t)/10000) + B*x*(1/Real.log x+2*(10*η x)+w) ≤ δ*x
  convert hbudget using 1 <;> dsimp only [A] <;> ring

end Erdos955.Window

end

section

namespace Erdos955.PPT
open Finset

/-- The prime number bound's asymptotic coefficient `log 4` leaves room below 1.39. -/
theorem log_four_lt_prime_constant : Real.log 4 < (139 / 100 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := 139/200) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hsum
  have h2 : (2 : ℝ) < Real.exp (139 / 200) := by linarith
  have hlog := Real.log_lt_log (by norm_num : (0:ℝ) < 2) h2
  rw [Real.log_exp] at hlog
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num at *
  linarith

end Erdos955.PPT

end

section

namespace Erdos955.PPT
open Finset

/-- Replacing a divisor by any positive factor B does not change the logarithmic
width of its prime strip. The endpoints may be truncated by the lower cutoff. -/
theorem prime_reciprocal_strip_of_bound (Y0 : ℝ)
    (bound : ∀ Y Z : ℝ, Y0 ≤ Y → Y ≤ Z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ Z) →
      ∑ p ∈ P, (1 / (p : ℝ)) ≤ (139 / 100 : ℝ) *
        (1 / Real.log Z + (Real.log (Real.log Z) - Real.log (Real.log Y))))
    {x c α β B : ℝ} (hx : 1 < x) (hc : 0 < c) (hB : 0 < B) (hαβ : α ≤ β)
    (hY : Y0 ≤ x ^ c) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ x^c < (p : ℝ) ∧ x^α/B < p ∧ (p : ℝ) ≤ x^β/B) :
    ∑ p ∈ P, (1 / (p : ℝ)) ≤ (139 / 100 : ℝ) / c * (1/Real.log x + (β-α)) := by
  let Y := max (x ^ c) (x^α/B)
  let Z := x^β/B
  have hx0 := zero_lt_one.trans hx
  have hlx := Real.log_pos hx
  have hcL := mul_pos hc hlx
  have hy := (Real.rpow_pos_of_pos hx0 c).trans_le (le_max_left _ _ : x^c ≤ Y)
  have hcl : c*Real.log x ≤ Real.log Y := by
    simpa only [Real.log_rpow hx0] using Real.log_le_log (Real.rpow_pos_of_pos hx0 c) (le_max_left _ _ : x^c ≤ Y)
  obtain hnon | hnil := P.eq_empty_or_nonempty
  · rw [hnon, sum_empty]
    exact mul_nonneg (by positivity) (add_nonneg (by positivity) (sub_nonneg.mpr hαβ))
  obtain ⟨r,hr⟩ := hnil
  have hYZ := (max_lt ((hP r hr).2.1) ((hP r hr).2.2.1)).le.trans (hP r hr).2.2.2
  have hlog := Real.log_le_log hy hYZ
  have hlY := hcL.trans_le hcl
  have hlZ := hlY.trans_le hlog
  have hmass := bound Y Z (hY.trans (le_max_left ..)) hYZ P (by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hP p hp
    exact ⟨h1,max_lt h2 h3,h4⟩)
  have hlen : Real.log Z - Real.log Y ≤ (β-α)*Real.log x := by
    have ha := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hx0 α) hB) (le_max_right _ _ : x^α/B ≤ Y)
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 α).ne' hB.ne', Real.log_rpow hx0] at ha
    dsimp [Z]
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 β).ne' hB.ne', Real.log_rpow hx0]
    linarith only [ha]
  have hg := Real.log_le_sub_one_of_pos (div_pos hlZ hlY)
  rw [Real.log_div hlZ.ne' hlY.ne'] at hg
  have heq : Real.log Z / Real.log Y - 1 = (Real.log Z - Real.log Y)/Real.log Y := by field_simp
  rw [heq] at hg
  have hloglog : Real.log (Real.log Z) - Real.log (Real.log Y) ≤ (β-α)/c := by
    apply hg.trans
    calc _ ≤ (Real.log Z - Real.log Y)/(c*Real.log x) :=
             div_le_div_of_nonneg_left (sub_nonneg.mpr hlog) hcL hcl
         _ ≤ ((β-α)*Real.log x)/(c*Real.log x) := div_le_div_of_nonneg_right hlen hcL.le
         _ = _ := by field_simp
  have hinv := one_div_le_one_div_of_le hcL (hcl.trans hlog)
  calc _ ≤ _ := hmass
       _ ≤ (139/100 : ℝ) * (1/(c*Real.log x) + (β-α)/c) :=
           mul_le_mul_of_nonneg_left (add_le_add hinv hloglog) (by norm_num)
       _ = _ := by ring

end Erdos955.PPT

end

section

namespace Erdos955.Window
open Finset

noncomputable def largePrimes (m : ℕ) (T : ℝ) : Finset ℕ :=
  m.primeFactors.filter (fun r : ℕ => T < (r : ℝ))

noncomputable def residuals (X K : ℕ) (T : ℝ) : Finset ℕ :=
  (Icc 1 X).filter (fun m => (largePrimes m T).card ≤ K)

noncomputable def stripPrimes (X : ℕ) (C lo hi S : ℝ) (U : Finset ℕ) : Finset ℕ :=
  let B : ℝ := (∏ r ∈ U, r : ℕ)
  (Icc 1 X).filter (fun p : ℕ => p.Prime ∧ C < (p : ℝ) ∧
    lo / (S * B) < (p : ℝ) ∧ (p : ℝ) < hi / B)

noncomputable def quotientPrimes (X m p : ℕ) (C : ℝ) : Finset ℕ :=
  (Icc 1 (X / (m * p))).filter (fun q : ℕ => q.Prime ∧ C < (q : ℝ))

/-- Count each eligible integer by one of its representations; the sum may
count it several times. `K` caps the number of large prime factors. -/
theorem two_prime_census (G : Finset ℕ) (X K : ℕ) (C T E S lo hi : ℝ)
    (good : ∀ n ∈ G, 0 < n ∧ n ≤ X ∧ (largePrimes n T).card ≤ K ∧
      (∀ s : ℕ, s ∣ n → isSmoothAt s C → (s : ℝ) ≤ E) ∧
      (∀ s : ℕ, s ∣ n → isSmoothAt s T → (s : ℝ) ≤ S) ∧
      (∀ p : ℕ, p.Prime → T < (p : ℝ) → ¬p^2 ∣ n) ∧
      ∃ d e : ℕ, n = d * e ∧ E < (d : ℝ) ∧ E < (e : ℝ) ∧ lo < (d : ℝ) ∧ (d : ℝ) < hi) :
    G.card ≤ ∑ m ∈ residuals X K T, ∑ U ∈ (largePrimes m T).powerset,
      ∑ p ∈ stripPrimes X C lo hi S U, (quotientPrimes X m p C).card := by
  classical
  let Q (m p : ℕ) := (quotientPrimes X m p C).image (fun q => m*p*q)
  let P (m : ℕ) (U : Finset ℕ) := (stripPrimes X C lo hi S U).biUnion (Q m)
  let W (m : ℕ) := (largePrimes m T).powerset.biUnion (P m)
  have cover : G ⊆ (residuals X K T).biUnion W := by
    intro n hn
    obtain ⟨hn0,hnX,hK,hcoarse,hfine,hsq,d,e,hde,hd,he,hl,hh⟩ := good n hn
    obtain ⟨m,p,q,s,U,hmn,hm,hp,hCp,hq,hCq,hU,hs,_,hsS,hdU⟩ :=
      two_prime_representation hn0 hde hd he hcoarse hfine hsq
    have hmd : m ∣ n := hmn ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hpd : p ∣ n := hmn ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hmK : (largePrimes m T).card ≤ K :=
      (card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hmd hn0.ne'))).trans hK
    have hmM : m ∈ residuals X K T := mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hm, (Nat.le_of_dvd hn0 hmd).trans hnX⟩, hmK⟩
    have hB0 : 0 < ∏ r ∈ U, r := prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors
      (mem_filter.mp (hU hr)).1).pos)
    let B : ℝ := (∏ r ∈ U, r : ℕ)
    have hB : 0 < B := by dsimp [B]; exact_mod_cast hB0
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hS : 0 < S := zero_lt_one.trans_le (hs1.trans hsS)
    have hpr : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hdR : (d : ℝ) = p * s * B := by dsimp [B]; exact_mod_cast hdU
    have hwinL : lo / (S*B) < p := by
      apply (div_lt_iff₀ (mul_pos hS hB)).mpr
      rw [hdR] at hl
      calc lo < p * s * B := hl
           _ ≤ p*S*B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsS hpr) hB.le
           _ = _ := mul_assoc ..
    have hwinR : (p : ℝ) < hi / B := by
      apply (lt_div_iff₀ hB).mpr
      rw [hdR] at hh
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hpr hs1) hB.le).trans_lt hh
    have hpP : p ∈ stripPrimes X C lo hi S U := mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp.pos, (Nat.le_of_dvd hn0 hpd).trans hnX⟩, hp, hCp, hwinL, hwinR⟩
    have hqQ : q ∈ quotientPrimes X m p C := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos, (Nat.le_div_iff_mul_le (mul_pos hm hp.pos)).mpr ?_⟩,hq,hCq⟩
      simpa only [Nat.mul_comm q (m*p), ← hmn] using hnX
    exact mem_biUnion.mpr ⟨m,hmM,mem_biUnion.mpr ⟨U,mem_powerset.mpr hU,
      mem_biUnion.mpr ⟨p,hpP,mem_image.mpr ⟨q,hqQ,hmn.symm⟩⟩⟩⟩
  calc G.card ≤ ((residuals X K T).biUnion W).card := card_le_card cover
       _ ≤ ∑ m ∈ residuals X K T, (W m).card := card_biUnion_le
       _ ≤ _ := by
         apply sum_le_sum
         intro m _
         apply card_biUnion_le.trans
         apply sum_le_sum
         intro U _
         apply card_biUnion_le.trans
         exact sum_le_sum (fun p _ => card_image_le)

end Erdos955.Window

end

section

namespace Erdos955.Window

/-- In the central divisor window, both complementary factors exceed the
coarse cutoff. The exponent bound on `h` only enters in those comparisons. -/
theorem window_factor_pair {x h : ℝ} {n d : ℕ} (hx : 1 < x) (hh : h ≤ 1/20)
    (hn : x ^ (9/10 : ℝ) < (n : ℝ)) (hd : d ∣ n)
    (hlo : x ^ (1/2 - h) < (d : ℝ)) (hhi : (d : ℝ) < x ^ (1/2 + h)) :
    ∃ e : ℕ, n = d*e ∧ x ^ (1/4 : ℝ) < (d : ℝ) ∧ x ^ (1/4 : ℝ) < (e : ℝ) := by
  obtain ⟨e,rfl⟩ := hd
  have hx0 := zero_lt_one.trans hx
  refine ⟨e,rfl,(Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)).trans_lt hlo,?_⟩
  by_contra! he
  have hp := mul_le_mul hhi.le he (Nat.cast_nonneg e) (Real.rpow_pos_of_pos hx0 _).le
  rw [← Real.rpow_add hx0] at hp
  have comp : x ^ ((1/2+h)+(1/4 : ℝ)) ≤ x ^ (9/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  exact (not_lt_of_ge (hp.trans comp)) (by simpa only [Nat.cast_mul] using hn)

/-- Moving the smooth part into the exponent yields the multiplicative strip
for `p * B`, in the quotient form used to count the prime witnesses. -/
theorem strip_from_quotients {x h u p B : ℝ} (hx : 0 < x) (hB : 0 < B)
    (lo : x ^ (1/2-h) / (x^u * B) < p) (hi : p < x ^ (1/2+h) / B) :
    x ^ (1/2-h-u) < p*B ∧ p*B < x ^ (1/2+h) := by
  have eq : x ^ (1/2-h-u) / B = x ^ (1/2-h)/(x^u*B) := by
    rw [Real.rpow_sub hx, div_div]
  exact ⟨(div_lt_iff₀ hB).mp (eq ▸ lo), (lt_div_iff₀ hB).mp hi⟩


end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset

/-- Apply reciprocal-prime interval counting directly to the census strip. -/
theorem census_strip_estimate (Y0 : ℝ)
    (bound : ∀ Y Z : ℝ, Y0 ≤ Y → Y ≤ Z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ Z) →
      ∑ p ∈ P, 1 / (p : ℝ) ≤ (139/100 : ℝ) *
        (1/Real.log Z + (Real.log (Real.log Z)-Real.log (Real.log Y))))
    {X m : ℕ} {c h u T : ℝ} (hx : 1 < (X:ℝ)) (hc : 0 < c)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hy : Y0 ≤ (X:ℝ)^c)
    (U : Finset ℕ) (hU : U ⊆ largePrimes m T) :
    (∑ p ∈ stripPrimes X ((X:ℝ)^c) ((X:ℝ)^(1/2-h)) ((X:ℝ)^(1/2+h)) ((X:ℝ)^u) U,
      1/(p:ℝ)) ≤ (139/100:ℝ)/c * (1/Real.log X+2*h+u) := by
  let B : ℝ := (∏ r ∈ U, r : ℕ)
  have pos : 0 < ∏ r ∈ U, r := prod_pos (fun r hr =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (hU hr)).1).pos)
  have bpos : 0 < B := Nat.cast_pos.mpr pos
  let P := stripPrimes X ((X:ℝ)^c) ((X:ℝ)^(1/2-h)) ((X:ℝ)^(1/2+h)) ((X:ℝ)^u) U
  have admissible (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ (X:ℝ)^c < (p:ℝ) ∧ (X:ℝ)^(1/2-h-u)/B < p ∧ (p:ℝ) ≤ (X:ℝ)^(1/2+h)/B := by
    obtain ⟨prime,cut,lo,hi⟩ := (mem_filter.mp hp).2
    have h := strip_from_quotients (zero_lt_one.trans hx) bpos lo hi
    exact ⟨prime,cut,(div_lt_iff₀ bpos).mpr h.1,hi.le⟩
  have est := Erdos955.PPT.prime_reciprocal_strip_of_bound Y0 bound hx hc bpos
    (show (1/2-h-u:ℝ) ≤ 1/2+h by linarith) hy P admissible
  calc _ ≤ _ := est
       _ = _ := by ring

/-- Interpret the integer quotient defining the second prime range in the
real prime-counting estimate. -/
theorem census_quotient_estimate (Y0 : ℝ)
    (bound : ∀ {x c T : ℝ}, 1<x → 0<c → 0≤T → Y0 ≤ x^c → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x^c < (p:ℝ) ∧ (p:ℝ) ≤ T) →
        (P.card:ℝ) ≤ (139/100:ℝ)*T/(c*Real.log x))
    {X m p : ℕ} {c : ℝ} (hx : 1 < (X:ℝ)) (hc : 0 < c) (hy : Y0 ≤ (X:ℝ)^c)
    (hm : 0 < m) (hp : 0 < p) :
    ((quotientPrimes X m p ((X:ℝ)^c)).card : ℝ) ≤
      (139/100:ℝ)/c*X/Real.log X*(1/(m:ℝ))*(1/(p:ℝ)) := by
  let Q := quotientPrimes X m p ((X:ℝ)^c)
  have hmp : 0 < (m:ℝ)*p := mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hp)
  have inc (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ (X:ℝ)^c < (q:ℝ) ∧ (q:ℝ) ≤ X/((m:ℝ)*p) := by
    obtain ⟨range,prime,cut⟩ := mem_filter.mp hq
    refine ⟨prime,cut,(le_div_iff₀ hmp).mpr ?_⟩
    exact_mod_cast (Nat.le_div_iff_mul_le (Nat.mul_pos hm hp)).mp (mem_Icc.mp range).2
  have est := bound hx hc (div_nonneg (Nat.cast_nonneg X) hmp.le) hy Q inc
  calc _ ≤ _ := est
       _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset

private theorem CensusSum_harmonic_increment {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1) - Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos (show 0 < x+1 by linarith) hx)
  rw [Real.log_div (by linarith) hx.ne'] at h
  convert h using 1
  field_simp
  ring

/-- The elementary logarithmic upper bound for the positive harmonic sum. -/
theorem harmonic_Icc_le (X : ℕ) : ∑ m ∈ Icc 1 X, 1/(m:ℝ) ≤ 1 + Real.log X := by
  induction X with
  | zero => simp
  | succ X ih =>
    by_cases hX : X = 0
    · subst X; norm_num
    have hx : (0:ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
    rw [sum_Icc_succ_top (by omega : 1 ≤ X+1), Nat.cast_succ]
    linarith [CensusSum_harmonic_increment hx]

/-- Sum the two prime estimates over the squarefree support and over the
residual integer. The factor 4 is larger than twice the squared prime constant. -/
theorem census_sum_of_prime_bounds (X K : ℕ) (T : ℝ) (P : Finset ℕ → Finset ℕ)
    (Q : ℕ → ℕ → ℕ) {c W : ℝ} (hlog : 1 ≤ Real.log X) (hc : 0 < c) (hW : 0 ≤ W)
    (hP : ∀ m ∈ residuals X K T, ∀ U ∈ (largePrimes m T).powerset,
      ∑ p ∈ P U, 1/(p:ℝ) ≤ (139/100:ℝ)/c * W)
    (hQ : ∀ m ∈ residuals X K T, ∀ U ∈ (largePrimes m T).powerset, ∀ p ∈ P U,
      (Q m p : ℝ) ≤ (139/100:ℝ)/c * X / Real.log X * (1/(m:ℝ)) * (1/(p:ℝ))) :
    ((∑ m ∈ residuals X K T, ∑ U ∈ (largePrimes m T).powerset, ∑ p ∈ P U, Q m p : ℕ) : ℝ)
      ≤ (4/c^2) * (2:ℝ)^K * X * W := by
  classical
  let D := (139/100:ℝ)/c
  let F := D * X / Real.log X
  let H := F * (D*W) * (2:ℝ)^K
  have hl : 0 < Real.log X := zero_lt_one.trans_le hlog
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hmU (m : ℕ) (hm : m ∈ residuals X K T) (U : Finset ℕ) (hU : U ∈ (largePrimes m T).powerset) :
      ∑ p ∈ P U, (Q m p : ℝ) ≤ F*(1/m)*(D*W) := by
    calc ∑ p ∈ P U, (Q m p : ℝ) ≤ ∑ p ∈ P U, F*(1/m)*(1/p) := sum_le_sum (hQ m hm U hU)
         _ = _ := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (hP m hm U hU) (by positivity)
  have hm (m : ℕ) (hm : m ∈ residuals X K T) :
      ∑ U ∈ (largePrimes m T).powerset, ∑ p ∈ P U, (Q m p : ℝ) ≤ H * (1/m) := by
    have hK := (mem_filter.mp hm).2
    have hpow : (2:ℝ)^(largePrimes m T).card ≤ (2:ℝ)^K := pow_le_pow_right₀ (by norm_num) hK
    calc ∑ U ∈ (largePrimes m T).powerset, ∑ p ∈ P U, (Q m p : ℝ) ≤
           ∑ _U ∈ (largePrimes m T).powerset, F*(1/m)*(D*W) := sum_le_sum (hmU m hm)
         _ = (2:ℝ)^(largePrimes m T).card * (F*(1/m)*(D*W)) := by simp
         _ ≤ (2:ℝ)^K * (F*(1/m)*(D*W)) := mul_le_mul_of_nonneg_right hpow (by positivity)
         _ = _ := by dsimp [H]; ring
  have hsum : ∑ m ∈ residuals X K T, 1/(m:ℝ) ≤ 2 * Real.log X := by
    calc ∑ m ∈ residuals X K T, 1/(m:ℝ) ≤ ∑ m ∈ Icc 1 X, 1/(m:ℝ) :=
           sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
         _ ≤ _ := (harmonic_Icc_le X).trans (by linarith)
  simp only [Nat.cast_sum]
  calc ∑ m ∈ residuals X K T, ∑ U ∈ (largePrimes m T).powerset, ∑ p ∈ P U, (Q m p : ℝ) ≤
          ∑ m ∈ residuals X K T, H*(1/m) := sum_le_sum hm
       _ = _ := (mul_sum ..).symm
       _ ≤ H*(2*Real.log X) := mul_le_mul_of_nonneg_left hsum hH
       _ = (2*(139/100:ℝ)^2)/c^2 * (2:ℝ)^K * X * W := by
         dsimp [H,F,D]
         field_simp
       _ ≤ _ := by gcongr <;> norm_num

end Erdos955.Window

end

section

namespace Erdos955.Window
open Finset
open scoped Classical

/-- Count a retained subset of the near-square-root window by the residual
integer, its set of large primes, and the two selected prime factors. -/
theorem retained_census {x : ℕ} {h c t : ℝ} (hx : 1 < x) (hh : h ≤ 1/20)
    (E : Finset ℕ) (window : E ⊆ (Icc 1 x).filter (fun n : ℕ =>
      ∃ d ∈ n.divisors, (x : ℝ)^(1/2-h) < (d : ℝ) ∧ (d : ℝ) < (x : ℝ)^(1/2+h)))
    (good : ∀ n ∈ E, retained x c t n) :
    E.card ≤ ∑ m ∈ residuals x ⌊(142/100:ℝ)*Real.log (1/t)⌋₊ ((x:ℝ)^t),
      ∑ U ∈ (largePrimes m ((x:ℝ)^t)).powerset,
        ∑ p ∈ stripPrimes x ((x:ℝ)^c) ((x:ℝ)^(1/2-h)) ((x:ℝ)^(1/2+h))
          ((x:ℝ)^(t^(99/100:ℝ))) U, (quotientPrimes x m p ((x:ℝ)^c)).card := by
  apply two_prime_census (E := (x:ℝ)^(1/4:ℝ))
  intro n hn
  obtain ⟨hnum,d,hd,lo,hi⟩ := mem_filter.mp (window hn)
  obtain ⟨pos,cap⟩ := mem_Icc.mp hnum
  obtain ⟨big,coarse,fine,square,count⟩ := good n hn
  obtain ⟨e,prod,db,eb⟩ := window_factor_pair (by exact_mod_cast hx) hh big
    (Nat.dvd_of_mem_divisors hd) lo hi
  exact ⟨pos,cap,Nat.le_floor count.le,coarse,fine,square,d,e,prod,db,eb,lo,hi⟩

end Erdos955.Window

end

section

namespace Erdos955.PPT
open Filter Finset

/-- Sum of prime logarithms bounded by the elementary primorial inequality. -/
theorem prime_log_mass (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p ≤ N * Real.log 4 := by
  have hprod : (∏ p ∈ Nat.primesLE N, (p : ℝ)) = (primorial N : ℝ) := by
    simp [primorial_eq_prod_primesLE]
  have hn : (0 : ℝ) < primorial N := by exact_mod_cast primorial_pos N
  have hlog := Real.log_le_log hn (show (primorial N : ℝ) ≤ (4:ℝ)^N by exact_mod_cast primorial_le_four_pow N)
  rw [← hprod, Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero), Real.log_pow] at hlog
  exact hlog

/-- Split prime counting into primes below x^u and the rest, whose logs each cost u log x. -/
theorem prime_count_log_split {x u : ℝ} (hx : 1 < x) (hu : 0 < u) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x ^ u + (x * Real.log 4)/(u*Real.log x) := by
  classical
  let S := Nat.primesLE ⌊x⌋₊
  let small := S.filter (fun p : ℕ => (p:ℝ) ≤ x^u)
  let large := S \ small
  have hx0 := zero_lt_one.trans hx
  have hl := mul_pos hu (Real.log_pos hx)
  have hsmall : (small.card : ℝ) ≤ x^u := by
    have hsub : small ⊆ Icc 1 ⌊x^u⌋₊ := by
      intro p hp
      obtain ⟨hs,hsz⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hs).one_le,Nat.le_floor hsz⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hnat : small.card ≤ ⌊x^u⌋₊ := by omega
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (Real.rpow_nonneg hx0.le _))
  have hlarge : (large.card : ℝ) * (u * Real.log x) ≤ x*Real.log 4 := by
    calc _ = ∑ _p ∈ large, (u*Real.log x) := by simp
         _ ≤ ∑ p ∈ large, Real.log p := by
           apply sum_le_sum
           intro p hp
           obtain ⟨hS,hsmall⟩ := mem_sdiff.mp hp
           have hbound : x^u < (p:ℝ) := lt_of_not_ge (fun h => hsmall (mem_filter.mpr ⟨hS,h⟩))
           simpa only [Real.log_rpow hx0] using Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hbound.le
         _ ≤ ∑ p ∈ S, Real.log p := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
           Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
         _ ≤ ⌊x⌋₊ * Real.log 4 := prime_log_mass _
         _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) (Real.log_nonneg (by norm_num))
  have hlarge' := (le_div_iff₀ hl).mpr hlarge
  have hnat : large.card + small.card = Nat.primeCounting ⌊x⌋₊ :=
    (card_sdiff_add_card_eq_card (filter_subset ..)).trans (Nat.primesLE_card_eq_primeCounting _)
  have hsz : (large.card:ℝ) + small.card = Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hnat
  linarith only [hsz,hsmall,hlarge']

/-- A fixed power below one is negligible on the x/log x scale. The elementary
quadratic lower bound for exp suffices. -/
theorem eventually_small_power {u d : ℝ} (hu : u < 1) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, x ^ u ≤ d*x/Real.log x := by
  let v := 1-u
  have hv : 0 < v := sub_pos.mpr hu
  have hcoef : 0 < d*v^2 := by positivity
  filter_upwards [eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2/(d*v^2))] with x hx hbig
  have hx0 := zero_lt_one.trans hx
  have ht := Real.log_pos hx
  have h2 := (div_le_iff₀ hcoef).mp hbig
  have hqt : Real.log x ≤ d * (v * Real.log x)^2 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h2 ht.le]
  have hseries := Real.pow_div_factorial_le_exp (x := v * Real.log x) (mul_pos hv ht).le 2
  norm_num at hseries
  have hlog : Real.log x ≤ d * x ^ v := by
    rw [Real.rpow_def_of_pos hx0, mul_comm (Real.log x) v]
    calc _ ≤ d * ((v*Real.log x)^2/2) := by linarith only [hqt]
         _ ≤ _ := mul_le_mul_of_nonneg_left hseries hd.le
  apply (le_div_iff₀ ht).mpr
  calc x^u * Real.log x ≤ x^u * (d*x^v) := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
       _ = d * (x^u * x^v) := by ring
       _ = _ := by rw [← Real.rpow_add hx0, show u + v = 1 by dsimp [v]; ring, Real.rpow_one]

/-- The exact Chebyshev upper bound, derived directly from the pinned primorial inequality. -/
theorem eventual_prime_count_from_primorial {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + ε) * x / Real.log x := by
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hD : 0 < Real.log 4 + ε/2 := by linarith
  let u := Real.log 4 / (Real.log 4 + ε/2)
  have hu : 0 < u := div_pos h4 hD
  have hu1 : u < 1 := (div_lt_one hD).mpr (by linarith)
  have hid : u * (Real.log 4 + ε/2) = Real.log 4 := div_mul_cancel₀ _ hD.ne'
  filter_upwards [eventually_gt_atTop 1, eventually_small_power hu1 (show 0 < ε/2 by linarith)] with x hx hsmall
  have hlog := Real.log_pos hx
  calc _ ≤ x ^ u + (x * Real.log 4)/(u*Real.log x) := prime_count_log_split hx hu
       _ ≤ (ε/2)*x/Real.log x + (x * Real.log 4)/(u*Real.log x) := add_le_add_left hsmall _
       _ = _ := by field_simp; nlinarith only [hid]

end Erdos955.PPT

end

section

namespace Erdos955.PPT
open Filter Finset

/-- Chebyshev's asymptotic estimate at a fixed large threshold, also bounding
arbitrary subsets of primes with endpoints above a smaller power. -/
theorem eventual_prime_count_range_of_Chebyshev
    (cheb : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + ε) * x / Real.log x) :
    ∃ Y0 : ℝ, ∀ {x c T : ℝ}, 1 < x → 0 < c → 0 ≤ T → Y0 ≤ x^c →
      ∀ P : Finset ℕ, (∀ p∈P, p.Prime ∧ x^c < (p:ℝ) ∧ (p:ℝ) ≤ T) →
        (P.card : ℝ) ≤ (139/100 : ℝ) * T / (c * Real.log x) := by
  obtain ⟨Y0,hY0⟩ := Filter.eventually_atTop.mp (cheb (sub_pos.mpr log_four_lt_prime_constant))
  refine ⟨Y0, ?_⟩
  intro x c T hx hc hT hY P hP
  have hl := mul_pos hc (Real.log_pos hx)
  obtain rfl | hn := P.eq_empty_or_nonempty
  · simpa using div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 139/100) hT) hl.le
  obtain ⟨p,hp⟩ := hn
  have hTlow := (hP p hp).2.1.le.trans (hP p hp).2.2
  have hs : P ⊆ Nat.primesLE ⌊T⌋₊ := by
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hP q hq).2.2,(hP q hq).1⟩
  have hcard := card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have hπ := hY0 T (hY.trans hTlow)
  rw [show Real.log 4 + (139/100 - Real.log 4) = 139/100 by ring] at hπ
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx) c) hTlow
  rw [Real.log_rpow (zero_lt_one.trans hx)] at hlog
  exact ((Nat.cast_le.mpr hcard).trans hπ).trans (div_le_div_of_nonneg_left (by positivity) hl hlog)

end Erdos955.PPT

end

section

namespace Erdos955.PPT
open Finset

/-- The logarithmic increment pays for moving one partial-summation endpoint.
This finite-difference inequality replaces integration of the prime counting function. -/
theorem loglog_increment {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlog : 2 ≤ Real.log a) :
    a / Real.log a * (1/a - 1/b) ≤ Real.log (Real.log b) - Real.log (Real.log a) := by
  have hb := ha.trans_le hab
  have hla : 0 < Real.log a := by linarith
  have hlt := Real.log_le_log ha hab
  have hlb := hla.trans_le hlt
  let d := Real.log b - Real.log a
  let w := 1 - a/b
  have hd : 0 ≤ d := sub_nonneg.mpr hlt
  have hw : 0 ≤ w := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have hrat : 0 ≤ b/a - 1 := sub_nonneg.mpr ((one_le_div ha).mpr hab)
  have hP := Real.le_log_one_add_of_nonneg hrat
  rw [show 1 + (b/a - 1) = b/a by ring, Real.log_div hb.ne' ha.ne'] at hP
  have hP2 : 2 * (b-a) ≤ d * (b+a) := by
    have hident : 2 * (b/a-1) / (b/a-1+2) = 2 * (b-a) / (b+a) := by
      apply (div_eq_div_iff (by linarith) (by positivity)).mpr
      field_simp
      ring
    rw [hident] at hP
    exact (div_le_iff₀ (by positivity)).mp hP
  have hP3 : 2*w ≤ d * (2-w) := by
    apply (mul_le_mul_iff_of_pos_right hb).mp
    have hwid : w * b = b-a := by dsimp [w]; field_simp
    nlinarith only [hP2, hwid, congrArg (fun z : ℝ => d*z) hwid]
  have hdw : 0 ≤ d-w := by nlinarith [mul_nonneg hd hw]
  have hle : w / Real.log a ≤ d / Real.log b := by
    apply (div_le_div_iff₀ hla hlb).mpr
    have hdiff : Real.log b = Real.log a + d := by dsimp [d]; ring
    rw [hdiff]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hdw]
  have hfinal := Real.one_sub_inv_le_log_of_pos (div_pos hlb hla)
  rw [Real.log_div hlb.ne' hla.ne'] at hfinal
  calc a / Real.log a * (1/a - 1/b) = w / Real.log a := by dsimp [w]; field_simp
       _ ≤ d / Real.log b := hle
       _ = 1 - (Real.log b / Real.log a)⁻¹ := by dsimp [d]; field_simp
       _ ≤ _ := hfinal

/-- Finite partial summation. The counting bound is needed only at right endpoints
of finite subsets under consideration. -/
theorem reciprocal_sum_of_count {Y A : ℝ} (hY : 0 < Y) (hlY : 2 ≤ Real.log Y)
    (hA : 0 ≤ A) (Q : ℕ → Prop)
    (hcount : ∀ T : ℝ, Y ≤ T → ∀ P : Finset ℕ,
      (∀ p ∈ P, Q p ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ T) → (P.card : ℝ) ≤ A*T/Real.log T)
    (P : Finset ℕ) (Z : ℝ) (hYZ : Y ≤ Z)
    (hP : ∀ p ∈ P, Q p ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ Z) :
    ∑ p ∈ P, 1 / (p : ℝ) ≤ A*(1/Real.log Z + (Real.log (Real.log Z) - Real.log (Real.log Y))) := by
  classical
  have stronger (S : Finset ℕ) : ∀ z : ℝ, Y ≤ z →
      (∀ p ∈ S, Q p ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ z) →
      ∑ p ∈ S, 1/(p : ℝ) ≤ S.card / z + A*(Real.log (Real.log z)-Real.log (Real.log Y)) := by
    induction S using Finset.induction_on_max with
    | empty =>
      intro z hz _
      have hl : Real.log (Real.log Y) ≤ Real.log (Real.log z) :=
        Real.log_le_log (by linarith) (Real.log_le_log hY hz)
      simp only [sum_empty, card_empty, Nat.cast_zero, zero_div, zero_add]
      exact mul_nonneg hA (sub_nonneg.mpr hl)
    | insert r S hmax ih =>
      intro z hz hS
      have hr := hS r (mem_insert_self ..)
      have hr0 := hY.trans hr.2.1
      have hrz := hr.2.2
      have hz0 := hr0.trans_le hrz
      have hS' : ∀ p ∈ S, Q p ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ r := by
        intro p hp
        have h := hS p (mem_insert_of_mem hp)
        exact ⟨h.1, h.2.1, by exact_mod_cast (hmax p hp).le⟩
      have hnot : r ∉ S := fun h => (hmax _ h).false
      have hbefore := ih r hr.2.1.le hS'
      have hcard := hcount r hr.2.1.le (insert r S) (by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact ⟨hr.1,hr.2.1,le_rfl⟩
        · exact hS' p hp)
      let m : ℝ := (insert r S).card
      have hpartial : ∑ p ∈ insert r S, 1/(p : ℝ) ≤ m / r + A*(Real.log (Real.log r)-Real.log (Real.log Y)) := by
        rw [sum_insert hnot]
        dsimp [m]
        rw [card_insert_of_notMem hnot, Nat.cast_add_one, add_div]
        linarith only [hbefore]
      have hweight : 0 ≤ 1/(r : ℝ) - 1/z := sub_nonneg.mpr (one_div_le_one_div_of_le hr0 hrz)
      have hincr := loglog_increment hr0 hrz (hlY.trans (Real.log_le_log hY hr.2.1.le))
      have hpartial' : m * (1/(r : ℝ) - 1/z) ≤ A*(Real.log (Real.log z)-Real.log (Real.log r)) :=
        calc _ ≤ (A*r/Real.log r) * (1/(r : ℝ)-1/z) := mul_le_mul_of_nonneg_right hcard hweight
             _ = A*((r/Real.log r)*(1/(r : ℝ)-1/z)) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left hincr hA
      change _ ≤ m/z + _
      simp only [div_eq_mul_inv, one_mul] at hpartial hpartial' ⊢
      linarith only [hpartial, hpartial']
  have hmain := stronger P Z hYZ hP
  have hC := hcount Z hYZ P hP
  have hz := hY.trans_le hYZ
  have hCZ : (P.card : ℝ)/Z ≤ A / Real.log Z := by
    apply (div_le_iff₀ hz).mpr
    exact hC.trans_eq (by ring)
  simp only [div_eq_mul_inv, one_mul] at hmain hCZ ⊢
  linarith only [hmain, hCZ]

end Erdos955.PPT

end

section

namespace Erdos955.PPT
open Filter Finset

/-- A reciprocal-prime interval bound with a uniform constant strictly below 1.4. -/
theorem prime_reciprocal_interval_from_Chebyshev
    (cheb : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + ε) * x / Real.log x) : ∃ Y0 : ℝ, ∀ Y Z : ℝ, Y0 ≤ Y → Y ≤ Z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ Z) →
    ∑ p ∈ P, 1 / (p : ℝ) ≤ (139 / 100 : ℝ) *
      (1 / Real.log Z + (Real.log (Real.log Z) - Real.log (Real.log Y))) := by
  have hπ := cheb
    (sub_pos.mpr log_four_lt_prime_constant)
  rw [Filter.eventually_atTop] at hπ
  obtain ⟨B, hB⟩ := hπ
  refine ⟨max B (Real.exp 2), ?_⟩
  intro Y Z hY hYZ P hP
  have he := (le_max_right B (Real.exp 2)).trans hY
  have hy := (Real.exp_pos 2).trans_le he
  have hl : 2 ≤ Real.log Y := (Real.le_log_iff_exp_le hy).mpr he
  apply reciprocal_sum_of_count hy hl (by norm_num : (0 : ℝ) ≤ 139/100) Nat.Prime _ P Z hYZ hP
  intro T ht S hS
  have hsub : S ⊆ Nat.primesLE ⌊T⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hS p hp).2.2, (hS p hp).1⟩
  have hsize := Finset.card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hsize
  have hCT := hB T (((le_max_left ..).trans hY).trans ht)
  rw [show Real.log 4 + (139 / 100 - Real.log 4) = 139 / 100 by ring] at hCT
  exact (Nat.cast_le.mpr hsize).trans hCT

end Erdos955.PPT

end

section

namespace Erdos955.Window
open Finset Filter

/-- The retained near-square-root divisor window, with every prime counting
and harmonic loss included in the constant `4`. -/
theorem eventually_retained_estimate_of_Chebyshev
    (cheb : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + ε) * x / Real.log x)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ 1/20 → ∀ E : Finset ℕ,
      E ⊆ (Icc 1 X).filter (fun n : ℕ => ∃ d ∈ n.divisors,
        (X : ℝ)^(1/2-h) < (d : ℝ) ∧ (d : ℝ) < (X : ℝ)^(1/2+h)) →
      (∀ n ∈ E, retained X c t n) → (E.card : ℝ) ≤
        (4/c^2)*(2:ℝ)^((142/100:ℝ)*Real.log (1/t))*X*
          (1/Real.log X+2*h+t^(99/100:ℝ)) := by
  classical
  obtain ⟨Y0,recip⟩ := Erdos955.PPT.prime_reciprocal_interval_from_Chebyshev cheb
  obtain ⟨Y1,count⟩ := Erdos955.PPT.eventual_prime_count_range_of_Chebyshev cheb
  have hcast : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(window_power_at_top hc).eventually_ge_atTop Y0,
    (window_power_at_top hc).eventually_ge_atTop Y1,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℕ)] with X hcut0 hcut1 hlog hx h hh hh' E hwin hret
  let K := ⌊(142/100:ℝ)*Real.log (1/t)⌋₊
  let u := t^(99/100:ℝ)
  have hxR : 1 < (X:ℝ) := by exact_mod_cast hx
  have hu : 0 ≤ u := Real.rpow_nonneg ht.le _
  have hlogR : 1 ≤ Real.log (X:ℝ) := hlog
  have hW : 0 ≤ 1/Real.log X+2*h+u := by positivity
  let T := (X:ℝ)^t
  let P := stripPrimes X ((X:ℝ)^c) ((X:ℝ)^(1/2-h)) ((X:ℝ)^(1/2+h)) ((X:ℝ)^u)
  let Q := fun m p => (quotientPrimes X m p ((X:ℝ)^c)).card
  have hp (m : ℕ) (_hm : m ∈ residuals X K T) (U : Finset ℕ) (hU : U ∈ (largePrimes m T).powerset) :
      ∑ p ∈ P U, 1/(p:ℝ) ≤ (139/100:ℝ)/c*(1/Real.log X+2*h+u) :=
    census_strip_estimate Y0 recip hxR hc hh hu hcut0 _ (mem_powerset.mp hU)
  have hq (m : ℕ) (hm : m ∈ residuals X K T) (U : Finset ℕ) (_hU : U ∈ (largePrimes m T).powerset)
      (p : ℕ) (hp : p ∈ P U) :
      (Q m p : ℝ) ≤ (139/100:ℝ)/c*X/Real.log X*(1/(m:ℝ))*(1/(p:ℝ)) :=
    census_quotient_estimate Y1 count hxR hc hcut1 (mem_Icc.mp (mem_filter.mp hm).1).1
      (mem_Icc.mp (mem_filter.mp hp).1).1
  have hfinite := census_sum_of_prime_bounds X K T P Q hlogR hc hW hp hq
  have hcount := retained_census hx hh' E hwin hret
  have hK0 : 0 ≤ (142/100:ℝ)*Real.log (1/t) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div ht).mpr ht1))
  have hK : (2:ℝ)^K ≤ (2:ℝ)^((142/100:ℝ)*Real.log (1/t)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hK0)
  apply ((Nat.cast_le.mpr hcount).trans hfinite).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK (by positivity)) (Nat.cast_nonneg _)) hW

theorem eventually_retained_estimate
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ 1/20 → ∀ E : Finset ℕ,
      E ⊆ (Icc 1 X).filter (fun n : ℕ => ∃ d ∈ n.divisors,
        (X : ℝ)^(1/2-h) < (d : ℝ) ∧ (d : ℝ) < (X : ℝ)^(1/2+h)) →
      (∀ n ∈ E, retained X c t n) → (E.card : ℝ) ≤
        (4/c^2)*(2:ℝ)^((142/100:ℝ)*Real.log (1/t))*X*
          (1/Real.log X+2*h+t^(99/100:ℝ)) :=
  eventually_retained_estimate_of_Chebyshev Erdos955.PPT.eventual_prime_count_from_primorial hc ht ht1

end Erdos955.Window

end

section

namespace Erdos955.Window
open Filter

theorem divisor_window_of_prime_counting
    (cheb : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + ε) * x / Real.log x) :
    OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H1 :=
  window_endpoint (Erdos955.PPT.prime_reciprocal_interval_from_Chebyshev cheb)
    (fun _ _ hc hc1 ht htc => eventually_retained_estimate_of_Chebyshev cheb hc ht (by linarith))

end Erdos955.Window

end

theorem OMA.solution : OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H1 :=
  Erdos955.Window.divisor_window_of_prime_counting Erdos955.PPT.eventual_prime_count_from_primorial
