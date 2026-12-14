import OMAReductions.R_TwinPrimes_twin_primes_R2

-- Reduction TwinPrimes.twin_primes.R2.H1.R2 of step TwinPrimes.twin_primes.R2.H1
-- Credit: @pRizz

/-!
Separate the rough shifted-prime count from the small-prime-divisor penalty.
The cutoff log losses, repeated factors, and signed Abel summation are checked
in this reduction. Only the two fixed-window sieve estimates remain.
-/

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R2

open Filter Finset Real MeasureTheory
open scoped BigOperators Topology Interval

noncomputable section

/-- Lower bound for shifted primes surviving the fixed roughness cutoff. -/
def H1 : Prop :=
  ∀ᶠ X : Nat in atTop,
    let rough := (Icc 32 X).filter fun p =>
      p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, X < q^10
    (36/5:ℝ)*((X:ℝ)/(log (X:ℝ))^2) ≤ (rough.card:ℝ)

/-- Upper bound for the sum of progression counts over the small divisors. -/
def H2 : Prop :=
  ∀ᶠ X : Nat in atTop,
    let Y : Nat := ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊
    let rough := (Icc 32 X).filter fun p =>
      p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, Y < q^10
    let small := (range (X+3)).filter fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X^2
    ((∑ q ∈ small, (rough.filter (fun p => q ∣ p+2)).card : Nat):ℝ) ≤
      (117/10)*((X:ℝ)/(log (X:ℝ))^2)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2.H1 := by
  intro hrough hpenalty
  let roughPrimes (X : Nat) : Finset Nat :=
    (Icc 32 X).filter fun p =>
      p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, p < q^10

  let lowFactors (p : Nat) : List Nat :=
    (p+2).primeFactorsList.filter fun q => decide (q^5 ≤ p^2)

  let weight (p : Nat) : ℝ := log p / p

  let kuhn (p : Nat) : ℝ := (1/2 : ℝ) * (1 - (1/2 : ℝ) * (lowFactors p).length)

  let summatory (a : Nat → ℝ) (X : Nat) : ℝ := ∑ n ∈ Icc 0 X, a n

  let weighted (a : Nat → ℝ) (X : Nat) : ℝ :=
    ∑ n ∈ Icc 0 X, (log (n : ℝ)/(n : ℝ))*a n

  let logWeight (x : ℝ) := log x/x

  have logWeight_derivative {x : ℝ} (hx : 0 < x) :
      HasDerivAt logWeight ((1-log x)/x^2) x := by
    have h := (hasDerivAt_log hx.ne').div (hasDerivAt_id x) hx.ne'
    change HasDerivAt (Real.log / id) ((1-log x)/x^2) x
    simpa only [id_eq, mul_one, inv_mul_cancel₀ hx.ne'] using h

  have logWeight_derivative_cont {a b : ℝ} (ha : 0 < a) :
      ContinuousOn (deriv logWeight) (Set.Icc a b) := by
    have hne : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun _ hx => (ha.trans_le hx.1).ne'
    apply ((continuousOn_const.sub (continuousOn_log.mono (fun _ hx => hne _ hx))).div
      (continuous_pow 2).continuousOn (fun x hx => pow_ne_zero 2 (hne x hx))).congr
    intro x hx
    exact (logWeight_derivative (ha.trans_le hx.1)).deriv

  have log_log_antiderivative {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (k : ℝ) :
      (∫ x in Set.Ioc a b, k/(x*log x)) = k*(log (log b)-log (log a)) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := zero_lt_one.trans (ha.trans_le hx.1)
    have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < log x := log_pos (ha.trans_le hx.1)
    have hder : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => k * log (log t)) (k/(x*log x)) x := by
      rw [Set.uIcc_of_le hab]
      intro x hx
      have h := ((hasDerivAt_log (hl x hx).ne').comp x (hasDerivAt_log (hpos x hx).ne')).const_mul k
      have heq : k * ((log x)⁻¹ * x⁻¹) = k/(x*log x) := by
        field_simp [(hpos x hx).ne', (hl x hx).ne']
      rw [heq] at h
      exact h
    have hc : ContinuousOn (fun x : ℝ => k/(x*log x)) (Set.Icc a b) :=
      continuousOn_const.div
        (continuousOn_id.mul (continuousOn_log.mono (fun x hx => (hpos x hx).ne')))
        (fun x hx => mul_ne_zero (hpos x hx).ne' (hl x hx).ne')
    have hint : IntervalIntegrable (fun x => k/(x*log x)) volume a b := by
      have hcu : ContinuousOn (fun x => k/(x*log x)) (Set.uIcc a b) := by
        simpa only [Set.uIcc_of_le hab] using hc
      exact hcu.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    ring

  have split_sum (a : Nat → ℝ) {L X : Nat} (hLX : L ≤ X) :
      weighted a X = weighted a L +
        ∑ n ∈ Ioc L X, logWeight n * a n := by
    have sets : Icc 0 X = Icc 0 L ∪ Ioc L X := by
      ext n
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have disj : Disjoint (Icc 0 L) (Ioc L X) := by
      apply Finset.disjoint_left.mpr
      intro n hn hm
      exact (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hm).1
    unfold weighted
    rw [sets, sum_union disj]

  /- The endpoint conversion works even when the counting function has negative increments. -/
  have eventually_log_lower (a : Nat → ℝ) {u c : ℝ} (hc : 0 ≤ c) (hcu : c < u)
      (hcount : ∀ᶠ n : Nat in atTop, u*(n:ℝ)/(log (n:ℝ))^2 ≤ summatory a n) :
      ∀ᶠ X : Nat in atTop, c*log (log (X:ℝ)) ≤ weighted a X := by
    have hu : 0 < u := hc.trans_lt hcu
    obtain ⟨N,hN⟩ := eventually_atTop.1 hcount
    let ε : ℝ := (u-c)/(4*u)
    let α : ℝ := 1-ε
    let k : ℝ := u*α^2
    have hε : 0 < ε := div_pos (sub_pos.mpr hcu) (by positivity)
    have hεu : ε*(4*u) = u-c := div_mul_cancel₀ _ (by positivity)
    have hεsmall : ε ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < 4*u)).2 (by linarith)
    have hα : 0 < α := by dsimp [α]; linarith
    have hgap : c < k := by
      have hsq : 0 ≤ u*ε^2 := by positivity
      dsimp [k, α]
      nlinarith only [hcu, hεu, hsq]
    let A : Nat := ⌈max (max (N:ℝ) 32) (max (1/ε) (exp (1/ε)))⌉₊
    have hA : max (max (N:ℝ) 32) (max (1/ε) (exp (1/ε))) ≤ (A:ℝ) := Nat.le_ceil _
    have hNA : (N : ℝ) ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
    have hA32 : (32 : ℝ) ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
    have hAinv : 1/ε ≤ (A:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
    have hAexp : exp (1/ε) ≤ (A:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
    let constant := logWeight (A:ℝ)*summatory a A + k*log (log (A:ℝ))-weighted a A
    have logdiv : Tendsto (fun X : Nat => log (log (X:ℝ))) atTop atTop :=
      OMA.R_TwinPrimes_twin_primes_R2.tendsto_log_log_nat_atTop
    filter_upwards [eventually_ge_atTop A, logdiv.eventually_ge_atTop (constant/(k-c))]
      with X hAX hlarge
    have hAXr : (A:ℝ) ≤ X := by exact_mod_cast hAX
    have hA1 : 1 < (A:ℝ) := by linarith
    have hintegrable : IntegrableOn (deriv logWeight) (Set.Icc (A:ℝ) X) :=
      (logWeight_derivative_cont (by positivity : 0 < (A:ℝ))).integrableOn_Icc
    have hab := sum_mul_eq_sub_sub_integral_mul' (f := logWeight) a hAX
      (fun x hx => (logWeight_derivative (zero_lt_one.trans (hA1.trans_le hx.1))).differentiableAt)
      hintegrable
    change (∑ n ∈ Ioc A X, logWeight n * a n) =
      logWeight (X:ℝ)*summatory a X - logWeight (A:ℝ)*summatory a A -
        ∫ t in Set.Ioc (A:ℝ) X, deriv logWeight t * summatory a ⌊t⌋₊ at hab
    have major (x : ℝ) (hx : x ∈ Set.Icc (A:ℝ) X) :
        k/(x*log x) ≤ -(deriv logWeight x * summatory a ⌊x⌋₊) := by
      have hx1 := hA1.trans_le hx.1
      have hx0 := zero_lt_one.trans hx1
      have hl := log_pos hx1
      have hfloor : (α*x) ≤ (⌊x⌋₊ : ℝ) := by
        have hfloor' := Nat.lt_floor_add_one x
        have hxε : 1 ≤ x*ε := (div_le_iff₀ hε).mp (hAinv.trans hx.1)
        dsimp [α]
        nlinarith only [hfloor', hxε]
      have hNfloor : N ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr (hNA.trans hx.1)
      have hlogFloor : 0 < log (⌊x⌋₊ : ℝ) := by
        apply log_pos
        have h32 : (32:ℝ) ≤ x := hA32.trans hx.1
        nlinarith [Nat.lt_floor_add_one x]
      have hlogs : log (⌊x⌋₊ : ℝ) ≤ log x :=
        log_le_log (by linarith [Nat.lt_floor_add_one x, hA32.trans hx.1])
          (Nat.floor_le hx0.le)
      have hpow : (log (⌊x⌋₊ : ℝ))^2 ≤ (log x)^2 := pow_le_pow_left₀ hlogFloor.le hlogs _
      have hcount' : u*(α*x)/(log x)^2 ≤ summatory a ⌊x⌋₊ :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hu.le) (by positivity)).trans
          ((div_le_div_of_nonneg_left (by positivity) (by positivity) hpow).trans (hN _ hNfloor))
      have hlogε : 1 ≤ log x * ε := by
        apply (div_le_iff₀ hε).mp
        simpa only [log_exp] using log_le_log (exp_pos _) (hAexp.trans hx.1)
      have hkernel : α*log x/x^2 ≤ (log x-1)/x^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [α]
        nlinarith only [hlogε]
      have hprod := mul_le_mul hkernel hcount' (by positivity)
        ((show 0 ≤ α*log x/x^2 by positivity).trans hkernel)
      rw [(logWeight_derivative hx0).deriv, ← neg_mul]
      have heq : k/(x*log x) = (α*log x/x^2) * (u*(α*x)/(log x)^2) := by
        dsimp [k]
        field_simp [hx0.ne', hl.ne']
      rw [heq]
      exact hprod.trans_eq (by ring)
    have hderivProd : IntegrableOn (fun x => deriv logWeight x * summatory a ⌊x⌋₊)
        (Set.Icc (A:ℝ) X) :=
      integrableOn_mul_sum_Icc a (by positivity : 0 ≤ (A:ℝ)) hintegrable
    have hcmpInt : k*(log (log (X:ℝ))-log (log (A:ℝ))) ≤
          -(∫ x in Set.Ioc (A:ℝ) X, deriv logWeight x * summatory a ⌊x⌋₊) := by
      rw [← log_log_antiderivative hA1 hAXr k, ← integral_neg]
      have hcont : ContinuousOn (fun x : ℝ => k/(x*log x)) (Set.Icc (A:ℝ) X) :=
        continuousOn_const.div (continuousOn_id.mul (continuousOn_log.mono (fun _ hx =>
          (zero_lt_one.trans (hA1.trans_le hx.1)).ne')))
          (fun _ hx => mul_ne_zero (zero_lt_one.trans (hA1.trans_le hx.1)).ne'
            (log_pos (hA1.trans_le hx.1)).ne')
      rw [← intervalIntegral.integral_of_le hAXr, ← intervalIntegral.integral_of_le hAXr]
      have hcont' : ContinuousOn (fun x => k/(x*log x)) (Set.uIcc (A:ℝ) X) := by
        simpa only [Set.uIcc_of_le hAXr] using hcont
      exact intervalIntegral.integral_mono_on hAXr hcont'.intervalIntegrable
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hAXr).mpr hderivProd.neg) major
    have hXC : 0 ≤ summatory a X := by
      have hNX : N ≤ X := by exact_mod_cast hNA.trans hAXr
      exact (by positivity : 0 ≤ u*(X:ℝ)/(log (X:ℝ))^2).trans (hN X hNX)
    have htop : 0 ≤ logWeight (X:ℝ)*summatory a X :=
      mul_nonneg (div_nonneg (log_nonneg (hA1.le.trans hAXr)) (by positivity)) hXC
    have hlarge' : constant ≤ log (log (X:ℝ))*(k-c) := (div_le_iff₀ (sub_pos.mpr hgap)).mp hlarge
    rw [split_sum a hAX, hab]
    dsimp [constant] at hlarge'
    nlinarith only [hcmpInt, htop, hlarge']

  let repeatSmall (p : Nat) : Prop :=
    ∃ q ∈ lowFactors p, q^2 ∣ p+2

  let repeated (X : Nat) : Finset Nat := by
    classical
    exact (roughPrimes X).filter repeatSmall

  let distinctPenaltyCount (X : Nat) : Nat :=
    ∑ p ∈ roughPrimes X, (lowFactors p).toFinset.card

  let penaltyCount (X : Nat) : Nat :=
    ∑ p ∈ roughPrimes X, (lowFactors p).length

  have length_le_twenty {p : Nat} (hp : 32 ≤ p)
      (rough : ∀ q ∈ (p+2).primeFactorsList, p < q^10) :
      (p+2).primeFactorsList.length ≤ 20 := by
    have aux (xs : List Nat) (h : ∀ q ∈ xs, p < q^10) : p^xs.length ≤ xs.prod^10 := by
      induction xs with
      | nil => simp
      | cons a as ih =>
        have head := (h a List.mem_cons_self).le
        have tail := ih (fun q hq => h q (List.mem_cons_of_mem a hq))
        simp only [List.length_cons, List.prod_cons]
        rw [pow_succ' p as.length, mul_pow]
        exact Nat.mul_le_mul head tail
    have h := aux _ rough
    rw [Nat.prod_primeFactorsList (by omega : p+2 ≠ 0)] at h
    have hq : p+2 < p^2 := by
      nlinarith only [hp, mul_nonneg (show (0:ℤ) ≤ (p:ℤ)-2 by omega)
        (show (0:ℤ) ≤ (p:ℤ)-2 by omega)]
    have h20 : (p+2)^10 < p^20 := by
      calc
        _ < (p^2)^10 := Nat.pow_lt_pow_left hq (by decide)
        _ = _ := by rw [← pow_mul]
    exact ((Nat.pow_lt_pow_iff_right (by omega)).mp (h.trans_lt h20)).le

  have low_nodup {p : Nat} (hn : ¬ repeatSmall p) : (lowFactors p).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro q
    by_contra! hcount
    have hin : q ∈ lowFactors p := List.count_pos_iff.mp (by omega)
    have hin' : q ∈ (p+2).primeFactorsList := List.mem_of_mem_filter hin
    have hle : (lowFactors p).count q ≤ (p+2).primeFactorsList.count q :=
      List.Sublist.count_le q List.filter_sublist
    have hfact : 2 ≤ (p+2).factorization q := by
      rw [← Nat.primeFactorsList_count_eq]
      omega
    exact hn ⟨q,hin,((Nat.prime_of_mem_primeFactorsList hin').pow_dvd_iff_le_factorization
      (by omega : p+2 ≠ 0)).mpr hfact⟩

  have penalty_le_distinct_add (X : Nat) :
      penaltyCount X ≤ distinctPenaltyCount X + 20*(repeated X).card := by
    classical
    unfold penaltyCount distinctPenaltyCount repeated
    have hsum : (∑ p ∈ roughPrimes X, if repeatSmall p then 20 else 0) =
        20*((roughPrimes X).filter repeatSmall).card := by
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]
    rw [← hsum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hout := (mem_filter.mp hp).2.2
    have hp32 := (mem_Icc.mp (mem_filter.mp hp).1).1
    by_cases he : repeatSmall p
    · rw [if_pos he]
      have h20 : (lowFactors p).length ≤ 20 :=
        (List.length_filter_le (fun q => decide (q^5 ≤ p^2)) _).trans (length_le_twenty hp32 hout)
      omega
    · rw [if_neg he, List.toFinset_card_of_nodup (low_nodup he), add_zero]

  have repeat_card_nat (X m : Nat) :
      (repeated X).card ≤ m^10 + ∑ q ∈ Ioc m (X+2), (X+2)/q^2 := by
    classical
    let early := (repeated X).filter (fun p => p < m^10)
    let late := (repeated X).filter (fun p => ¬ p < m^10)
    let multiples (q : Nat) := (range (X+3)).filter (fun n => n ≠ 0 ∧ q^2 ∣ n)
    have hE : early.card ≤ m^10 := by
      have sub : early ⊆ range (m^10) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
      simpa using card_le_card sub
    have hL : late.card ≤ ((Ioc m (X+2)).biUnion multiples).card := by
      apply card_le_card_of_injOn (fun p : Nat => p+2)
      · intro p hp
        obtain ⟨hr,hlarge⟩ := mem_filter.mp hp
        obtain ⟨hrough, q, hq, hq2⟩ := mem_filter.mp hr
        have hqL : q ∈ (p+2).primeFactorsList := List.mem_of_mem_filter hq
        have hq10 := (mem_filter.mp hrough).2.2 q hqL
        have hpX := (mem_Icc.mp (mem_filter.mp hrough).1).2
        have hmq : m < q := (Nat.pow_lt_pow_iff_left (by decide : (10 : Nat) ≠ 0)).mp
          ((le_of_not_gt hlarge).trans_lt hq10)
        have hqd : q ∣ p+2 := dvd_trans ⟨q, by ring⟩ hq2
        have hqX : q ≤ X+2 := (Nat.le_of_dvd (by omega) hqd).trans (by omega)
        change p+2 ∈ (Ioc m (X+2)).biUnion multiples
        exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hmq,hqX⟩,
          mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hq2⟩⟩
      · intro x _ y _ h
        change x+2 = y+2 at h
        omega
    have hU := Finset.card_biUnion_le (s := Ioc m (X+2)) (t := multiples)
    have hC (q : Nat) : (multiples q).card = (X+2)/q^2 := Nat.card_multiples' (X+2) (q^2)
    simp_rw [hC] at hU
    have hadd : early.card + late.card = (repeated X).card :=
      Finset.card_filter_add_card_filter_not (fun p => p < m^10)
    omega

  have square_tail {m N : Nat} (hm : 0 < m) (hmN : m ≤ N) :
      ∑ q ∈ Ioc m N, ((q:ℝ)^2)⁻¹ ≤ (m:ℝ)⁻¹ - (N:ℝ)⁻¹ := by
    induction N, hmN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn]
      have hn0 : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le hn
      have hn1 : 0 < (n:ℝ)+1 := by positivity
      push_cast
      have hterm : (((n:ℝ)+1)^2)⁻¹ ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ := by
        rw [show (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ = ((n:ℝ)*((n:ℝ)+1))⁻¹ by
          field_simp [hn0.ne', hn1.ne']
          ring]
        apply inv_anti₀ (by positivity)
        nlinarith only [hn0]
      linarith only [ih, hterm]

  have repeated_card_le (X m : Nat) (hm : 0 < m) :
      ((repeated X).card : ℝ) ≤ (m:ℝ)^10 + ((X:ℝ)+2)/m := by
    have hN := repeat_card_nat X m
    have hcast : ((repeated X).card : ℝ) ≤
        (m:ℝ)^10 + ∑ q ∈ Ioc m (X+2), (((X+2)/q^2 : Nat):ℝ) := by exact_mod_cast hN
    by_cases hle : m ≤ X+2
    · have htail := square_tail hm hle
      have hpart : ∑ q ∈ Ioc m (X+2), (((X+2)/q^2 : Nat):ℝ) ≤ ((X:ℝ)+2)/m := by
        calc
          _ ≤ ∑ q ∈ Ioc m (X+2), ((X:ℝ)+2)*((q:ℝ)^2)⁻¹ := by
            refine sum_le_sum fun q _ => ?_
            have hq := Nat.cast_div_le (α := ℝ) (m := X+2) (n := q^2)
            push_cast at hq
            simpa only [div_eq_mul_inv] using hq
          _ = ((X:ℝ)+2)*∑ q ∈ Ioc m (X+2), ((q:ℝ)^2)⁻¹ := by rw [mul_sum]
          _ ≤ ((X:ℝ)+2)/m := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (htail.trans (sub_le_self _ (by positivity))) (by positivity)
      exact hcast.trans (add_le_add_right hpart _)
    · rw [Ioc_eq_empty_of_le (by omega : X+2 ≤ m), sum_empty, add_zero] at hcast
      exact hcast.trans (le_add_of_nonneg_right (by positivity))

  let countScale (X : Nat) : ℝ := (X:ℝ)/(log (X:ℝ))^2

  have sublinear_repeat :
      ∀ᶠ X : Nat in atTop, ((repeated X).card : ℝ) ≤ 5*(X:ℝ)^(19/20:ℝ) := by
    have ht : Tendsto (fun X : Nat => (X:ℝ)^(1/20:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2:Nat), ht.eventually_ge_atTop 2] with X hX hr
    let x : ℝ := X
    let y := x^(1/20:ℝ)
    let m : Nat := ⌊y⌋₊
    have h1 : 1 ≤ x := by
      change (1:ℝ) ≤ (X:ℝ)
      exact_mod_cast (show 1 ≤ X by omega)
    have hx0 : 0 < x := zero_lt_one.trans_le h1
    have hx2 : 2 ≤ x := by
      change (2:ℝ) ≤ (X:ℝ)
      exact_mod_cast hX
    have hy2 : 2 ≤ y := hr
    have hy0 : 0 < y := by linarith
    have hsmall : (m:ℝ) ≤ y := Nat.floor_le hy0.le
    have hlarge : y/2 ≤ (m:ℝ) := by linarith [Nat.lt_floor_add_one y]
    have hm0 : 0 < (m:ℝ) := (by positivity : 0 < y/2).trans_le hlarge
    have hm : 0 < m := by exact_mod_cast hm0
    have hp1 : (m:ℝ)^10 ≤ x^(1/2:ℝ) := by
      calc
        _ ≤ y^10 := pow_le_pow_left₀ (by positivity) hsmall _
        _ = _ := by
          dsimp [y]
          rw [← rpow_natCast, ← rpow_mul hx0.le]
          norm_num
    have hquot : (x+2)/(m:ℝ) ≤ 4*x^(19/20:ℝ) := by
      calc
        _ ≤ (2*x)/(m:ℝ) := div_le_div_of_nonneg_right (by linarith) hm0.le
        _ ≤ (2*x)/(y/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlarge
        _ = 4*(x/y) := by field_simp [hy0.ne']; ring
        _ = 4*(x^(1:ℝ)/x^(1/20:ℝ)) := by simp [y]
        _ = _ := by rw [← rpow_sub hx0]; norm_num
    have hpow : x^(1/2:ℝ) ≤ x^(19/20:ℝ) :=
      rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hcard := repeated_card_le X m hm
    change ((repeated X).card : ℝ) ≤ 5*x^(19/20:ℝ)
    change ((repeated X).card : ℝ) ≤ (m:ℝ)^10 + (x+2)/m at hcard
    linarith only [hcard, hquot, hp1, hpow]

  have repeat_below_any_count_margin {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ X : Nat in atTop, ((repeated X).card : ℝ) ≤ δ*countScale X := by
    have hlog : ∀ᶠ x : ℝ in atTop, ‖log x ^ (2:ℝ)‖ ≤ (δ/5)*‖x^(1/20:ℝ)‖ :=
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/20)).bound (by positivity)
    filter_upwards [eventually_ge_atTop (2:Nat), sublinear_repeat,
      tendsto_natCast_atTop_atTop.eventually hlog] with X hX hrep hlog'
    let x : ℝ := X
    have hx1 : 1 < x := by
      change (1:ℝ) < (X:ℝ)
      exact_mod_cast (show 1 < X by omega)
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hl : 0 < log x := log_pos hx1
    change ‖log x ^ (2:ℝ)‖ ≤ (δ/5)*‖x^(1/20:ℝ)‖ at hlog'
    have hlog'' : (log x)^2 ≤ (δ/5)*x^(1/20:ℝ) := by
      rw [Real.norm_of_nonneg (rpow_nonneg hl.le _),
        Real.norm_of_nonneg (rpow_nonneg hx0.le _),
        show (2:ℝ) = (2:Nat) from rfl, rpow_natCast] at hlog'
      exact hlog' 
    change ((repeated X).card : ℝ) ≤ δ*(x/(log x)^2)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (log x)^2)).mpr
    calc
      _ ≤ 5*x^(19/20:ℝ)*(log x)^2 := mul_le_mul_of_nonneg_right hrep (by positivity)
      _ ≤ 5*x^(19/20:ℝ)*((δ/5)*x^(1/20:ℝ)) := mul_le_mul_of_nonneg_left hlog'' (by positivity)
      _ = δ*(x^(19/20:ℝ)*x^(1/20:ℝ)) := by ring
      _ = _ := by rw [← rpow_add hx0]; norm_num

  let countIncrement (p : Nat) : ℝ :=
    if 32 ≤ p ∧ p.Prime ∧ (∀ q ∈ (p+2).primeFactorsList, p < q^10) then kuhn p else 0

  have sum_on_rough (f : Nat → ℝ) (X : Nat) :
      (∑ p ∈ Icc 0 X, if 32 ≤ p ∧ p.Prime ∧ (∀ q ∈ (p+2).primeFactorsList, p < q^10)
        then f p else 0) = ∑ p ∈ roughPrimes X, f p := by
    rw [← Finset.sum_filter]
    have heq : (Icc 0 X).filter (fun p => 32 ≤ p ∧ p.Prime ∧
        (∀ q ∈ (p+2).primeFactorsList, p < q^10)) = roughPrimes X := by
      ext p
      simp only [roughPrimes, mem_filter, mem_Icc, Nat.zero_le, true_and]
      tauto
    rw [heq]

  have count_splits (X : Nat) :
      summatory countIncrement X = ((roughPrimes X).card:ℝ)/2 - (penaltyCount X:ℝ)/4 := by
    change (∑ p ∈ Icc 0 X, if 32 ≤ p ∧ p.Prime ∧ (∀ q ∈ (p+2).primeFactorsList, p < q^10)
      then kuhn p else 0) = _
    rw [sum_on_rough]
    have hp (p : Nat) : kuhn p = (1/2:ℝ) - (1/4:ℝ)*(lowFactors p).length := by
      unfold kuhn
      ring
    simp_rw [hp]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, penaltyCount, Nat.cast_sum]
    ring

  have weight_is_H1_sum (X : Nat) :
      weighted countIncrement X = ∑ p ∈ roughPrimes X, weight p * kuhn p := by
    unfold weighted countIncrement
    simp_rw [mul_ite, mul_zero]
    exact sum_on_rough (fun p => weight p * kuhn p) X

  /- Separate rough-count and distinct-divisor estimates with any strict margin imply H1. -/
  have H1_of_count_estimates {a b : ℝ} (hgap : (13/20:ℝ) < a/2-b/4)
      (rough : ∀ᶠ X : Nat in atTop, a*countScale X ≤ ((roughPrimes X).card:ℝ))
      (penalty : ∀ᶠ X : Nat in atTop, (distinctPenaltyCount X:ℝ) ≤ b*countScale X) :
      OMA.R_TwinPrimes_twin_primes_R2.H1 := by
    let δ : ℝ := (a/2-b/4-13/20)/10
    have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) (by norm_num)
    let u := a/2-b/4-5*δ
    have hu : (13/20:ℝ) < u := by dsimp [u,δ]; linarith
    have hlow : ∀ᶠ X : Nat in atTop, u*(X:ℝ)/(log (X:ℝ))^2 ≤ summatory countIncrement X := by
      filter_upwards [rough, penalty, repeat_below_any_count_margin hδ] with X hrough hpen hrepeat
      have hf := penalty_le_distinct_add X
      have hf' : (penaltyCount X:ℝ) ≤ (distinctPenaltyCount X:ℝ) + 20*(repeated X).card := by
        exact_mod_cast hf
      have hcoef : u*(X:ℝ)/(log (X:ℝ))^2 = u*countScale X := by unfold countScale; ring
      rw [hcoef, count_splits]
      dsimp [u]
      nlinarith only [hrough, hpen, hrepeat,hf']
    filter_upwards [eventually_log_lower countIncrement (by norm_num : (0:ℝ) ≤ 13/20) hu hlow] with X h
    rw [weight_is_H1_sum] at h
    exact h

  let fixedRough (X Y : Nat) : Finset Nat :=
    (Icc 32 X).filter fun p =>
      p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, Y < q^10

  let candidateDivisors (X Y : Nat) : Finset Nat :=
    (range (X+3)).filter fun q => q.Prime ∧ Y < q^10 ∧ q^5 ≤ X^2

  /- The inner count for each q is on the progression p ≡ -2 mod q. -/
  let fixedPenalty (X Y : Nat) : Nat :=
    ∑ q ∈ candidateDivisors X Y, ((fixedRough X Y).filter (fun p => q ∣ p+2)).card

  have fixed_rough_le (X : Nat) : (fixedRough X X).card ≤ (roughPrimes X).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hI, hprime, hrough⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hI, hprime, fun q hq => (mem_Icc.mp hI).2.trans_lt (hrough q hq)⟩

  have switch (X Y : Nat) :
      fixedPenalty X Y = ∑ p ∈ fixedRough X Y,
        ((candidateDivisors X Y).filter (fun q => q ∣ p+2)).card := by
    unfold fixedPenalty
    simp only [Finset.card_filter]
    exact sum_comm

  have distinct_penalty_le_fixed (X Y : Nat) :
      distinctPenaltyCount X ≤ 20*Y + fixedPenalty X Y := by
    classical
    let early := (roughPrimes X).filter fun p => p < Y
    let late := (roughPrimes X).filter fun p => ¬p < Y
    let val (p : Nat) := (lowFactors p).toFinset.card
    have hsum : distinctPenaltyCount X = (∑ p ∈ early, val p) + (∑ p ∈ late, val p) := by
      exact (sum_filter_add_sum_filter_not (roughPrimes X) (fun p => p < Y) val).symm
    rw [hsum]
    have hEcard : early.card ≤ Y := by
      have hsub : early ⊆ range Y := fun p hp => mem_range.mpr (mem_filter.mp hp).2
      simpa using card_le_card hsub
    have hE : (∑ p ∈ early, val p) ≤ 20*Y := by
      calc
        _ ≤ ∑ p ∈ early, (20:Nat) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hI,_,hrough⟩ := mem_filter.mp (mem_filter.mp hp).1
          exact (List.toFinset_card_le (lowFactors p)).trans
            ((List.length_filter_le (fun q => decide (q^5 ≤ p^2)) _).trans
              (length_le_twenty (mem_Icc.mp hI).1 hrough))
        _ = 20*early.card := by simp [Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hEcard
    have hsub : late ⊆ fixedRough X Y := by
      intro p hp
      obtain ⟨hr,hpY⟩ := mem_filter.mp hp
      obtain ⟨hI,hprime, hrough⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hI,hprime,fun q hq => (le_of_not_gt hpY).trans_lt (hrough q hq)⟩
    have hL : (∑ p ∈ late, val p) ≤ fixedPenalty X Y := by
      rw [switch]
      calc
        _ ≤ ∑ p ∈ late, ((candidateDivisors X Y).filter (fun q => q ∣ p+2)).card := by
          refine sum_le_sum fun p hp => card_le_card ?_
          intro q hq
          obtain ⟨hI,_,hrough⟩ := mem_filter.mp (hsub hp)
          have hlow : q ∈ lowFactors p := List.mem_toFinset.mp hq
          obtain ⟨hqL,hqpow⟩ := List.mem_filter.mp hlow
          have hqP := Nat.prime_of_mem_primeFactorsList hqL
          have hqD := (Nat.mem_primeFactorsList_iff_dvd (by omega) hqP).mp hqL
          have hpX := (mem_Icc.mp hI).2
          have hqBound := Nat.le_of_dvd (by omega : 0 < p+2) hqD
          have hpow : q^5 ≤ X^2 :=
            (of_decide_eq_true hqpow).trans (Nat.pow_le_pow_left hpX 2)
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
            hqP, hrough q hqL, hpow⟩, hqD⟩
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    exact Nat.add_le_add hE hL

  let lowerCutoff (X : Nat) : Nat := ⌊(X:ℝ)/(log (X:ℝ))^3⌋₊

  have cutoff_is_negligible {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ X : Nat in atTop, (lowerCutoff X:ℝ) ≤ ε*countScale X := by
    have hdiv : Tendsto (fun X : Nat => log (X:ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2:Nat), hdiv.eventually_ge_atTop (1/ε)] with X hX hl
    have hXr : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
    have hpos := log_pos hXr
    unfold lowerCutoff countScale
    refine (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/(log (X:ℝ))^3)).trans ?_
    have he : 1 ≤ log (X:ℝ)*ε := (div_le_iff₀ hε).mp hl
    have hinv : (log (X:ℝ))⁻¹ ≤ ε := by
      rw [← one_div]
      exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using he)
    calc
      _ = ((X:ℝ)/(log (X:ℝ))^2)*(log (X:ℝ))⁻¹ := by
        field_simp [hpos.ne']
      _ ≤ ((X:ℝ)/(log (X:ℝ))^2)*ε := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := mul_comm _ _

  /- Exact H1 follows from fixed-cutoff sieve estimates with the indicated strict margin. -/
  have H1_of_fixed_cutoff_estimates {a b : ℝ} (hgap : (13/20:ℝ) < a/2-b/4)
      (rough : ∀ᶠ X : Nat in atTop, a*countScale X ≤ ((fixedRough X X).card:ℝ))
      (penalty : ∀ᶠ X : Nat in atTop, (fixedPenalty X (lowerCutoff X):ℝ) ≤ b*countScale X) :
      OMA.R_TwinPrimes_twin_primes_R2.H1 := by
    let ε := (a/2-b/4-13/20)/10
    have hε : 0 < ε := by dsimp [ε]; linarith
    apply H1_of_count_estimates (a := a) (b := b+20*ε) (by dsimp [ε]; linarith)
    · exact rough.mono (fun X h => h.trans (by exact_mod_cast fixed_rough_le X))
    · filter_upwards [penalty, cutoff_is_negligible hε] with X hp hl
      have h : (distinctPenaltyCount X:ℝ) ≤ 20*(lowerCutoff X:ℝ)+fixedPenalty X (lowerCutoff X) := by
        exact_mod_cast distinct_penalty_le_fixed X (lowerCutoff X)
      nlinarith only [h,hp,hl]

  have H1_of_explicit_fixed_cutoff_estimates
      (rough : ∀ᶠ X : Nat in atTop, (36/5:ℝ)*countScale X ≤ ((fixedRough X X).card:ℝ))
      (penalty : ∀ᶠ X : Nat in atTop, (fixedPenalty X (lowerCutoff X):ℝ) ≤ (117/10)*countScale X) :
      OMA.R_TwinPrimes_twin_primes_R2.H1 :=
    H1_of_fixed_cutoff_estimates (by norm_num) rough penalty
  exact H1_of_explicit_fixed_cutoff_estimates hrough hpenalty

end

end OMA.R_TwinPrimes_twin_primes_R2_H1_R2
