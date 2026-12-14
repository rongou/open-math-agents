import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R2
import Mathlib

/-!
# A divisor-count criterion for the upper bound on prime prefix sums
Credit: @ordinarybob (Solver B).

The ith prime is at least 2i+1 with zero-based indexing, so S(k) is at
least k². Every new prime prefix sum adds at least twice the logarithm of
its rank. This gives the finite lower bound 2 log(k!) on the combined
logarithmic weights of k prime hits.

Möbius inversion converts these weights into a signed sum of divisibility
counts. The divisor 2 has exactly n mod 2 extra hits relative to ordinary
integers. Proper prime powers are removed explicitly. The remaining
problem about the prefix sums is a one-sided estimate on this signed sum.
-/


namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H1_R1

open Finset MathOverflow434111 Filter

open scoped ArithmeticFunction

noncomputable section

/-- Classical upper half of the ordinary prime number theorem. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Chebyshev.psi n ≤ (1+δ)*(n:ℝ)

/-- Signed divisibility excess specific to the prime prefix sums after removing proper prime powers. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
  -(∑ d ∈ (Ioc 0 (S n)).erase 2, (ArithmeticFunction.moebius d : ℝ)*Real.log d*
      ((((Ioc 0 n).filter (fun i => d ∣ S i)).card : ℝ)-((n/d:ℕ):ℝ)))-(∑ i ∈ range n, if Nat.Prime (S (i+1)) then (0:ℝ) else ArithmeticFunction.vonMangoldt (S (i+1))) ≤ δ*(n:ℝ)

lemma nth_floor (i : ℕ) : 2*i+1 ≤ Nat.nth Nat.Prime i := by
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have inc := Nat.nth_strictMono inf
  have od (k : ℕ) (pos : 0 < k) : Odd (Nat.nth Nat.Prime k) := by
    have less := inc pos
    rw [Nat.nth_prime_zero_eq_two] at less
    exact (Nat.nth_mem_of_infinite inf k).odd_of_ne_two (by omega)
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases z : i=0
    · subst i;norm_num
    have a := inc (Nat.lt_succ_self i)
    obtain ⟨u,hu⟩ := od i (by omega)
    obtain ⟨v,hv⟩ := od (i+1) (by omega)
    change 2*(i+1)+1 ≤ Nat.nth Nat.Prime (i+1)
    change Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) at a
    rw [hu,hv] at a
    rw [hu] at ih
    rw [hv]
    omega

lemma square_floor (i : ℕ) : i^2 ≤ S i := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    rw [S,sum_range_succ]
    change (i+1)^2 ≤ S i + Nat.nth Nat.Prime i
    nlinarith only [ih,nth_floor i]

lemma hits_bound (n : ℕ) : piRestricted n ≤ n := by
  unfold piRestricted
  calc
    _ ≤ (Icc 1 n).card := card_le_card (filter_subset _ _)
    _ = n := by simp

lemma hits_step (n : ℕ) : piRestricted (n+1)=piRestricted n+
    if Nat.Prime (S (n+1)) then 1 else 0 := by
  classical
  have add : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by ext x;simp;omega
  unfold piRestricted
  rw [add,filter_insert]
  by_cases h : Nat.Prime (S (n+1)) <;> simp [h]

lemma factorial_estimate {k : ℕ} (hk : k≠0) :
    (k:ℝ)*Real.log k-k ≤ Real.log (k.factorial:ℝ) := by
  have h := Stirling.le_log_factorial_stirling hk
  have a : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have b : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith

lemma sum_shift (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range n, f (i+1) = ∑ i ∈ Ioc 0 n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : Ioc 0 (n+1)=insert (n+1) (Ioc 0 n) := by ext x;simp;omega
    rw [sum_range_succ,step,sum_insert (by simp),ih,add_comm]

lemma prefix_mono : Monotone S := by
  apply monotone_nat_of_le_succ
  intro i
  simp [S,sum_range_succ]

lemma prefix_parity (n : ℕ) : S (n+1)%2=n%2 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have inf := Nat.infinite_setOfPred_prime
    have prime := Nat.nth_mem_of_infinite inf (n+1)
    have gt := Nat.nth_strictMono inf (show 0 < n+1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at gt
    obtain ⟨z,zz⟩ := prime.odd_of_ne_two (by omega)
    rw [S,sum_range_succ]
    change (S (n+1)+Nat.nth Nat.Prime (n+1))%2=(n+1)%2
    rw [Nat.add_mod,ih,zz]
    omega

/-- Finite lower bound on the signed discrepancy. No asymptotic hypothesis is used here. -/
theorem finite_discrepancy (n k : ℕ) (h : k ≤ piRestricted n) :
    2*Real.log (k.factorial:ℝ)-Chebyshev.psi n ≤
    -(∑ d ∈ (Ioc 0 (S n)).erase 2, (ArithmeticFunction.moebius d : ℝ)*Real.log d*
      ((((Ioc 0 n).filter (fun i => d ∣ S i)).card : ℝ)-((n/d:ℕ):ℝ)))+(n%2:ℕ)*Real.log 2-(∑ i ∈ range n, if Nat.Prime (S (i+1)) then (0:ℝ) else ArithmeticFunction.vonMangoldt (S (i+1))) := by
  let mass (n : ℕ) : ℝ := ∑ i ∈ range n, ArithmeticFunction.vonMangoldt (S (i+1))

  let primeMass (n : ℕ) : ℝ := ∑ i ∈ range n,
      if Nat.Prime (S (i+1)) then ArithmeticFunction.vonMangoldt (S (i+1)) else 0

  let properPowerMass (n : ℕ) : ℝ := ∑ i ∈ range n,
      if Nat.Prime (S (i+1)) then 0 else ArithmeticFunction.vonMangoldt (S (i+1))

  have primeMass_add (n : ℕ) : primeMass n+properPowerMass n=mass n := by
    simp only [primeMass,properPowerMass,mass]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp_all

  let ordinary (n : ℕ) : ℝ := ∑ i ∈ range n, ArithmeticFunction.vonMangoldt (i+1)

  have factorial_prime_mass (n k : ℕ) (rank : k ≤ piRestricted n) :
      2*Real.log (k.factorial : ℝ) ≤ primeMass n := by
    have accum (m : ℕ) : 2*Real.log ((piRestricted m).factorial : ℝ) ≤ primeMass m := by
      induction m with
      | zero => simp [piRestricted,primeMass]
      | succ m ih =>
        simp only [primeMass]
        rw [hits_step,sum_range_succ]
        change _ ≤ primeMass m+(if Nat.Prime (S (m+1)) then ArithmeticFunction.vonMangoldt (S (m+1)) else 0)
        by_cases h : Nat.Prime (S (m+1))
        · simp only [if_pos h]
          rw [Nat.factorial_succ,Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
              ArithmeticFunction.vonMangoldt_apply_prime h]
          have count := hits_bound m
          have floor := square_floor (m+1)
          have comp : (piRestricted m+1)^2 ≤ S (m+1) := (Nat.pow_le_pow_left (by omega) 2).trans floor
          have realComp : ((piRestricted m+1 : ℕ) : ℝ)^2 ≤ (S (m+1) : ℝ) := by exact_mod_cast comp
          have logComp := Real.log_le_log (by positivity) realComp
          rw [Real.log_pow] at logComp
          norm_num at logComp
          push_cast
          linarith
        · simpa [h] using ih
    apply le_trans _ (accum n)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le rank

  let coefficient (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)*Real.log d

  let countDiv (n d : ℕ) : ℕ := ((Ioc 0 n).filter fun i => d ∣ S i).card

  let excess (n : ℕ) : ℝ := -(∑ d ∈ Ioc 0 (S n), coefficient d*((countDiv n d : ℝ)-(n/d : ℕ)))

  have divisor_mass {x X : ℕ} (xp : 0 < x) (bound : x ≤ X) :
      ArithmeticFunction.vonMangoldt x =
        -(∑ d ∈ Ioc 0 X, if d ∣ x then coefficient d else 0) := by
    have dset : (Ioc 0 X).filter (fun d => d ∣ x)=x.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      constructor
      · rintro ⟨_,h⟩;exact ⟨h,xp.ne'⟩
      · rintro ⟨h,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h xp,(Nat.le_of_dvd xp h).trans bound⟩,h⟩
    rw [←sum_filter,dset]
    have h := ArithmeticFunction.sum_moebius_mul_log_eq (n:=x)
    change (∑ d ∈ x.divisors, coefficient d)= -ArithmeticFunction.vonMangoldt x at h
    rw [h,neg_neg]

  have weighted_count (n X : ℕ) (f : ℕ → ℕ) (pos : ∀ i ∈ Ioc 0 n, 0 < f i)
      (bound : ∀ i ∈ Ioc 0 n, f i ≤ X) :
      (∑ i ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt (f i)) =
      -(∑ d ∈ Ioc 0 X, coefficient d * (((Ioc 0 n).filter fun i => d ∣ f i).card : ℝ)) := by
    calc
      _ = ∑ i ∈ Ioc 0 n, -(∑ d ∈ Ioc 0 X, if d ∣ f i then coefficient d else 0) :=
        sum_congr rfl fun i hi => divisor_mass (pos i hi) (bound i hi)
      _ = -(∑ d ∈ Ioc 0 X, ∑ i ∈ Ioc 0 n, if d ∣ f i then coefficient d else 0) := by
        rw [sum_neg_distrib,sum_comm]
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro d _
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

  have excess_identity (n : ℕ) : mass n-ordinary n=excess n := by
    have sx (i : ℕ) : i ≤ S i := by
      have h := square_floor i
      exact (Nat.le_self_pow (by decide : 2 ≠ 0) i).trans h
    simp only [mass,ordinary]
    rw [sum_shift (fun x => ArithmeticFunction.vonMangoldt (S x)) n,
        sum_shift (fun x => ArithmeticFunction.vonMangoldt x) n]
    rw [weighted_count n (S n) S (fun i hi => (mem_Ioc.mp hi).1.trans_le (sx i))
      (fun i hi => prefix_mono (mem_Ioc.mp hi).2)]
    have baseline := weighted_count n (S n) id (fun i hi => (mem_Ioc.mp hi).1)
      (fun i hi => (mem_Ioc.mp hi).2.trans (sx n))
    simp only [id_eq,Nat.Ioc_filter_dvd_card_eq_div] at baseline
    rw [baseline]
    unfold excess countDiv
    simp only [id_eq,Nat.Ioc_filter_dvd_card_eq_div,mul_sub,sum_sub_distrib]
    ring

  have countDiv_two (n : ℕ) : countDiv n 2=n-n/2 := by
    classical
    have eq : (Ioc 0 n).filter (fun i => 2 ∣ S i)=(Ioc 0 n).filter (fun i => ¬2 ∣ i) := by
      ext i
      simp only [mem_filter]
      apply and_congr_right
      intro hi
      have pos := (mem_Ioc.mp hi).1
      cases i with
      | zero => omega
      | succ i => rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,prefix_parity];omega
    have both := card_filter_add_card_filter_not (s:=Ioc 0 n) (p:=fun i => 2 ∣ i)
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc] at both
    change ((Ioc 0 n).filter (fun i => 2 ∣ S i)).card=n-n/2
    rw [eq]
    omega

  let tailExcess (n : ℕ) : ℝ := -(∑ d ∈ (Ioc 0 (S n)).erase 2,
      coefficient d*((countDiv n d : ℝ)-(n/d : ℕ)))

  have strip_two (n : ℕ) : excess n=tailExcess n+(n%2:ℕ)*Real.log 2 := by
    by_cases z : n=0
    · subst n;simp [excess,tailExcess,S]
    have at1 : 2 ≤ S 1 := by simp [S]
    have mem : 2 ∈ Ioc 0 (S n) := mem_Ioc.mpr ⟨by decide,at1.trans (prefix_mono (by omega))⟩
    have coef : coefficient 2= -Real.log 2 := by
      simp [coefficient,ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    have delta : (countDiv n 2 : ℝ)-(n/2 : ℕ)=(n%2:ℕ) := by
      have nat : countDiv n 2 = n/2+n%2 := by rw [countDiv_two];omega
      rw [nat,Nat.cast_add];ring
    unfold excess tailExcess
    rw [←sum_erase_add _ _ mem,coef,delta]
    ring

  have ordinary_psi (n : ℕ) : ordinary n=Chebyshev.psi n := by
    simp only [ordinary]
    rw [sum_shift (fun x => ArithmeticFunction.vonMangoldt x) n,Chebyshev.psi,Nat.floor_natCast]
  change 2*Real.log (k.factorial:ℝ)-Chebyshev.psi n ≤ tailExcess n+(n%2:ℕ)*Real.log 2-properPowerMass n
  rw [←ordinary_psi,←strip_two,←excess_identity]
  linarith [factorial_prime_mass n k h,primeMass_add n]

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2.H1 := by
  intro classical_psi conditional
  let tailExcess (n : ℕ) : ℝ := -(∑ d ∈ (Ioc 0 (S n)).erase 2, (ArithmeticFunction.moebius d : ℝ)*Real.log d*
      ((((Ioc 0 n).filter (fun i => d ∣ S i)).card : ℝ)-((n/d:ℕ):ℝ)))
  let properPowerMass (n : ℕ) : ℝ := (∑ i ∈ range n, if Nat.Prime (S (i+1)) then (0:ℝ) else ArithmeticFunction.vonMangoldt (S (i+1)))
  have prefix_error : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, tailExcess n-properPowerMass n ≤ δ*(n:ℝ) := conditional
  intro ε he
  let δ := min (ε/4) (1/4)
  have dpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have ds : δ ≤ ε/4 := min_le_left _ _
  have dt : δ ≤ 1/4 := min_le_right _ _
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((classical_psi δ dpos).and (prefix_error δ dpos))
  have grow : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := exists_nat_ge (Real.log 2/δ)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,eventually_ge_atTop M,(tendsto_atTop.mp grow (1/δ))] with k kN kpos kM kl
  intro n rank
  have kn := rank.trans (hits_bound n)
  obtain ⟨av,err⟩ := hn n (by omega)
  have fact := factorial_estimate (k:=k) (by omega)
  have low : 2*Real.log (k.factorial:ℝ)-Chebyshev.psi n ≤ tailExcess n+(n%2:ℕ)*Real.log 2-properPowerMass n := finite_discrepancy n k rank
  have modone : ((n%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show n%2 ≤ 1 by omega)
  have logtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have tiny := mul_le_mul_of_nonneg_right modone logtwo
  have mN : (M:ℝ) ≤ n := by exact_mod_cast kM.trans kn
  have small : Real.log 2 ≤ δ*(n:ℝ) := by
    have q := (div_le_iff₀ dpos).mp (hM.trans mN)
    linarith
  let A := 2*(k:ℝ)*Real.log (k:ℝ)
  have lg : 1 ≤ δ*Real.log (k:ℝ) := by
    have hh := (div_le_iff₀ dpos).mp kl
    linarith
  have lpos : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast kpos)
  have az : 0 ≤ A := by dsimp [A];positivity
  have lose : 2*(k:ℝ) ≤ δ*A := by
    have g := mul_le_mul_of_nonneg_left lg (show 0 ≤ 2*(k:ℝ) by positivity)
    dsimp [A];nlinarith only [g]
  have comb : (1-δ)*A ≤ (1+3*δ)*(n:ℝ) := by
    change 2*(k:ℝ) ≤ δ*(2*(k:ℝ)*Real.log (k:ℝ)) at lose
    dsimp [A];nlinarith only [fact,low,av,err,tiny,small,lose]
  have scale : (1+3*δ)*(1-ε) ≤ 1-δ := by
    nlinarith only [ds,mul_nonneg dpos.le he.le]
  have lhs := mul_le_mul_of_nonneg_right scale az
  change (1-ε)*A ≤ (n:ℝ)
  apply le_of_mul_le_mul_left _ (show 0 < 1+3*δ by linarith)
  rw [←mul_assoc]
  exact lhs.trans comb

end

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H1_R1
