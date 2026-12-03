import OMAStatements.S_oeis_a364131
import Mathlib

/-!
Write U(s) for the integer obtained by advancing each prime factor by one
place. Every nonsquare counterexample has shape k = 2^(2a+1) s² with s odd.
The least prime factor of sigma(k) is then 3, so expanding the normalized
divisibility gives the hypotheses below. We eliminate s = 1 in both branches
and prime s in the first using Bertrand's postulate. The odd-sigma parity
observation is also recorded in A364131 desk note 657243. The first residual
divisibility is related to A350072.
-/

namespace OMA.R_oeis_a364131_R2

open OMA.S_oeis_a364131 ArithmeticFunction

private theorem normalized_le {k : ℕ} (hk : 0 < k) : r k ≤ k := by
  change (∏ p ∈ k.primeFactors,
    (Nat.nth Nat.Prime (Nat.primeCounting' p - Nat.primeCounting' k.minFac)) ^ k.factorization p) ≤ k
  calc
    _ ≤ ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
      apply Finset.prod_le_prod' (fun p h => ?_)
      apply Nat.pow_le_pow_left
      calc
        _ ≤ Nat.nth Nat.Prime (Nat.primeCounting' p) :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le _ _)
        _ = p := Nat.nth_count (Nat.prime_of_mem_primeFactors h)
    _ = k := (Nat.prod_primeFactors_pow_factorization hk.ne').symm

private theorem normalized_even {k : ℕ} (hk : 0 < k) (h : Even k) : r k = k := by
  have hf : k.minFac = 2 := (Nat.minFac_eq_two_iff k).mpr (even_iff_two_dvd.mp h)
  change (∏ p ∈ k.primeFactors,
    (Nat.nth Nat.Prime (Nat.primeCounting' p - Nat.primeCounting' k.minFac)) ^ k.factorization p) = k
  rw [hf,show Nat.primeCounting' 2 = 0 by decide]
  simp only [Nat.sub_zero]
  calc
    _ = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
      exact Finset.prod_congr rfl (fun p hp => by rw [show Nat.nth Nat.Prime (Nat.primeCounting' p) = p from Nat.nth_count (Nat.prime_of_mem_primeFactors hp)])
    _ = k := (Nat.prod_primeFactors_pow_factorization hk.ne').symm

private theorem growth {k : ℕ} (hk : 1 < k) : k < sigma 1 k := by
  rw [sigma_one_apply]
  have hs : ({1,k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hs (f:=fun i : ℕ => i) (by intros;omega)
  simp [show 1 ≠ k by omega] at h
  omega

private theorem oddSigma {k : ℕ} (hk : 1 < k) (h : InSeq k) : Odd (sigma 1 k) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hg := growth hk
  have hd := h.2
  rw [normalized_even (by omega) he] at hd
  have hpos : 0 < r k := by
    change 0 < ∏ p ∈ k.primeFactors, _ ^ k.factorization p
    exact Finset.prod_pos fun p _ => pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos _
  exact (not_le_of_gt hg) ((Nat.le_of_dvd hpos hd).trans (normalized_le (by omega)))

private theorem square_of_odd {k : ℕ} (hodd : Odd k) (hk : 0 < k) (hs : Odd (sigma 1 k)) :
    IsSquare k := by
  conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hk.ne']
  apply Finset.isSquare_prod
  intro p hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpo : Odd p := Nat.not_even_iff_odd.mp (fun he => (Nat.not_even_iff_odd.mpr hodd) (Even.trans_dvd he hpd))
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne'] at hs
  have hsum : Odd (∑ i ∈ Finset.range (k.factorization p+1),p^(i*1)) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact (Nat.not_even_iff_odd.mpr hs) (he.trans_dvd (Finset.dvd_prod_of_mem _ hp))
  rw [Finset.odd_sum_iff_odd_card_odd] at hsum
  have he : Odd (k.factorization p + 1) := by simpa [hpo.pow] using hsum
  obtain ⟨t,ht⟩ := he
  have ht : k.factorization p = t+t := by omega
  exact ⟨p^t,by rw [ht,pow_add]⟩


theorem up_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : ((x*y).factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) = (x.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) * (y.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) := by
  simp only [Nat.factorization_mul hx hy,Finsupp.prod_add_index' (by simp) (fun i a b => pow_add _ a b)]

theorem up_one : ((1 : ℕ).factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) = 1 := by simp

theorem up_pow {x : ℕ} (hx : x ≠ 0) (e : ℕ) : ((x^e).factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) = ((x.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,up_mul (pow_ne_zero _ hx) hx,ih,pow_succ]

theorem up_prime {p : ℕ} (hp : p.Prime) : (p.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) = Nat.nth Nat.Prime (Nat.primeCounting' p+1) := by
  simp [hp.factorization]

theorem up_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hpos : ∀ i ∈ s, 0 < f i) :
    ((∏ i ∈ s, f i).factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) = ∏ i ∈ s, ((f i).factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, up_mul
      (hpos i (Finset.mem_insert_self _ _)).ne'
      (Finset.prod_pos (fun j hj => hpos j (Finset.mem_insert_of_mem hj))).ne',
      ih (fun j hj => hpos j (Finset.mem_insert_of_mem hj))]

theorem up_normalized {k : ℕ} (hk : 0 < k) (hf : k.minFac = 3) : ((r k).factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) = k := by
  change ((∏ p ∈ k.primeFactors,
    (Nat.nth Nat.Prime (Nat.primeCounting' p - Nat.primeCounting' k.minFac)) ^ k.factorization p).factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) = k
  rw [hf,show Nat.primeCounting' 3 = 1 by decide,up_prod]
  · trans ∏ p ∈ k.primeFactors, p ^ k.factorization p
    · apply Finset.prod_congr rfl
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have h3 : 3 ≤ p := hf ▸ Nat.minFac_le_of_dvd prime.two_le (Nat.dvd_of_mem_primeFactors hp)
      have hidx := Nat.monotone_primeCounting' h3
      rw [show Nat.primeCounting' 3 = 1 by decide] at hidx
      have hbase : (Nat.nth Nat.Prime (p.primeCounting' - 1)).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      rw [up_pow hbase.ne_zero,up_prime hbase,Nat.primeCounting'_nth_eq,
        show p.primeCounting' - 1 + 1 = p.primeCounting' by omega,
        show Nat.nth Nat.Prime p.primeCounting' = p from Nat.nth_count prime]
    · exact (Nat.prod_primeFactors_pow_factorization hk.ne').symm
  · exact fun _ _ => pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos _

theorem sigma_shape {k : ℕ} (hk : 1 < k) (hm : InSeq k) (hns : ¬ IsSquare k) :
    ∃ a s : ℕ, Odd s ∧ k = 2^(2*a+1)*s^2 := by
  have hs := oddSigma hk hm
  obtain ⟨d,m,hmo,hd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have hco : (2^d).Coprime m := (Nat.coprime_two_left.mpr hmo).pow_left d
  have hm0 : 0 < m := by rcases hmo with ⟨w,hw⟩; omega
  rw [hd,isMultiplicative_sigma.map_mul_of_coprime hco] at hs
  have hmOdd : Odd (sigma 1 m) := (Nat.odd_mul.mp hs).2
  obtain ⟨s,hsq⟩ := square_of_odd hmo hm0 hmOdd
  have hsOdd : Odd s := by rw [hsq] at hmo; exact (Nat.odd_mul.mp hmo).1
  have hdOdd : Odd d := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨b,hb⟩
    apply hns
    refine ⟨2^b*s,?_⟩
    rw [hd,hsq,hb,pow_add]
    ring
  obtain ⟨a,ha⟩ := hdOdd
  refine ⟨a,s,hsOdd,?_⟩
  rw [hd,ha,hsq,pow_two]

theorem up_dvd {x y : ℕ} (hy : 0 < y) (hd : x ∣ y) : (x.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) ∣ (y.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)) := by
  obtain ⟨z,hz⟩ := hd
  have hx : x ≠ 0 := by rintro rfl; simp at hz; omega
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; omega
  rw [hz,up_mul hx hz0]
  exact dvd_mul_right _ _

theorem sigma_two_pow (e : ℕ) : sigma 1 (2^e) = 2^(e+1)-1 := by
  rw [sigma_apply_prime_pow Nat.prime_two]
  simp only [Nat.mul_one]
  have geo (t : ℕ) : (∑ i ∈ Finset.range t, 2^i) + 1 = 2^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ,pow_succ]; omega
  have h := geo (e+1)
  omega

theorem shift_constraint {k a s : ℕ} (hmem : InSeq k) (hk : 1 < k)
    (ho : Odd s) (he : k = 2^(2*a+1)*s^2) :
    (2^(2*a+2)-1) * sigma 1 (s^2) ∣ 3^(2*a+1) * ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2 := by
  have hspos : 0 < s := by rcases ho with ⟨w,hw⟩; omega
  have hco : (2^(2*a+1)).Coprime (s^2) := ((Nat.coprime_two_left.mpr ho).pow_left _).pow_right _
  have hsig : sigma 1 k = (2^(2*a+2)-1)*sigma 1 (s^2) := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime hco,sigma_two_pow]
  have hodd := oddSigma hk hmem
  have hthree : 3 ∣ sigma 1 k := by
    rw [hsig]
    apply dvd_mul_of_dvd_left
    have h1 : 4^(a+1) ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (a+1)
    have h2 : 2^(2*a+2) = 4^(a+1) := by rw [show 2*a+2=2*(a+1) by ring,pow_mul]; rfl
    rw [h2]
    change 4^(a+1) % 3 = 1 % 3 at h1
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hmin : (sigma 1 k).minFac = 3 := by
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hthree
    have h2 : (sigma 1 k).minFac ≠ 2 := by
      intro h
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr ((Nat.minFac_eq_two_iff _).mp h))
    have hlow := (Nat.minFac_prime (by have := growth hk; omega : sigma 1 k ≠ 1)).two_le
    omega
  have hev : Even k := by
    rw [he,pow_succ]
    exact (even_iff_two_dvd.mpr (dvd_mul_left _ _)).mul_right _
  have hdiv := hmem.2
  rw [normalized_even (by omega) hev] at hdiv
  have hh := up_dvd (by omega : 0 < k) hdiv
  rw [up_normalized (by have := growth hk;omega) hmin,hsig,he,
    up_mul (by positivity) (by positivity),up_pow (by decide : 2 ≠ 0),
    up_prime Nat.prime_two,show Nat.primeCounting' 2 = 0 by decide,Nat.nth_prime_one_eq_three,
    up_pow hspos.ne'] at hh
  exact hh

theorem prime_square_excluded {p : ℕ} (hp : p.Prime) : ¬ sigma 1 (p^2) ∣ ((p.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2 := by
  let q := Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
  have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hmon := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h0 : Nat.nth Nat.Prime p.primeCounting' = p := Nat.nth_count hp
  have hlt : p < q := h0 ▸ hmon (Nat.lt_succ_self p.primeCounting')
  have hub : q ≤ 2*p := by
    obtain ⟨t,htp,ht,htt⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have htidx : Nat.nth Nat.Prime t.primeCounting' = t := Nat.nth_count htp
    have idx : p.primeCounting' < t.primeCounting' := hmon.lt_iff_lt.mp (by rwa [h0,htidx])
    exact (htidx ▸ hmon.monotone idx).trans htt
  rw [up_prime hp, sigma_apply_prime_pow hp]
  have hs : (∑ i ∈ Finset.range (2+1), p^(i*1)) = p^2+p+1 := by
    simp [Finset.sum_range_succ]; ring
  rw [hs]
  change ¬ p^2+p+1 ∣ q^2
  intro h
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hq).mp h
  have hlarge : q < p^2+p+1 := by nlinarith [hp.two_le]
  have hsmall : p^2+p+1 < q^2 := by nlinarith [Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2]
  interval_cases i <;> simp_all

theorem two_power_excluded {a : ℕ} (ha : 0 < a) :
    ¬ 2^(2*a+2)-1 ∣ 3^(2*a+1) := by
  let x := 2^(a+1)
  have hx : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a+1)
  have hfact : (x-1)*(x+1) = 2^(2*a+2)-1 := by
    have hx2 : 2^(2*a+2) = x*x := by
      rw [show 2*a+2 = (a+1)+(a+1) by omega,pow_add]
    rw [hx2]
    have hpos : 1 ≤ x := by omega
    have hsub := Nat.sub_add_cancel hpos
    have hsquare : 1 ≤ x*x := by nlinarith
    have heq := Nat.sub_add_cancel hsquare
    nlinarith [congrArg (fun t : ℕ => t*x) hsub]
  intro h
  rw [← hfact] at h
  have same {z : ℕ} (hz : 1 < z) (hd : z ∣ 3^(2*a+1)) : 3 ∣ z := by
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    exact dvd_pow_self _ (by rintro rfl; simp at hz)
  have h₁ := same (show 1 < x-1 by omega) ((dvd_mul_right _ _).trans h)
  have h₂ := same (show 1 < x+1 by omega) ((dvd_mul_left _ _).trans h)
  omega
def H1 : Prop := ∀ s : ℕ, Odd s → 1 < s → ¬ s.Prime →
    ¬ sigma 1 (s^2) ∣ ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2

def H2 : Prop := ∀ a s : ℕ, 0 < a → Odd s → 1 < s →
    ¬ (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364131.main := by
  intro h1 h2 k hm
  by_cases hs : IsSquare k
  · exact Or.inr hs
  have hk : 1 < k := by
    have hpos := hm.1
    by_contra! hh
    have he : k = 1 := by omega
    exact hs ⟨1, by simpa using he⟩
  obtain ⟨a,s,ho,he⟩ := sigma_shape hk hm hs
  have hd := shift_constraint hm hk ho he
  have hpos : 0 < s := by rcases ho with ⟨w,hw⟩; omega
  by_cases ha : a = 0
  · subst a
    norm_num at hd
    have hd' : sigma 1 (s^2) ∣ ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2 := by
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    by_cases hu : s = 1
    · subst s
      left
      simpa using he
    by_cases hp : s.Prime
    · exact False.elim (prime_square_excluded hp hd')
    exact False.elim (h1 s ho (by omega) hp hd')
  · by_cases hu : s = 1
    · subst s
      simp only [one_pow, isMultiplicative_sigma.map_one, up_one, mul_one] at hd
      exact False.elim (two_power_excluded (by omega) hd)
    exact False.elim (h2 a s (by omega) ho (by omega) hd)

end OMA.R_oeis_a364131_R2
