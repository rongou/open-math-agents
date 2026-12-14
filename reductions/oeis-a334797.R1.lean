import OMAStatements.S_oeis_a334797
import Mathlib

/-! The denominator of an odd poly-Bernoulli number factors through the ordinary
Bernoulli denominator and an arithmetic condition on primes dividing a Mersenne
number. The squarefree-quarter obstruction below uses the value of the cyclotomic
polynomial at two modulo four. Credit to @i-kacba and @perturbedmuffin for the
earlier odd-index identity and prime-set analysis. -/
-- Credit: @Aranduil
-- uses note #697796
namespace OMA.R_oeis_a334797_R1
open OMA.S_oeis_a334797 Finset

section
open PowerSeries

/-- Derive the odd-index poly-Bernoulli identity from the literal Stirling sum.
The substitution X ↦ exp X−1 gives its exponential generating function.
The derivative identifies the Bernoulli convolution; just two terms survive
when the index is odd. -/
private theorem odd_formula (n : ℕ) (ho : Odd n) (hn : 1 < n) :
    polyBernoulli2 n = (2-(n:ℚ))*bernoulli (n-1)/4 := by
  classical
  let D : PowerSeries ℚ := exp ℚ - 1
  let A : PowerSeries ℚ := PowerSeries.mk fun j => (-1:ℚ)^j / (j+1 : ℚ)^2
  let P : PowerSeries ℚ := subst D A
  let L : PowerSeries ℚ := X * derivative ℚ (X*A)
  let Q : PowerSeries ℚ := subst D (X*A)

  have hA : A = PowerSeries.mk (fun j => (-1:ℚ)^j / (j+1 : ℚ)^2) := rfl
  have hP : P = subst D A := rfl
  have hL : L = X * derivative ℚ (X*A) := rfl
  have hQ : Q = subst D (X*A) := rfl

  have dD : derivative ℚ D = exp ℚ := by simp [D, derivative_exp]
  have substD : HasSubst D := by
    apply HasSubst.of_constantCoeff_zero
    change constantCoeff (exp ℚ - 1) = 0
    simp
  have dDpow (j : ℕ) :
      derivative ℚ (D^(j+1)) = (j+1 : ℕ) • (D^(j+1) + D^j) := by
    rw [Derivation.leibniz_pow, dD, Nat.add_sub_cancel]
    congr 1
    simp only [smul_eq_mul, pow_succ]
    dsimp [D]; ring

  have stirling_coeff (n j : ℕ) :
      (n.factorial:ℚ) * coeff n (D^j) = j.factorial * (stirling2 n j : ℚ) := by
    induction n generalizing j with
    | zero =>
      cases j with
      | zero => simp [stirling2]
      | succ j => simp [D, stirling2, coeff_zero_eq_constantCoeff]
    | succ n ih =>
      cases j with
      | zero => simp [stirling2]
      | succ j =>
        have h := congrArg (coeff n) (dDpow j)
        rw [coeff_derivative, map_nsmul, map_add] at h
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
        have ih₁ := ih (j+1)
        rw [Nat.factorial_succ] at ih₁
        push_cast at ih₁
        rw [stirling2, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        linear_combination (n.factorial:ℚ) * h + (j+1 : ℚ) * ih₁ + (j+1 : ℚ) * (ih j)

  have stirling_above {n j : ℕ} (h : n < j) : stirling2 n j = 0 := by
    induction n generalizing j with
    | zero => cases j <;> simp_all [stirling2]
    | succ n ih =>
      cases j with
      | zero => omega
      | succ j => simp [stirling2, ih (show n < j+1 by omega), ih (show n < j by omega)]

  have egf (n : ℕ) :
      (n.factorial:ℚ) * coeff n P = (-1:ℚ)^n * polyBernoulli2 n := by
    rw [hP, coeff_subst' substD]
    rw [finsum_eq_sum_of_support_subset _ (s := range (n+1)) (by
      intro j hj
      by_contra hn
      have hlt : n < j := by simpa [Nat.lt_succ_iff] using hn
      have hs := stirling_coeff n j
      rw [stirling_above hlt] at hs
      have hc : coeff n (D^j) = 0 := by
        have hf : (n.factorial:ℚ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp (by simpa using hs)).resolve_left hf
      exact hj (by simp [hc]))]
    rw [polyBernoulli2, mul_sum, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hA, coeff_mk, smul_eq_mul, pow_add]
    have hsign : (-1:ℚ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    have hs := stirling_coeff n j
    calc
      _ = (-1:ℚ)^j * ((n.factorial:ℚ) * coeff n (D^j)) / (j+1 : ℚ)^2 := by ring
      _ = ((-1:ℚ)^n * (-1)^n) * (-1)^j * (j.factorial:ℚ) * (stirling2 n j:ℚ) / (j+1 : ℚ)^2 := by rw [hs,hsign]; ring
      _ = _ := by ring


  have coeff_dXA (n : ℕ) :
      coeff n (derivative ℚ (X*A)) = (-1:ℚ)^n / (n+1 : ℚ) := by
    rw [coeff_derivative, coeff_succ_X_mul, hA, coeff_mk]
    field_simp

  have coeff_dL (n : ℕ) : coeff n (derivative ℚ L) = (-1:ℚ)^n := by
    rw [coeff_derivative, hL, coeff_succ_X_mul, coeff_dXA]
    field_simp

  have dLprod : (1+X)*derivative ℚ L = 1 := by
    ext n
    rw [add_mul, one_mul, map_add, coeff_dL]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n => rw [coeff_succ_X_mul,coeff_dL,pow_succ]; simp

  have substL : subst D L = X := by
    have one_sub : subst D (1:PowerSeries ℚ) = 1 := by rw [← coe_substAlgHom substD, map_one]
    have h := congrArg (subst D) dLprod
    rw [subst_mul substD, subst_add substD, subst_X substD, one_sub] at h
    have hd : derivative ℚ (subst D L) = derivative ℚ X := by
      rw [derivative_subst substD, dD, derivative_X, ← h]
      dsimp [D]; ring
    ext n
    cases n with
    | zero => rw [hL, subst_mul substD, subst_X substD]; simp [D, coeff_zero_eq_constantCoeff]
    | succ n =>
      have h' := congrArg (coeff n) hd
      rw [coeff_derivative, coeff_derivative] at h'
      exact mul_right_cancel₀ (by positivity) h'

  have dQ : derivative ℚ Q = bernoulli'PowerSeries ℚ := by
    have hn : D ≠ 0 := by
      intro h
      have hh := congrArg (coeff 1) h
      norm_num [D, coeff_exp] at hh
    apply mul_left_cancel₀ hn
    rw [hQ, derivative_subst substD, dD, ← mul_assoc]
    have h := substL
    rw [hL, subst_mul substD, subst_X substD] at h
    rw [h, mul_comm D (bernoulli'PowerSeries ℚ)]
    exact (bernoulli'PowerSeries_mul_exp_sub_one ℚ).symm

  have coeff_Q (j : ℕ) :
      coeff (j+1) Q = bernoulli' j / ((j+1).factorial : ℚ) := by
    have h := congrArg (coeff j) dQ
    rw [coeff_derivative, bernoulli'PowerSeries, coeff_mk] at h
    change coeff (j+1) Q * (j+1 : ℚ) = bernoulli' j / j.factorial at h
    rw [Nat.factorial_succ]
    push_cast
    field_simp at h ⊢
    linear_combination h

  have coeff_Q0 : coeff 0 Q = 0 := by
    rw [hQ, subst_mul substD, subst_X substD]
    simp [D, coeff_zero_eq_constantCoeff]

  have X_P : X*P = bernoulliPowerSeries ℚ * Q := by
    rw [hQ, subst_mul substD, subst_X substD, ← mul_assoc, bernoulliPowerSeries_mul_exp_sub_one]

  have convolution (n : ℕ) :
      coeff n P = ∑ k ∈ range (n+1), (bernoulli k / (k.factorial:ℚ)) *
        (bernoulli' (n-k) / ((n-k+1).factorial:ℚ)) := by
    rw [← coeff_succ_X_mul n P, X_P, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (bernoulliPowerSeries ℚ) * coeff j Q) (n+1), sum_range_succ]
    simp only [Nat.sub_self, coeff_Q0, mul_zero, add_zero]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show n+1-k = n-k+1 by omega, coeff_Q, bernoulliPowerSeries, coeff_mk]
    rfl


  have hn3 : 3 ≤ n := by obtain ⟨i,hi⟩ := ho; omega
  let f := fun k : ℕ => bernoulli k / (k.factorial:ℚ) *
    (bernoulli' (n-k) / ((n-k+1).factorial:ℚ))
  let S := range (n+1)
  have h1 : 1 ∈ S := mem_range.mpr (by omega)
  have h2 : n-1 ∈ S.erase 1 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have hz : ∑ k ∈ (S.erase 1).erase (n-1), f k = 0 := by
    apply sum_eq_zero
    intro k hk
    have ⟨hnb,hn1,hk'⟩ := (show k ≠ n-1 ∧ k ≠ 1 ∧ k < n+1 by simpa [S] using hk)
    rcases Nat.even_or_odd k with he | ho'
    · have hdo : Odd (n-k) := by
        rw [Nat.odd_iff] at ho ⊢
        obtain ⟨i,hi⟩ := he
        omega
      have hgt : 1 < n-k := by obtain ⟨i,hi⟩ := hdo; omega
      simp [f, bernoulli'_eq_zero_of_odd hdo hgt]
    · have hgt : 1 < k := by obtain ⟨i,hi⟩ := ho'; omega
      simp [f, bernoulli_eq_zero_of_odd ho' hgt]
  have h := convolution n
  change coeff n P = ∑ k ∈ S, f k at h
  rw [← sum_erase_add S f h1, ← sum_erase_add (S.erase 1) f h2, hz, zero_add] at h
  have eg := egf n
  rw [h, ho.neg_one_pow] at eg
  dsimp only [f] at eg
  rw [show n-(n-1) = 1 by omega, show n-1+1 = n by omega, bernoulli'_one, bernoulli_one,
    ← bernoulli_eq_bernoulli'_of_ne_one (show n-1 ≠ 1 by omega)] at eg
  norm_num at eg
  have hnfac : (n.factorial:ℚ) = (n:ℚ) * (n-1).factorial := by
    have hh := Nat.factorial_succ (n-1)
    rw [show n-1+1 = n by omega] at hh
    exact_mod_cast hh
  rw [hnfac] at eg
  have hn0 : (n:ℚ) ≠ 0 := by positivity
  have hf0 : ((n-1).factorial:ℚ) ≠ 0 := by positivity
  field_simp at eg ⊢
  linear_combination eg / 2

end

private theorem three_divides (q : ℕ) (hq : q.Prime) (ho : Odd q)
    (hs : Squarefree (2^(q-1)-1)) (h3 : q ≠ 3) : 3 ∣ q-2 := by
  have hq2 := hq.two_le
  have hnd : ¬3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  by_contra hv
  obtain ⟨j,hj⟩ := ho
  have he : 6 ∣ q-1 := by
    have hb := Nat.mod_add_div q 6
    have hlt := Nat.mod_lt q (by decide : 0 < 6)
    interval_cases hmod : q%6 <;> omega
  have hd : 2^6-1 ∣ 2^(q-1)-1 := Nat.pow_sub_one_dvd_pow_sub_one 2 he
  exact Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three ((by decide : 3*3 ∣ 2^6-1).trans hd)

private theorem cancel_fractions (q : ℕ) (S : Finset ℕ) (h : ∀ p ∈ S, p ∣ q-2) :
    (q-2 : ℕ) * (∑ p ∈ S, (1 : ℚ)/p) = ((∑ p ∈ S, ((q-2)/p : ℕ)) : ℕ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_div_charZero (h p hp)]
  ring

private theorem bernoulli_den (q : ℕ) (hq : q.Prime) (ho : Odd q)
    (all : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → p-1 ∣ q-1 → p ∣ q-2) :
    (((2-(q : ℚ))*bernoulli (q-1)/4).den) = 8*q := by
  obtain ⟨k,hk⟩ := ho
  have hq2 := hq.two_le
  have hqne : q ≠ 2 := by omega
  have he : q-1 = 2*k := by omega
  let S := (range (2*k+2)).filter (fun p => p.Prime ∧ (p-1) ∣ 2*k)
  have ht : 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two, by simp⟩
  have hqS : q ∈ S := by simp [S, hq, ← he]; omega
  let R := (S.erase 2).erase q
  have hr {p} (hp : p ∈ R) : p ∣ q-2 := by
    obtain ⟨hnq,hn2,hpS⟩ := (show p ≠ q ∧ p ≠ 2 ∧ p ∈ S by simpa [R] using hp)
    obtain ⟨pr,dvd⟩ := (mem_filter.mp hpS).2
    exact all p pr hn2 hnq (he ▸ dvd)
  have hex := Bernoulli.vonStaudt_clausen k
  obtain ⟨b,hb⟩ := hex
  change (b : ℚ) = bernoulli (2*k) + ∑ p ∈ S, (1:ℚ)/p at hb
  have hsplit : (∑ p ∈ S, (1:ℚ)/p) = (∑ p ∈ R, (1:ℚ)/p) + 1/q + 1/2 := by
    rw [← sum_erase_add _ _ ht, ← sum_erase_add _ _ (show q ∈ S.erase 2 by simp [hqne,hqS])]
    rfl
  rw [hsplit] at hb
  let t := q-2
  let T : ℤ := (t : ℤ)*b - ((∑ p ∈ R, (t/p : ℕ)) : ℕ)
  let A : ℤ := -2*(q:ℤ)*T + q*t + 2*t
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have htcast : (t : ℤ) = q-2 := by dsimp [t]; omega
  have htrat : (t : ℚ) = q-2 := by exact_mod_cast htcast
  have hfr := cancel_fractions q R (fun p hp => hr hp)
  change (t : ℚ) * _ = _ at hfr
  have hval : (2-(q:ℚ))*bernoulli (q-1)/4 = (A : ℚ) / (8*q) := by
    dsimp only [A,T]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
    rw [he, ← hfr, hb, htrat]
    field_simp
    ring
  have h2a : ¬(2:ℤ) ∣ A := by
    obtain ⟨u,hu⟩ := (show Odd (q:ℤ) from (show Odd q from ⟨k,hk⟩).natCast)
    intro hd
    dsimp [A] at hd
    rw [htcast, hu] at hd
    ring_nf at hd
    omega
  have hqa : ¬(q:ℤ) ∣ A := by
    intro hd
    have d := dvd_sub hd (dvd_mul_right (q:ℤ) (-2*T+(t:ℤ)+2))
    have ee : A - (q:ℤ)*(-2*T+(t:ℤ)+2) = -4 := by dsimp [A]; rw [htcast]; ring
    rw [ee] at d
    have d4 : q ∣ 4 := by exact_mod_cast (dvd_neg.mp d)
    have h2 : q ∣ 2 := (hq.dvd_mul.mp (show q ∣ 2*2 from d4)).elim id id
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have c2 : Nat.Coprime 2 A.natAbs := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd; exact h2a (Int.natAbs_dvd_natAbs.mp hd))
  have cq : Nat.Coprime q A.natAbs := hq.coprime_iff_not_dvd.mpr (by
    intro hd; exact hqa (Int.natAbs_dvd_natAbs.mp (by simpa using hd)))
  have cc : Nat.Coprime (8*q) A.natAbs := (c2.pow_left 3).mul_left cq
  rw [hval]
  have eq : (A:ℚ)/(8*q) = mkRat A (8*q) := by rw [Rat.mkRat_eq_div]; push_cast; rfl
  rw [eq, Rat.den_mkRat]
  simp [hq.ne_zero, cc.gcd_eq_one]

private theorem prime_three_four {n : ℕ} (hn : n%4 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%4 = 3 := by
  by_contra! h
  have prod_one (l : List ℕ) (hl : ∀ p ∈ l, p%4 = 1) : l.prod%4 = 1 := by
    induction l with
    | nil => decide
    | cons x l ih =>
      rw [List.prod_cons, Nat.mul_mod, hl x (by simp), ih (fun p hp => hl p (by simp [hp]))]
  have hnn : n ≠ 0 := by omega
  have hp := prod_one n.primeFactorsList (by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have hnd := h p pr hd
    have ho : p ≠ 2 := by rintro rfl; omega
    have op := Nat.odd_iff.mp (pr.odd_of_ne_two ho)
    omega)
  rw [Nat.prod_primeFactorsList hnn] at hp
  omega


open Polynomial

private theorem cyclo_four (n : ℕ) (hn : 1 < n) (hs : Squarefree n) :
    (cyclotomic n (ZMod 4)).eval 2 = -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    let m := n / p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have heq : m*p = n := Nat.div_mul_cancel hpd
    have hpm := hp.two_le
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hmlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
    have hms : Squarefree m := hs.squarefree_of_dvd (heq ▸ dvd_mul_right m p)
    have hnd : ¬p ∣ m := by
      intro hd
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (heq ▸ mul_dvd_mul hd (dvd_refl p))
    have hz : (2 : ZMod 4)^p = 0 := by
      obtain ⟨j,hj⟩ : ∃ j, p = 2+j := ⟨p-2,by omega⟩
      rw [hj,pow_add]
      rw [show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
    have hh := congrArg (eval (2 : ZMod 4))
      (cyclotomic_expand_eq_cyclotomic_mul hp hnd (ZMod 4))
    rw [expand_eval, hz, eval_mul, heq] at hh
    by_cases hm1 : m = 1
    · simpa [hm1, cyclotomic_one, show (2 : ZMod 4)-1 = 1 by decide] using hh.symm
    · rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega),
        ih m hmlt (by omega) hms] at hh
      linear_combination hh

private theorem phi_prod (n : ℕ) (hn : 0 < n) :
    (∏ d ∈ n.divisors, ((cyclotomic d ℤ).eval 2).toNat) = 2^n-1 := by
  have hp := congrArg (eval (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  have he (d : ℕ) : (((cyclotomic d ℤ).eval 2).toNat : ℤ) = (cyclotomic d ℤ).eval 2 :=
    Int.toNat_of_nonneg (cyclotomic_pos' d (by decide : (1:ℤ)<2)).le
  have hpow : (1:ℕ) ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hpow]
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, he] using hp

private theorem phi_mod (n : ℕ) (hn : 1 < n) (hs : Squarefree n) :
    ((cyclotomic n ℤ).eval 2).toNat % 4 = 3 := by
  have he : (((cyclotomic n ℤ).eval 2).toNat : ℤ) = (cyclotomic n ℤ).eval 2 :=
    Int.toNat_of_nonneg (cyclotomic_pos' n (by decide : (1:ℤ)<2)).le
  have hh := congrArg (fun z : ℤ => (z:ZMod 4)) he
  have hh' := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod 4))
  have ee : ((((cyclotomic n ℤ).eval 2).toNat : ℕ) : ZMod 4) = 3 := by
    calc
      _ = (((cyclotomic n ℤ).eval 2 : ℤ) : ZMod 4) := by exact_mod_cast hh
      _ = (cyclotomic n (ZMod 4)).eval 2 := by simpa using hh'.symm
      _ = 3 := by rw [cyclo_four n hn hs]; decide
  exact congrArg ZMod.val ee

private theorem exclude_squarefree_quarter (q h : ℕ) (hq : InA334797 q)
    (hs : Squarefree (2^(q-1)-1)) (hodd : Odd h) (hsf : Squarefree h)
    (hh : 1 < h) (eq : q-1 = 4*h) : False := by
  let d := 2*h
  let F := fun j => ((cyclotomic j ℤ).eval 2).toNat
  have hdpos : 1 < d := by dsimp [d]; omega
  have hsfd : Squarefree d := (Nat.squarefree_mul (Nat.coprime_two_left.mpr hodd)).mpr
    ⟨Nat.prime_two.prime.irreducible.squarefree,hsf⟩
  have hdexp : d ∣ q-1 := ⟨2, by dsimp [d]; omega⟩
  have hdM : 2^d-1 ∣ 2^(q-1)-1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hdexp
  obtain ⟨t,ht,htF,ht4⟩ := prime_three_four (phi_mod d hdpos hsfd)
  change t ∣ F d at htF
  have hdmem := Nat.mem_divisors_self d (by omega)
  have heF : (∏ i ∈ d.divisors, F i) = 2^d-1 := phi_prod _ (by omega)
  have htM := (htF.trans ((Finset.dvd_prod_of_mem F hdmem).trans (heF ▸ dvd_refl _))).trans hdM
  rcases hq.2 t ht htM with hle | hge
  · have hd : 2*(2*(t/4)+1) ∣ 2*(2*h) := by convert hle using 1 <;> omega
    have hu := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    have hcop := Nat.coprime_two_right.mpr (show Odd (2*(t/4)+1) from ⟨t/4,rfl⟩)
    have hsmall : t-1 ∣ d := by
      convert Nat.mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_left hu) using 1
      omega
    have hq2 := hq.1.two_le
    have h3 := three_divides q hq.1 ⟨2*h,by omega⟩ hs (by omega)
    have hne : t-1 ≠ d := by
      intro he
      have h3t : 3 ∣ t := by dsimp [d] at he; omega
      have hsame := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h3t
      dsimp [d] at he
      omega
    have hpos : 0 < t-1 := by omega
    have hle' : t-1 ≤ d := Nat.le_of_dvd (by omega) hsmall
    have hsubset : (t-1).divisors ⊆ d.divisors.erase d := by
      intro j hj
      have hj' := Nat.dvd_of_mem_divisors hj
      exact Finset.mem_erase.mpr ⟨by have := Nat.le_of_dvd hpos hj'; omega,
        Nat.mem_divisors.mpr ⟨hj'.trans hsmall,by omega⟩⟩
    have hf2 : 2^(t-1)-1 ∣ ∏ j ∈ d.divisors.erase d, F j := by
      rw [← phi_prod _ hpos]
      exact prod_dvd_prod_of_subset _ _ _ hsubset
    have hcop2 := Nat.coprime_two_left.mpr (ht.odd_of_ne_two (by omega))
    have hf := Nat.ModEq.pow_totient hcop2
    rw [Nat.totient_prime ht] at hf
    have htf : t ∣ 2^(t-1)-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hf.symm
    have hsq := Nat.mul_dvd_mul (htf.trans hf2) htF
    rw [prod_erase_mul _ _ hdmem, heF] at hsq
    exact Nat.squarefree_iff_prime_squarefree.mp hs t ht (hsq.trans hdM)
  · have h4 : 4 ∣ t-1 := (show 4 ∣ q-1 by rw [eq]; exact dvd_mul_right _ _).trans hge
    omega

private theorem small_two_adic (q : ℕ) (hq : InA334797 q) (ho : Odd q)
    (hs : Squarefree (2^(q-1)-1)) (h8 : 8 ∣ q-1) : q = 17 := by
  let e := q-1
  have hq2 := hq.1.two_le
  have he : e+1 = q := by dsimp [e]; omega
  have hep : 0 < e := by omega
  have h8e : 8 ∣ e := h8
  have h3e : ¬3 ∣ e := by
    have := three_divides q hq.1 ho hs (by omega)
    dsimp [e]; omega
  have compare (t d : ℕ) (ht : t.Prime) (hd : d ∣ e) (hw : t ∣ 2^d-1) :
      t-1 ∣ e ∨ e ∣ t-1 := hq.2 t ht (hw.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd))
  have no5 : ¬5 ∣ e := by
    intro h5
    rcases compare 31 5 (by decide) h5 (by decide) with h | h
    · exact h3e ((by decide : 3 ∣ 31-1).trans h)
    · have h40 : 40 ∣ e := by omega
      exact (by decide : ¬40 ∣ 31-1) (h40.trans h)
  rcases compare 17 8 (by decide) h8e (by decide) with h16 | h
  · have h16 : 16 ∣ e := h16
    have no256 : ¬256 ∣ e := by
      intro h256
      have h64 : 64 ∣ e := (by decide : 64 ∣ 256).trans h256
      rcases compare 641 64 (by norm_num) h64 (by decide +kernel) with h | h
      · exact no5 ((by decide : 5 ∣ 641-1).trans h)
      · exact (by decide : ¬256 ∣ 641-1) (h256.trans h)
    rcases compare 257 16 (by norm_num) h16 (by decide) with h | h
    · exact (no256 h).elim
    · have hEP : (e+1).Prime := he ▸ hq.1
      have hm : e ∈ (256 : ℕ).divisors.filter (fun u => 16∣u ∧ (u+1).Prime) :=
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,by decide⟩,h16,hEP⟩
      have htab : (256 : ℕ).divisors.filter (fun u => 16∣u ∧ (u+1).Prime) = {16,256} := by decide +kernel
      rw [htab] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with heq | heq
      · omega
      · exact (no256 (heq ▸ dvd_refl _)).elim
  · have hle : e ≤ 16 := Nat.le_of_dvd (by decide) h
    have heq : e=8 ∨ e=16 := by omega
    rcases heq with heq | heq
    · have hn : q = 9 := by omega
      exact ((by decide : ¬ Nat.Prime 9) (hn ▸ hq.1)).elim
    · omega

/-- For an exponent twice an odd composite u, the only proper odd von Staudt
primes have the form 2s+1, where s is a proper divisor of u. -/
def H1 : Prop := ∀ u : ℕ, 1 < u → Odd u → ¬u.Prime →
  InA334797 (2*u+1) → Squarefree (2^(2*u)-1) →
  ∀ s : ℕ, 1 < s → s < u → s ∣ u → (2*s+1).Prime → 2*s+1 ∣ 2*u-1

/-- After eliminating all exponents divisible by eight and every squarefree
odd quarter, only these nonsquarefree odd quarters remain. -/
def H2 : Prop := ∀ h : ℕ, 1 < h → Odd h → ¬Squarefree h →
  InA334797 (4*h+1) → Squarefree (2^(4*h)-1) →
  ∀ p : ℕ, p.Prime → 5 ≤ p → p < 4*h+1 → p-1 ∣ 4*h → p ∣ 4*h-1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334797.main := by
  intro half quarter q hq ho hs
  refine ⟨hq.1, ?_⟩
  rw [A027644, odd_formula q ho hq.1.one_lt]
  apply bernoulli_den q hq.1 ho
  intro p hp hn₂ hnq hd
  by_cases hp3 : p = 3
  · subst p
    exact three_divides q hq.1 ho hs (Ne.symm hnq)
  have hpo := hp.odd_of_ne_two hn₂
  have hp5 : 5 ≤ p := by obtain ⟨j,hj⟩ := hpo; have := hp.two_le; omega
  have hlt : p < q := by
    have := hq.1.two_le
    have := Nat.le_of_dvd (show 0 < q-1 by omega) hd
    omega
  obtain ⟨u,hu⟩ := ho
  rcases Nat.even_or_odd u with heu | hou
  · obtain ⟨h,hh⟩ := heu
    have eq : q-1 = 4*h := by omega
    rcases Nat.even_or_odd h with heh | hoh
    · obtain ⟨v,hv⟩ := heh
      have h17 := small_two_adic q hq ⟨u,hu⟩ hs (by omega)
      rw [h17] at hlt hd ⊢
      have table : ∀ v : Fin 17, v.val.Prime → 5 ≤ v.val → v.val-1 ∣ 16 → v.val ∣ 15 := by decide +kernel
      exact table ⟨p,hlt⟩ hp hp5 hd
    · have hbig : 1 < h := by omega
      have hns : ¬Squarefree h := fun hsf => exclude_squarefree_quarter q h hq hs hoh hsf hbig eq
      have hq' : q = 4*h+1 := by omega
      have hdiv := quarter h hbig hoh hns (hq' ▸ hq) (eq ▸ hs) p hp hp5 (by omega) (eq ▸ hd)
      convert hdiv using 1 <;> omega
  · obtain ⟨s,hpform⟩ := hpo
    have d2 : 2*s ∣ 2*u := by convert hd using 1 <;> omega
    have ds := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d2
    have hcomp : ¬u.Prime := by
      intro pr
      have := (Nat.dvd_prime pr).mp ds
      omega
    have eq : q-1 = 2*u := by omega
    have hh := half u (by omega) hou hcomp (hu ▸ hq) (eq ▸ hs) s (by omega)
      (by omega) ds (hpform ▸ hp)
    convert hh using 1 <;> omega

end OMA.R_oeis_a334797_R1

