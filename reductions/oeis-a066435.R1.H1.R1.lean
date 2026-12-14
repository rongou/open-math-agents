import OMAReductions.R_oeis_a066435_R1

/-! Congruence and parity restrictions for the divisor-sum shifts in A066435. -/

namespace OMA.R_oeis_a066435_R1_H1_R1

open Finset ArithmeticFunction

private theorem pow_two_mod_three (e : ℕ) :
    (2^e : ℕ)%3 = if e%2=0 then 1 else 2 := by
  induction e with
  | zero => decide
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases h : a%2=0
    · simp [h,show (a+1)%2≠0 by omega]
    · simp [h,show (a+1)%2=0 by omega]

private theorem geom_mod_three (p e : ℕ) :
    (∑ j ∈ range (e+1),p^j)%3 =
      if p%3=0 then 1 else if p%3=1 then (e+1)%3 else if e%2=0 then 1 else 0 := by
  induction e with
  | zero =>
    by_cases h0 : p%3=0 <;> by_cases h1 : p%3=1 <;> simp [h0,h1]
  | succ e ih =>
    rw [sum_range_succ,Nat.add_mod,ih,Nat.pow_mod]
    have hm := Nat.mod_lt p (by decide : 0<3)
    interval_cases heq : p%3
    · simp
    · simp
    · by_cases h : e%2=0
      · simp [h,pow_two_mod_three,show (e+1)%2≠0 by omega]
      · simp [h,pow_two_mod_three,show (e+1)%2=0 by omega]

private theorem sigma_factors {n : ℕ} (hn : n≠0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn]
  apply prod_congr rfl
  intro p hp
  simp [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]

/-- Divisibility of sigma by three has exactly two prime-power causes. -/
theorem three_dvd_sigma_iff {n : ℕ} (hn : n≠0) :
    3 ∣ sigma 1 n ↔ ∃ p ∈ n.primeFactors,
      (p%3=1 ∧ n.factorization p%3=2) ∨
      (p%3=2 ∧ n.factorization p%2=1) := by
  rw [sigma_factors hn, Nat.prime_three.prime.dvd_finsetProd_iff]
  apply exists_congr
  intro p
  constructor
  · rintro ⟨hp,hd⟩
    refine ⟨hp,?_⟩
    rw [Nat.dvd_iff_mod_eq_zero,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
      geom_mod_three] at hd
    have hr := Nat.mod_lt p (by decide : 0<3)
    split at hd
    · contradiction
    · split at hd
      · left; omega
      · right
        split at hd <;> omega
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    rw [Nat.dvd_iff_mod_eq_zero,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
      geom_mod_three]
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp [h1]
      omega
    · simp [h1,h2]

private theorem odd_prod {α : Type*} (S : Finset α) (f : α → ℕ)
    (h : ∀ p ∈ S, Odd (f p)) : Odd (∏ p ∈ S,f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp]
    exact (h p (mem_insert_self _ _)).mul (ih fun x hx => h x (mem_insert_of_mem hx))

private theorem geom_mod_two (p e : ℕ) :
    (∑ j ∈ range (e+1),p^j)%2 = if p%2=0 then 1 else (e+1)%2 := by
  induction e with
  | zero =>
    by_cases h : p%2=0 <;> simp [h]
  | succ e ih =>
    rw [sum_range_succ,Nat.add_mod,ih,Nat.pow_mod]
    have hm := Nat.mod_lt p (by decide : 0<2)
    interval_cases h : p%2 <;> simp

private theorem odd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    Odd (sigma 1 (p^e)) ↔ p=2 ∨ e%2=0 := by
  rw [Nat.odd_iff,sigma_one_apply_prime_pow hp,geom_mod_two]
  by_cases h : p=2
  · simp [h]
  · have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h)
    simp [h,ho]
    omega

/-- Sigma is odd exactly when every odd-prime exponent is even. -/
theorem odd_sigma_iff {n : ℕ} (hn : n≠0) :
    Odd (sigma 1 n) ↔ ∀ p ∈ n.primeFactors, p≠2 → n.factorization p%2=0 := by
  rw [sigma_factors hn]
  constructor
  · intro h p hp hn2
    have hd := Finset.dvd_prod_of_mem (fun q => sigma 1 (q^n.factorization q)) hp
    exact ((odd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp
      (h.of_dvd_nat hd)).resolve_left hn2
  · intro h
    apply odd_prod
    intro p hp
    apply (odd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mpr
    by_cases h2 : p=2
    · exact Or.inl h2
    · exact Or.inr (h p hp h2)

/-- The usual square/twice-square structure, written with its exact 2-part. -/
theorem odd_sigma_shape {n : ℕ} (hn : n≠0) (hs : Odd (sigma 1 n)) :
    ∃ a s : ℕ, Odd s ∧ n=2^a*s^2 := by
  let P := n.primeFactors.erase 2
  let s := ∏ p ∈ P, p^(n.factorization p/2)
  have hs' : Odd s := by
    apply odd_prod
    intro p hp
    obtain ⟨hp2,hm⟩ := mem_erase.mp hp
    exact ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hp2).pow
  have ht : (∏ p ∈ P,p^n.factorization p) = s^2 := by
    dsimp [s]
    rw [←prod_pow]
    apply prod_congr rfl
    intro p hp
    obtain ⟨hp2,hm⟩ := mem_erase.mp hp
    have h := (odd_sigma_iff hn).mp hs p hm hp2
    rw [←pow_mul,show n.factorization p/2*2=n.factorization p by omega]
  refine ⟨n.factorization 2,s,hs',?_⟩
  have hf := (Nat.prod_primeFactors_pow_factorization hn).symm
  by_cases h : 2∈n.primeFactors
  · have he := prod_erase_mul n.primeFactors (fun p => p^n.factorization p) h
    calc
      n = (∏ p ∈ P,p^n.factorization p) * 2^n.factorization 2 := hf.symm.trans he.symm
      _ = _ := by rw [ht,mul_comm]
  · have hz : n.factorization 2=0 := by
      have hsupp : 2 ∉ n.factorization.support := by simpa only [Nat.support_factorization] using h
      exact Finsupp.notMem_support_iff.mp hsupp
    have hP : P=n.primeFactors := erase_eq_of_notMem h
    rw [hP] at ht
    calc
      n = (∏ p ∈ n.primeFactors,p^n.factorization p) := hf.symm
      _ = _ := by rw [ht,hz,pow_zero,one_mul]

theorem odd_sigma_of_square {s : ℕ} (hs : s≠0) : Odd (sigma 1 (s^2)) := by
  apply (odd_sigma_iff (pow_ne_zero _ hs)).mpr
  intro p _ _
  rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
  omega

private theorem pow_square_one_mod_three {s : ℕ} (h : (s^2)%3≠0) : (s^2)%3=1 := by
  have hf := Nat.mod_lt s (by decide : 0<3)
  rw [Nat.pow_mod] at h ⊢
  interval_cases hs : s%3 <;> simp_all

theorem odd_sigma_mod_three_one_is_square {n : ℕ} (hn : n%3=1) (hs : Odd (sigma 1 n)) :
    ∃ s : ℕ, n=s^2 := by
  obtain ⟨a,s,_,rfl⟩ := odd_sigma_shape (by omega) hs
  have hmod := hn
  rw [Nat.mul_mod,pow_two_mod_three] at hmod
  have hs0 : s^2%3≠0 := by
    intro h
    rw [h,mul_zero] at hmod
    contradiction
  rw [pow_square_one_mod_three hs0,mul_one] at hmod
  have aeven : a%2=0 := by
    by_contra h
    simp [h] at hmod
  exact ⟨2^(a/2)*s,by
    rw [mul_pow,←pow_mul,show a/2*2=a by omega]⟩

theorem odd_sigma_of_odd_number_is_square {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) :
    ∃ s : ℕ, n=s^2 := by
  obtain ⟨a,s,_,eq⟩ := odd_sigma_shape (by
    intro h; subst n; simp at hn) hs
  have ha : a=0 := by
    by_contra h
    have hd : 2∣n := eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 h) _
    exact hn.not_two_dvd_nat hd
  exact ⟨s,by simpa [ha] using eq⟩

/-- A non-multiple of three with even sigma and nonzero sigma residue modulo
three must have a prime of residue one appearing to odd exponent. -/
theorem prime_one_odd_exponent {n : ℕ} (hn : n≠0) (h3n : ¬3∣n)
    (hs : (sigma 1 n)%2=0) (h3s : ¬3∣sigma 1 n) :
    ∃ p ∈ n.primeFactors, p%3=1 ∧ n.factorization p%2=1 := by
  by_contra! h
  have ho : Odd (sigma 1 n) := (odd_sigma_iff hn).mpr (fun p hp hp2 => by
    have hmod := Nat.mod_lt p (by decide : 0<3)
    have h0 : p%3≠0 := by
      intro h0
      exact h3n ((Nat.dvd_iff_mod_eq_zero.mpr h0).trans (Nat.dvd_of_mem_primeFactors hp))
    have h2 : p%3=2 → n.factorization p%2≠1 := by
      intro h2 hOdd
      exact h3s ((three_dvd_sigma_iff hn).mpr ⟨p,hp,Or.inr ⟨h2,hOdd⟩⟩)
    have hh := h p hp
    omega)
  exact (by have := Nat.odd_iff.mp ho; omega)

private theorem squares_cannot_be_close {n e o : ℕ} (hn : 0<n) (hn' : n≤21)
    (he : 3000<e) (ho : 3000<o) (h : ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
      (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n)))
    (hE : ∃ x : ℕ, e=x^2) (hO : ∃ y : ℕ, o=y^2) : False := by
  obtain ⟨x,hx⟩ := hE
  obtain ⟨y,hy⟩ := hO
  have hx' : 21 < x := by
    by_contra! h'
    have hle := Nat.pow_le_pow_left h' 2
    nlinarith
  have hy' : 21 < y := by
    by_contra! h'
    have hle := Nat.pow_le_pow_left h' 2
    nlinarith
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · have hlt : y<x := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (by omega)
    have hg := Nat.pow_le_pow_left (show y+1≤x by omega) 2
    nlinarith
  · have hlt : x<y := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (by omega)
    have hg := Nat.pow_le_pow_left (show x+1≤y by omega) 2
    nlinarith

private theorem residue_transfer {n e o : ℕ} (hn : 3∣n) (h : ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
      (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))) :
    e%3=o%3 := by
  have hm := Nat.dvd_iff_mod_eq_zero.mp hn
  rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> omega

private theorem both_even_for_even_shift {n e o : ℕ} (hn : 0<n) (hn' : n≤21) (hn3 : 3∣n)
    (hnσ : (sigma 1 n)%2=0) (he : 3000<e) (ho : 3000<o) (hOdd : Odd o)
    (h3 : ¬3∣e) (h : ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
      (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))) :
    (sigma 1 e)%2=0 ∧ (sigma 1 o)%2=0 := by
  have same : (sigma 1 e)%2=(sigma 1 o)%2 := by rcases h with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  suffices hz : (sigma 1 e)%2=0 by exact ⟨hz,same.symm.trans hz⟩
  by_contra hz
  have hE : Odd (sigma 1 e) := Nat.odd_iff.mpr (by omega)
  have hO : Odd (sigma 1 o) := Nat.odd_iff.mpr (by omega)
  obtain ⟨s,hs⟩ := odd_sigma_of_odd_number_is_square hOdd hO
  have hmod := residue_transfer hn3 h
  have h3' := Nat.dvd_iff_mod_eq_zero.not.mp h3
  have hsq : s^2%3≠0 := by rw [←hs,←hmod]; exact h3'
  have he1 : e%3=1 := hmod.trans (by rw [hs]; exact pow_square_one_mod_three hsq)
  exact squares_cannot_be_close hn hn' he ho h (odd_sigma_mod_three_one_is_square he1 hE) ⟨s,hs⟩

private theorem refined_no_three {n e o : ℕ} (hn : n∈({3,9,15,21} : Finset ℕ))
    (he : 3000<e) (ho : 3000<o) (hOdd : Odd o) (h3 : ¬3∣e)
    (hr : n=15 ∨ e%3≠2) (h : ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
      (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))) :
    (n=9 → (∃ x : ℕ, e=x^2) ∨ (∃ x : ℕ, o=x^2)) ∧
    (n≠9 → (sigma 1 e)%2=0 ∧ (sigma 1 o)%2=0) ∧
    (n=3 ∨ n=21 →
      (∃ p ∈ e.primeFactors, p%3=1 ∧ e.factorization p%2=1) ∨
      (∃ p ∈ o.primeFactors, p%3=1 ∧ o.factorization p%2=1)) := by
  have listed : n=3 ∨ n=9 ∨ n=15 ∨ n=21 := by simpa using hn
  have hn3 : 3∣n := by rcases listed with rfl | rfl | rfl | rfl <;> decide
  have hn0 : 0<n := by omega
  have hn21 : n≤21 := by omega
  have both (ne9 : n≠9) : (sigma 1 e)%2=0 ∧ (sigma 1 o)%2=0 := by
    have hs : (sigma 1 n)%2=0 := by
      rcases listed with rfl | rfl | rfl | rfl <;> first | decide | contradiction
    exact both_even_for_even_shift hn0 hn21 hn3 hs he ho hOdd h3 h
  refine ⟨?_,both,?_⟩
  · rintro rfl
    have he1 : e%3=1 := by
      have h0 := Nat.dvd_iff_mod_eq_zero.not.mp h3
      have h2 : e%3≠2 := hr.resolve_left (by decide)
      omega
    by_cases hEO : Odd (sigma 1 e)
    · exact Or.inl (odd_sigma_mod_three_one_is_square he1 hEO)
    · have hO : Odd (sigma 1 o) := by
        have oddShift : (sigma 1 9)%2=1 := by decide
        rw [Nat.odd_iff] at hEO ⊢
        rcases h with ⟨_,eq⟩ | ⟨_,eq⟩ <;> omega
      exact Or.inr (odd_sigma_of_odd_number_is_square hOdd hO)
  · intro hcase
    have hσ : ¬3∣sigma 1 n := by rcases hcase with rfl | rfl <;> decide
    have hz := both (by omega)
    have h3o : ¬3∣o := by
      intro hdiv
      exact h3 (Nat.dvd_iff_mod_eq_zero.mpr ((residue_transfer hn3 h).trans
        (Nat.dvd_iff_mod_eq_zero.mp hdiv)))
    by_cases hE3 : 3∣sigma 1 e
    · have hO3 : ¬ 3∣sigma 1 o := by
        intro hO3
        rw [Nat.dvd_iff_mod_eq_zero] at hE3 hO3 hσ
        rcases h with ⟨_,eq⟩ | ⟨_,eq⟩ <;> omega
      exact Or.inr (prime_one_odd_exponent (by omega) h3o hz.2 hO3)
    · exact Or.inl (prime_one_odd_exponent (by omega) h3 hz.1 hE3)

/-- For shifts 3 and 21, both sigmas are even and one term has an odd
exponent at a prime congruent to one modulo three. -/
def H1 : Prop :=
  ∀ n e o : ℕ, (n=3 ∨ n=21) → 3000<e → 3000<o → 2∣e → o%2=1 →
    e%3=1 → 3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →
    (∀ a : ℕ, e≠2^a) → (sigma 1 e)%2=0 → (sigma 1 o)%2=0 →
    ((∃ p ∈ e.primeFactors, p%3=1 ∧ e.factorization p%2=1) ∨
      (∃ p ∈ o.primeFactors, p%3=1 ∧ o.factorization p%2=1)) →
    ¬ ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
       (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))

/-- The shift 9 has one square term in the no-three branch. -/
def H2 : Prop :=
  ∀ e o : ℕ, 3000<e → 3000<o → 2∣e → o%2=1 → e%3=1 →
    3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →
    (∀ a : ℕ, e=2^a → o=2^a+9 ∧ a%2=0) →
    ((∃ x : ℕ, e=x^2) ∨ (∃ x : ℕ, o=x^2)) →
    ¬ ((e=o+9 ∧ sigma 1 e=sigma 1 o+sigma 1 9) ∨
       (o=e+9 ∧ sigma 1 o=sigma 1 e+sigma 1 9))

/-- For shift 15 both divisor sums are even. -/
def H3 : Prop :=
  ∀ e o : ℕ, 3000<e → 3000<o → 2∣e → o%2=1 → (¬3∣e) →
    3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →
    (∀ a : ℕ, e≠2^a) → (sigma 1 e)%2=0 → (sigma 1 o)%2=0 →
    ¬ ((e=o+15 ∧ sigma 1 e=sigma 1 o+sigma 1 15) ∨
       (o=e+15 ∧ sigma 1 o=sigma 1 e+sigma 1 15))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066435_R1.H1 := by
  intro h1 h2 h3
  change ∀ n e o : ℕ, n∈({3,9,15,21} : Finset ℕ) → 3000<e → 3000<o → 2∣e →
    o%2=1 → (¬3∣e) → (n=15 ∨ e%3≠2) → 3/2 < (sigma 1 o : ℚ)/(o : ℚ) →
    3≤o.primeFactors.card → (∀ a : ℕ, e=2^a → n=9 ∧ o=2^a+9 ∧ a%2=0) →
    ¬ ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
       (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))
  intro n e o hn he ho heEven hoOdd hno3 hres hratio hcount hpower hEq
  obtain ⟨hsquare,heven,hprime⟩ := refined_no_three hn he ho (Nat.odd_iff.mpr hoOdd) hno3 hres hEq
  have listed : n=3 ∨ n=9 ∨ n=15 ∨ n=21 := by simpa using hn
  have he1 (hn15 : n≠15) : e%3=1 := by
    have hzero := Nat.dvd_iff_mod_eq_zero.not.mp hno3
    have htwo := hres.resolve_left hn15
    omega
  have noPower (hn9 : n≠9) (a : ℕ) (h : e=2^a) : False := hn9 (hpower a h).1
  by_cases hone : n=3 ∨ n=21
  · have hz := heven (by omega : n≠9)
    exact h1 n e o hone he ho heEven hoOdd (he1 (by omega)) hratio hcount
      (noPower (by omega)) hz.1 hz.2 (hprime hone) hEq
  by_cases h9 : n=9
  · subst n
    exact h2 e o he ho heEven hoOdd (he1 (by decide)) hratio hcount
      (fun a h => (hpower a h).2) (hsquare rfl) hEq
  have hn15 : n=15 := by omega
  subst n
  have hz := heven (by decide)
  exact h3 e o he ho heEven hoOdd hno3 hratio hcount (noPower (by decide)) hz.1 hz.2 hEq

end OMA.R_oeis_a066435_R1_H1_R1
