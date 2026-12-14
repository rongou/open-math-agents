import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1

/-!
# One doubling and two distinct prime bases

For an almost-perfect integer of the form 2u with u odd, the divisor
sum of u must be odd, so u is an odd square. On two distinct prime
bases greater than 3, the equation is trapped between geometric divisor
sum bounds. Bases at least 7 fall below the required ratio. With a
first base of 5, second bases 7, 11 and 13 are already too abundant
at exponent 2. Second bases at least 17 are below the required ratio.
The remaining square cases have three or more distinct prime factors.
For each full prime power we also constrain its size using the
divisor sum of its coprime complement.

Background: Antalan and Dris, https://arxiv.org/abs/1602.04248.
Shnoudi reports a machine-checked two-base exclusion for the more
general equation, https://ai.vixra.org/abs/2610.0070.
Here the one-doubling case is proved directly with two elementary bounds.
-/

namespace OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1
open ArithmeticFunction

/-- The first remaining square case has exactly three distinct prime factors. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → 3 < (b*b).minFac → (b*b).primeFactors.card = 3 →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

/-- All other remaining square cases have at least four distinct prime factors. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → 3 < (b*b).minFac → 4 ≤ (b*b).primeFactors.card →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

open Finset

private theorem oddGeomIff (p e : ℕ) (hp : Odd p) :
    Odd (∑ i ∈ range (e+1), p^i) ↔ Even e := by
  induction e with
  | zero => simp
  | succ k ih =>
      have hok : Odd (p^(k+1)) := hp.pow
      have hne : ¬ Even (p^(k+1)) := Nat.not_even_iff_odd.mpr hok
      rw [sum_range_succ, Nat.odd_add, ih, Nat.even_add_one]
      simp [hne]

theorem sigmaOddSquare (u : ℕ) (hu : Odd u) (hs : Odd (sigma 1 u)) : IsSquare u := by
  revert hu hs
  induction u using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
      intro hu hs
      by_cases he : e = 0
      · simp [he]
      have hpodd := (Nat.odd_pow_iff he).mp hu
      rw [sigma_one_apply_prime_pow hp] at hs
      obtain ⟨k, hk⟩ := (oddGeomIff p e hpodd).mp hs
      exact ⟨p^k, by rw [← pow_add, hk]⟩
  | coprime a b ha hb hc ihA ihB =>
      intro hu hs
      rw [isMultiplicative_sigma.map_mul_of_coprime hc] at hs
      obtain ⟨x, hx⟩ := ihA (Nat.odd_mul.mp hu).1 (Nat.odd_mul.mp hs).1
      obtain ⟨y, hy⟩ := ihB (Nat.odd_mul.mp hu).2 (Nat.odd_mul.mp hs).2
      exact ⟨x*y, by rw [hx, hy]; ring⟩

theorem sigmaPowerUpper {p e b : ℕ} (hp : p.Prime) (hb : 1 < b) (hbp : b ≤ p) :
    (b-1)*sigma 1 (p^e) < b*p^e := by
  have hsum : p^e ≤ sigma 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact single_le_sum (f := fun i : ℕ => p^i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self e))
  have hgeom := geom_sum_mul_of_one_le (show 1 ≤ p from hp.pos) (e+1)
  rw [← sigma_one_apply_prime_pow hp] at hgeom
  have hg := congrArg (· + 1) hgeom
  have hp1 : 0 < p^(e+1) := pow_pos hp.pos _
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p^(e+1)), pow_succ',
    Nat.mul_comm (sigma 1 (p^e))] at hg
  have hprod := Nat.mul_le_mul_left (p-b) hsum
  have hep : 0 < p^e := pow_pos hp.pos _
  have hd : p-1 = (b-1)+(p-b) := by omega
  have hd' : p = b+(p-b) := by omega
  have hp' : p*p^e = b*p^e+(p-b)*p^e := by
    rw [← add_mul, ← hd']
  rw [hd, add_mul, hp'] at hg
  omega

theorem sigmaPowerLower {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p^2+p+1)*p^e ≤ p^2*sigma 1 (p^e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Nat.add_comm 2 k]
  have hsum : p^k+p^(k+1)+p^(k+2) ≤ sigma 1 (p^(k+2)) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ, sum_range_succ]
    gcongr
    exact single_le_sum (f := fun i : ℕ => p^i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self k))
  calc
    _ = p^2 * (p^k+p^(k+1)+p^(k+2)) := by
      rw [pow_add p k 1, pow_add p k 2]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

private theorem product_lt {a b c d : ℕ} (h₁ : a < b) (h₂ : c < d) :
    a*c < b*d :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ h₂.le)
    (Nat.mul_lt_mul_of_pos_right h₁ (by omega))

/-- Two prime powers with exponents at least two cannot give the required
divisor sum. This bound requires both prime bases to exceed three. -/
theorem two_prime_obstruction {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 < p) (hpq : p < q) (he : 2 ≤ e) (hf : 2 ≤ f) :
    3*sigma 1 (p^e*q^f)+1 ≠ 4*(p^e*q^f) := by
  let u := p^e*q^f
  have cop : p.Coprime q :=
    (Nat.coprime_primes hp hq).mpr hpq.ne
  have hs : sigma 1 u = sigma 1 (p^e)*sigma 1 (q^f) :=
    isMultiplicative_sigma.map_mul_of_coprime ((cop.pow_left e).pow_right f)
  have hpu : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
  have hqu : q ≤ q^f := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ f by omega)
  have hu : p*q ≤ u := Nat.mul_le_mul hpu hqu
  change 3*sigma 1 u+1 ≠ 4*u
  intro eqn
  by_cases hp5 : p=5
  · by_cases hq17 : 17 ≤ q
    · have h₁ := sigmaPowerUpper (e := e) hp (show 1 < 5 by decide) (by omega)
      have h₂ := sigmaPowerUpper (e := f) hq (show 1 < 17 by decide) hq17
      have product := product_lt h₁ h₂
      have hi : 64 * sigma 1 u < 85*u := by rw [hs]; convert product using 1 <;> ring
      have lower : 85 ≤ u := le_trans (by rw [hp5]; omega) hu
      omega
    · have hqq : q=7 ∨ q=11 ∨ q=13 := by
        have : 6 ≤ q := by omega
        have : q ≤ 16 := by omega
        interval_cases q <;> norm_num at *
      let a := (p^2+p+1)*(q^2+q+1)
      let b := p^2*q^2
      have gap : 4*b < 3*a := by
        rcases hqq with rfl | rfl | rfl <;> norm_num [a,b,hp5]
      have lb : a*u ≤ b*sigma 1 u := by
        have h₁ := sigmaPowerLower hp he
        have h₂ := sigmaPowerLower hq hf
        rw [hs]
        convert Nat.mul_le_mul h₁ h₂ using 1 <;> dsimp [a,b,u] <;> ring
      have bp : 0 < b := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
      have up : 0 < u := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
      have h₁ := Nat.mul_le_mul_left 3 lb
      have h₂ := Nat.mul_lt_mul_of_pos_right gap up
      have h₃ := Nat.mul_lt_mul_of_pos_left (show 3*sigma 1 u < 4*u by omega) bp
      nlinarith only [h₁,h₂,h₃]
  · have hp7 : 7 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num at *
    have hq11 : 11 ≤ q := by
      by_contra! h
      have : 8 ≤ q := by omega
      interval_cases q <;> norm_num at *
    have h₁ := sigmaPowerUpper (e := e) hp (show 1 < 7 by decide) hp7
    have h₂ := sigmaPowerUpper (e := f) hq (show 1 < 11 by decide) hq11
    have product := product_lt h₁ h₂
    have hi : 60 * sigma 1 u < 77*u := by rw [hs]; convert product using 1 <;> ring
    have lower : 77 ≤ u := le_trans (Nat.mul_le_mul hp7 hq11) hu
    omega

/-- The component identity bounds a full prime power by the divisor sum
of its coprime complement. See Shnoudi's component lemma. -/
theorem complementary_bound {p e m : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (hpm : ¬ p ∣ m) (heq : 3 * sigma 1 (p^e*m) + 1 = 4*(p^e*m)) :
    p^e + p - 1 ≤ 3 * sigma 1 m ∧ 3 * sigma 1 m < 4*m := by
  have hcop := (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at heq
  have hgeom : sigma 1 (p^e) * (p-1) + 1 = p*p^e := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ']
    have hs := geom_sum_mul_of_one_le (R := ℕ) (show 1 ≤ p from hp.one_lt.le) (e+1)
    rw [hs, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.one_lt.le)]
  have hgeomZ : (sigma 1 (p^e) : ℤ) * ((p:ℤ)-1)+1 = (p:ℤ)*(p:ℤ)^e := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) hgeom
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_pow] using h
  have heqZ : 3*((sigma 1 (p^e):ℤ)*(sigma 1 m:ℤ))+1 = 4*((p:ℤ)^e*m) := by
    exact_mod_cast heq
  let B : ℤ := (p:ℤ)^e
  let A : ℤ := sigma 1 m
  let C : ℤ := (p:ℤ)-1
  let K : ℤ := 3*(p:ℤ)*A-4*C*m
  let D : ℤ := 3*A-C
  have heid : B*K = D := by
    dsimp [B,K,D,A,C]
    linear_combination ((p:ℤ)-1)*heqZ - 3*(sigma 1 m:ℤ)*hgeomZ
  have hB : 0 < B := by
    have := hp.pos
    dsimp [B]
    positivity
  have hCB : C < B := by
    have h := Nat.le_self_pow he.ne' p
    have hZ : (p : ℤ) ≤ (p : ℤ)^e := by exact_mod_cast h
    dsimp [C,B]
    omega
  have hD : -B < D := by
    have hA : 0 ≤ A := by dsimp [A]; positivity
    dsimp [D]
    omega
  have hK : 0 ≤ K := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show K ≤ -1 by omega) hB.le
    rw [heid, mul_neg_one] at hh
    omega
  have hneK : K ≠ 0 := by
    intro hk
    have hz : D=0 := by simpa [hk] using heid.symm
    dsimp [D] at hz
    have hcp : C ≠ 0 := by dsimp [C]; exact sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
    have hzero : C*((p:ℤ)-4*m)=0 := by
      dsimp [K] at hk
      calc
        C*((p:ℤ)-4*m) = (p:ℤ)*(3*A-C) + C*((p:ℤ)-4*m) := by rw [hz]; ring
        _ = 3*(p:ℤ)*A-4*C*m := by ring
        _ = 0 := hk
    have hEven : Even p := by
      use 2*m
      have h := (mul_eq_zero.mp hzero).resolve_left hcp
      omega
    exact (Nat.not_even_iff_odd.mpr ho) hEven
  have hlow : B ≤ D := by
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ K by omega) hB.le
    rwa [mul_one, heid] at hh
  have hleft : p^e+p-1 ≤ 3*sigma 1 m := by
    have hh : B+C ≤ 3*A := by dsimp [D] at hlow; omega
    dsimp [B,C,A] at hh
    have hp1 : 1 ≤ p^e+p := by have := hp.two_le; omega
    have h : ((p^e+p-1 : ℕ) : ℤ) ≤ ((3*sigma 1 m : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hp1]
      omega
    exact_mod_cast h
  have hsig : p^e ≤ sigma 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun i : ℕ => p^i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
  have hright : 3*sigma 1 m < 4*m := by
    by_contra! h
    have hs := Nat.mul_le_mul_right (3*sigma 1 m) hsig
    have hh := Nat.mul_le_mul_left (p^e) h
    nlinarith only [heq, hs, hh]
  exact ⟨hleft,hright⟩

private theorem two_distinct_from_square {u : ℕ} (hu : 1 < u) (hs : IsSquare u)
    (hc : u.primeFactors.card=2) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      p ∣ u ∧ 2 ≤ e ∧ 2 ≤ f ∧ u=p^e*q^f := by
  obtain ⟨b,hb⟩ := hs
  have hb₀ : b ≠ 0 := by intro h; simp [h] at hb; omega
  have hpf : u.primeFactors=b.primeFactors := by
    rw [hb, Nat.primeFactors_mul hb₀ hb₀, Finset.union_idempotent]
  have cert (p q : ℕ) (hpq : p < q) (heq : b.primeFactors={p,q}) :
      ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
        p ∣ u ∧ 2 ≤ e ∧ 2 ≤ f ∧ u=p^e*q^f := by
    have hp : p ∈ b.primeFactors := by rw [heq]; simp
    have hq : q ∈ b.primeFactors := by rw [heq]; simp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqq := Nat.prime_of_mem_primeFactors hq
    have ep := hpp.factorization_pos_of_dvd hb₀ (Nat.dvd_of_mem_primeFactors hp)
    have eq := hqq.factorization_pos_of_dvd hb₀ (Nat.dvd_of_mem_primeFactors hq)
    have factor := Nat.prod_primeFactors_pow_factorization hb₀
    rw [heq,Finset.prod_pair hpq.ne] at factor
    refine ⟨p,q,2*b.factorization p,2*b.factorization q,hpp,hqq,hpq,
      Nat.dvd_of_mem_primeFactors (by rwa [hpf]),by omega,by omega,?_⟩
    calc
      u = b*b := hb
      _ = (p^b.factorization p*q^b.factorization q)*
          (p^b.factorization p*q^b.factorization q) := congrArg (fun n => n*n) factor
      _ = p^(2*b.factorization p)*q^(2*b.factorization q) := by
        rw [mul_comm 2 (b.factorization p), mul_comm 2 (b.factorization q), pow_mul, pow_mul]
        ring
  rw [hpf] at hc
  obtain ⟨p,q,hne,heq⟩ := Finset.card_eq_two.mp hc
  rcases lt_or_gt_of_ne hne with h | h
  · exact cert p q h heq
  · exact cert q p h (heq.trans (Finset.pair_comm p q))

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H2_R1_H2_R1.H1 := by
  intro three many u hu hu1 hnotpow hpMin bad
  have hsum : sigma 1 u = (∑ d ∈ u.properDivisors,d)+u := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have eqn : 3*sigma 1 u + 1 = 4*u := by omega
  have hodd : Odd (sigma 1 u) := ⟨sigma 1 u / 2, by omega⟩
  have hsq := sigmaOddSquare u hu hodd
  have hpf : 2 ≤ u.primeFactors.card := by
    have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hu1)
    by_contra! h
    have he : u.primeFactors.card=1 := by omega
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp he
    have pm : p ∈ u.primeFactors := by rw [hp]; simp
    have ff := Nat.prod_primeFactors_pow_factorization (show u ≠ 0 by omega)
    rw [hp,Finset.prod_singleton] at ff
    exact hnotpow ⟨p,u.factorization p,Nat.prime_of_mem_primeFactors pm,ff⟩
  by_cases htwo : u.primeFactors.card=2
  · obtain ⟨p,q,e,f,hp,hq,hpq,hd,he,hf,hfactor⟩ := two_distinct_from_square hu1 hsq htwo
    have hp3 : 3 < p := lt_of_lt_of_le hpMin (Nat.minFac_le_of_dvd hp.two_le hd)
    exact two_prime_obstruction hp hq hp3 hpq he hf (hfactor ▸ eqn)
  obtain ⟨b,rfl⟩ := hsq
  have hbo : Odd b := (Nat.odd_mul.mp hu).1
  have hb1 : 1 < b := by by_contra! h; interval_cases b <;> simp_all
  have component (p e m : ℕ) (hp : p.Prime) (he : 0 < e) (hpm : ¬ p ∣ m)
      (hf : b*b = p^e*m) : p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m := by
    have hu' : Odd (p^e*m) := hf ▸ hu
    have ho := (Nat.odd_pow_iff he.ne').mp ((Nat.odd_mul.mp hu').1)
    exact complementary_bound hp ho he hpm (hf ▸ eqn)
  by_cases ht : (b*b).primeFactors.card=3
  · exact three b hbo hb1 hpMin ht component eqn
  · exact many b hbo hb1 hpMin (by omega) component eqn

end OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1
