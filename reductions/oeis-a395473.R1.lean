import OMAStatements.S_oeis_a395473

namespace OMA.R_oeis_a395473_R1

open ArithmeticFunction

/-- Character fields are counted by the even divisors of the unit group exponent. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → OMA.S_oeis_a395473.a n = (carmichael n / 2).divisors.card

/-- A simultaneous-primes hypothesis on a single binomial and the identity polynomial. -/
def H2 : Prop := ∀ b : ℕ, 2 ≤ b → ∃ j : ℕ, 1 ≤ j ∧ j ≤ b ∧
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (2^j*p^(b-1)+1).Prime

/-- Attach a power of two to a prime whose predecessor has prescribed odd part. -/
theorem scaled_odd_prime (hcount : H1) {A j u r : ℕ} (hj : j ≤ A) (hu : Odd u)
    (hr : r.Prime) (he : r = 2^(j+1)*u+1) :
    OMA.S_oeis_a395473.a (2^(A+3)*r) = (A+1)*u.divisors.card := by
  have hu0 : 0 < u := by rcases hu with ⟨v,hv⟩; omega
  have htw : 2 ≤ 2^(j+1) := Nat.le_pow (by omega)
  have hr3 : 3 ≤ r := by nlinarith [Nat.mul_le_mul_right (2^(j+1)) hu0]
  have co := Nat.coprime_two_left.mpr (hr.odd_of_ne_two (by omega))
  have cu := Nat.coprime_two_left.mpr hu
  have hc : carmichael r = r-1 := by
    have h := carmichael_pow_of_prime_ne_two 1 hr (by omega)
    simpa [Nat.totient_prime hr] using h
  have he' : r-1 = 2^(j+1)*u := by omega
  have ha : 2^(A+1) = 2^(j+1)*2^(A-j) := by
    rw [← pow_add, show (j+1)+(A-j)=A+1 by omega]
  have hlcm : Nat.lcm (2^(A+1)) (2^(j+1)*u) = 2^(A+1)*u := by
    rw [ha,Nat.lcm_mul_left,(cu.pow_left _).lcm_eq_mul,mul_assoc]
  rw [hcount _ (hr3.trans (Nat.le_mul_of_pos_left _ (by positivity))),
    carmichael_mul (co.pow_left _),hc,he',carmichael_two_pow_of_ne_two (by omega : A+3 ≠ 2)]
  rw [show A+3-2=A+1 by omega,hlcm,pow_succ',mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0<2),(cu.pow_left _).card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395473.main := by
  intro hcount h
  intro k hk hcomp
  obtain ⟨x,y,hx,hy,hxy⟩ := (Nat.not_prime_iff_exists_mul_eq hk).mp hcomp
  have hx2 : 2 ≤ x := by by_contra! h; interval_cases x <;> simp_all
  have hy2 : 2 ≤ y := by by_contra! h; interval_cases y <;> simp_all
  let a := max x y
  let b := min x y
  have hab : b ≤ a := (min_le_left x y).trans (le_max_left x y)
  have hb : 2 ≤ b := le_min hx2 hy2
  have hk' : a*b = k := by
    rcases le_total x y with hh | hh <;> simp [a,b,hh,mul_comm,hxy] at *
  obtain ⟨j,hj,hja,hp⟩ := h b hb
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hBp,hprime,hr⟩ := hp (max B 2)
  have hp2 : 2 < p := (le_max_right B 2).trans_lt hBp
  let u := p^(b-1)
  let r := 2^j*u+1
  have hu : Odd u := (hprime.odd_of_ne_two (by omega)).pow
  have ha : a-1+1=a := by omega
  have hj' : j-1+1=j := by omega
  have he : r=2^(j-1+1)*u+1 := by rw [hj']
  have hscale := scaled_odd_prime hcount (A := a-1) (j := j-1) (by omega) hu hr he
  have hd : u.divisors.card = b := by simp [u,Nat.divisors_prime_pow hprime,show b-1+1=b by omega]
  rw [ha,hd,hk'] at hscale
  have hpu : p ≤ u := Nat.le_pow (by omega)
  have hur : u ≤ r := by
    dsimp [r]
    exact (Nat.le_mul_of_pos_left u (by positivity)).trans (Nat.le_succ _)
  have hrn : r ≤ 2^(a-1+3)*r := Nat.le_mul_of_pos_left _ (by positivity)
  have hlarge : B < 2^(a-1+3)*r := ((le_max_left B 2).trans_lt hBp).trans_le (hpu.trans (hur.trans hrn))
  exact ⟨2^(a-1+3)*r,⟨by omega,hscale⟩,hlarge⟩

end OMA.R_oeis_a395473_R1
