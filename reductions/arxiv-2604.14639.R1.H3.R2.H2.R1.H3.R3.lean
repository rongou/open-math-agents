import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1
import Mathlib

/-!
# Effective exclusions for the binomial peak problem

Credit: @hristovassilev. The problem is due to Byun and Poznanović.
The first-digit reduction is based on @wispiANt's merged row expansion.
The Fermat/LTE method is also used in @Air-crypto's PR 150975.
Here comparison with the decreasing function log(t)/t yields the uniform
bound l ≤ r on any possible obstruction, without computing valuations.
For squares, continuing the digit method of @ordinarybob (PR 133178)
one order further forces 3(128r+64−8a²−3a⁴) to vanish modulo a⁶.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R3

private theorem powDiff_dvd (x y n : ℕ) (hyx : y ≤ x) :
    x - y ∣ x ^ n - y ^ n := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_sub hyx, Nat.cast_sub (Nat.pow_le_pow_left hyx n)]
  push_cast
  exact sub_dvd_pow_sub_pow (x : ℤ) (y : ℤ) n

/-- A prime power dividing a difference of powers of consecutive integers
also divides the lifted Fermat quotient numerator multiplied by the exponent. -/
private theorem consecutive_pow_dvd {p r l k : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hl : l ≠ 0) (hk : k ≠ 0) (h : p ^ k ∣ (r + 1) ^ l - r ^ l) :
    (¬ p ∣ r) ∧ (¬ p ∣ r + 1) ∧
      p ^ k ∣ l * ((r + 1) ^ (p - 1) - r ^ (p - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpDiff : p ∣ (r + 1) ^ l - r ^ l := (dvd_pow_self _ hk).trans h
  have hlt : r ^ l < (r + 1) ^ l := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hpDiff
  rw [Nat.cast_sub hlt.le] at hz
  push_cast at hz
  have heq := sub_eq_zero.mp hz
  have hr : (r : ZMod p) ≠ 0 := by
    intro hr
    rw [hr, zero_pow hl] at heq
    exact (pow_ne_zero l (by simp)) heq
  have hs : (r : ZMod p) + 1 ≠ 0 := by
    intro hs
    rw [hs, zero_pow hl] at heq
    exact hr ((pow_eq_zero_iff hl).1 heq.symm)
  have hrd : ¬ p ∣ r := fun hd => hr ((ZMod.natCast_eq_zero_iff r p).2 hd)
  have hsd : ¬ p ∣ r + 1 := by
    intro hd
    apply hs
    exact_mod_cast (ZMod.natCast_eq_zero_iff (r + 1) p).2 hd
  refine ⟨hrd, hsd, ?_⟩
  have hp1 : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have hlt' := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hp1
  have hBase : p ∣ (r + 1) ^ (p - 1) - r ^ (p - 1) := by
    apply (ZMod.natCast_eq_zero_iff _ p).1
    rw [Nat.cast_sub hlt'.le]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hs, ZMod.pow_card_sub_one_eq_one hr, sub_self]
  have hUnit : ¬ p ∣ (r + 1) ^ (p - 1) :=
    fun hd => hsd (hp.dvd_of_dvd_pow hd)
  have hLift : p ^ k ∣ ((r + 1) ^ (p - 1)) ^ l - (r ^ (p - 1)) ^ l := by
    simpa only [← pow_mul, Nat.mul_comm (p - 1) l] using
      h.trans (powDiff_dvd ((r + 1) ^ l) (r ^ l) (p - 1) hlt.le)
  have hval := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
    (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hlt' hl))).1 hLift
  rw [padicValNat.pow_sub_pow hpOdd hlt' hBase hUnit hl] at hval
  refine (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
    (mul_ne_zero hl (Nat.sub_ne_zero_of_lt hlt'))).2 ?_
  rwa [padicValNat.mul hl (Nat.sub_ne_zero_of_lt hlt'), add_comm]

/-- For integers 3 ≤ p ≤ n, the larger exponent gives the larger power. -/
private theorem swap_powers {p n : ℕ} (hp : 3 ≤ p) (hpn : p ≤ n) : n ^ p ≤ p ^ n := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hp0 : (0 : ℝ) < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have he : Real.exp 1 ≤ (p : ℝ) := Real.exp_one_lt_three.le.trans hp'
  have hlog := Real.log_div_self_antitoneOn he (he.trans hpn') hpn'
  have hc := (div_le_div_iff₀ hn0 hp0).1 hlog
  have out : (n : ℝ)^p ≤ (p : ℝ)^n := by
    apply (Real.log_le_log_iff (pow_pos hn0 _) (pow_pos hp0 _)).1
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact_mod_cast out

private theorem exponent_le_index {a l r : ℕ} (ha : 3 ≤ a) (ho : Odd a)
    (hl : 0 < l) (hr : 1 ≤ r) (hd : a^l ∣ (r+1)^l - r^l) :
    a ≤ r ∧ l ≤ r := by
  have ht := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have hlow := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
  have har : a ≤ r := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn l
    have hpos : 0 < r^l := pow_pos hr _
    omega
  refine ⟨har, ?_⟩
  by_contra! hrl
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := Nat.minFac_dvd _
  have hpo : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · exact False.elim (ho.not_two_dvd_nat (h ▸ hpa))
    · exact Nat.odd_iff.mpr h
  have hp3 : 3 ≤ p := by obtain ⟨k,h⟩ := hpo; have := hp.two_le; omega
  have hpl : p ≤ l := (Nat.le_of_dvd (by omega) hpa).trans (by omega)
  have hpDiff := (pow_dvd_pow_of_dvd hpa l).trans hd
  obtain ⟨_, _, hLift⟩ := consecutive_pow_dvd hp hpo hl.ne' hl.ne' hpDiff
  have h1 : 0 < (r+1)^(p-1) - r^(p-1) :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self r) (by omega))
  have h2 := Nat.le_of_dvd (Nat.mul_pos hl h1) hLift
  have hsmall : (r+1)^(p-1) - r^(p-1) < (r+1)^(p-1) := by
    have := pow_pos (n := p-1) (show 0 < r by omega)
    omega
  have h3 : l * ((r+1)^(p-1) - r^(p-1)) < l^p := calc
    _ < l * (r+1)^(p-1) := Nat.mul_lt_mul_of_pos_left hsmall hl
    _ ≤ l * l^(p-1) := Nat.mul_le_mul_left l (Nat.pow_le_pow_left hrl _)
    _ = l^p := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact (not_lt_of_ge (swap_powers hp3 hpl)) (h2.trans_lt h3)

private theorem first_digit {a l r : ℕ} (ha : 0 < a) (hr : 1 ≤ r)
    (h : (a : ℤ)^(l*(r+1)) ∣
      ((∑ i ∈ Finset.range (r+2), ((r+1).choose i*a^i)^l : ℕ) : ℤ) -
      ((∑ i ∈ Finset.range (r+1), (r.choose i*a^i)^l : ℕ) : ℤ)) :
    a^l ∣ (r+1)^l - r^l := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  obtain ⟨v, hv⟩ := OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.row_two a (s+2) l (s+1)
  obtain ⟨w, hw⟩ := OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.row_two a (s+1) l s
  obtain ⟨k, hk⟩ := h
  rw [hv, hw] at hk
  push_cast at hk
  rw [pow_mul, pow_succ, pow_succ] at hk
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) l)]
  push_cast
  refine ⟨((a : ℤ)^l)^s*k - ((v : ℤ)-w), ?_⟩
  apply mul_left_cancel₀ (show (a : ℤ)^l ≠ 0 by positivity)
  linear_combination hk

private theorem square_row (a n s : ℕ) :
    (∑ i ∈ Finset.range (s+4), (n.choose i * a^i)^2) =
      1 + a^2*n^2 + (a^2)^2*(n.choose 2)^2 + (a^2)^3*(n.choose 3)^2 +
      (a^2)^4 * ∑ i ∈ Finset.range s, (n.choose (i+4)*a^i)^2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, zero_add,
    Nat.choose_one_right, pow_one]
  have h : (∑ i ∈ Finset.range s, (n.choose (i+1+1+1+1) * a^(i+1+1+1+1))^2) =
      ∑ i ∈ Finset.range s, (a^2)^4*(n.choose (i+4)*a^i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    ring
  rw [h]
  ring

private theorem square_coefficients (r : ℕ) (hr : 3 ≤ r) :
    (((r+1).choose 2 : ℤ)^2 - (r.choose 2 : ℤ)^2 = (r : ℤ)^3) ∧
    (12 * (((r+1).choose 3 : ℤ)^2 - (r.choose 3 : ℤ)^2) =
      (r : ℤ)^2*((r : ℤ)-1)^2*(2*(r : ℤ)-1)) := by
  have h2n := Nat.choose_succ_right_eq r 1
  have h3n := Nat.choose_succ_right_eq r 2
  have h2 : (r.choose 2 : ℤ)*2 = (r : ℤ)*((r : ℤ)-1) := by
    simpa [Nat.cast_sub (show 1 ≤ r by omega)] using
      congrArg (fun k : ℕ => (k : ℤ)) h2n
  have h3 : (r.choose 3 : ℤ)*3 = (r.choose 2 : ℤ)*((r : ℤ)-2) := by
    simpa [Nat.cast_sub (show 2 ≤ r by omega)] using
      congrArg (fun k : ℕ => (k : ℤ)) h3n
  have hc2 : (r+1).choose 2 = r.choose 2 + r := by rw [Nat.choose_succ_succ]; simp [add_comm]
  have hc3 : (r+1).choose 3 = r.choose 2 + r.choose 3 := Nat.choose_succ_succ _ _
  rw [hc2,hc3]
  push_cast
  constructor
  · linear_combination (r : ℤ)*h2
  · linear_combination (8*(r.choose 2 : ℤ))*h3 +
      ((2*(r.choose 2 : ℤ) + (r : ℤ)*((r : ℤ)-1))*(2*(r : ℤ)-1))*h2

private theorem square_congruence (a r : ℕ) (ha : 0 < a) (hr : 3 ≤ r)
    (full : (a : ℤ)^(2*(r+1)) ∣
      ((∑ i ∈ Finset.range (r+2), ((r+1).choose i*a^i)^2 : ℕ) : ℤ) -
      ((∑ i ∈ Finset.range (r+1), (r.choose i*a^i)^2 : ℕ) : ℤ)) :
    let b := (a : ℤ)^2
    b^3 ∣ 3*(64*(2*(r : ℤ)+1) - 8*b - 3*b^2) := by
  let b := (a : ℤ)^2
  let z := 2*(r : ℤ)+1
  let q := ((r+1).choose 3 : ℤ)^2 - (r.choose 3 : ℤ)^2
  obtain ⟨sq, cube⟩ := square_coefficients r hr
  have hd : b^3 ∣ z + b*(r : ℤ)^3 + b^2*q := by
    have hp : (a : ℤ)^(2*4) ∣ (a : ℤ)^(2*(r+1)) :=
      pow_dvd_pow _ (by omega)
    obtain ⟨k,hk⟩ := hp.trans full
    obtain ⟨s,hs⟩ : ∃ s, r=s+3 := ⟨r-3, by omega⟩
    have ht := square_row a (r+1) (s+1)
    have hb := square_row a r s
    rw [show s+1+4=r+2 by omega] at ht
    rw [show s+4=r+1 by omega] at hb
    rw [ht, hb] at hk
    push_cast at hk
    let top := ((∑ i ∈ Finset.range (s+1), ((r+1).choose (i+4)*a^i)^2 : ℕ) : ℤ)
    let bot := ((∑ i ∈ Finset.range s, (r.choose (i+4)*a^i)^2 : ℕ) : ℤ)
    refine ⟨k-top+bot, ?_⟩
    apply mul_left_cancel₀ (show b ≠ 0 by dsimp [b]; positivity)
    dsimp [b,z,q,top,bot]
    push_cast
    linear_combination hk - (a : ℤ)^4 * sq
  obtain ⟨v,hv⟩ := hd
  let u := b^2*v - (r : ℤ)^3 - b*q
  have hzu : z = b*u := by dsimp [u]; linear_combination hv
  have h3 : 8*(r : ℤ)^3 = (z-1)^3 := by dsimp [z]; ring
  have hq : 192*q = (z-1)^2*(z-3)^2*(z-2) := by
    dsimp [q,z]; linear_combination 16*cube
  change b^3 ∣ 3*(64*z-8*b-3*b^2)
  refine ⟨(192-72*b)*v -
    (24*u^2*(z-3) + u*(30-41*z+29*z^2-10*z^3+z^4) - 72*q), ?_⟩
  rw [hzu] at hv h3 hq ⊢
  linear_combination (192-72*b)*hv - (24*b-9*b^2)*h3 - b^2*hq

/-- Square exponents: a fourth row digit restricts the possible indices. -/
def H1 : Prop := ∀ a r : ℕ, 3 ≤ a → Odd a → a ≤ r →
  let b := (a : ℤ)^2
  b^3 ∣ 3*(64*(2*(r : ℤ)+1) - 8*b - 3*b^2) →
  ¬ ((a : ℤ)^(2*(r+1)) ∣
    ((∑ i ∈ Finset.range (r+2), ((r+1).choose i*a^i)^2 : ℕ) : ℤ) -
    ((∑ i ∈ Finset.range (r+1), (r.choose i*a^i)^2 : ℕ) : ℤ))

/-- Higher exponents: both the weight and exponent are bounded by the index. -/
def H2 : Prop := ∀ a l r : ℕ, 3 ≤ a → Odd a → a ≤ r → 3 ≤ l → l ≤ r →
  a^l ∣ (r+1)^l - r^l →
  ¬ ((a : ℤ)^(l*(r+1)) ∣
    ((∑ i ∈ Finset.range (r+2), ((r+1).choose i*a^i)^l : ℕ) : ℤ) -
    ((∑ i ∈ Finset.range (r+1), (r.choose i*a^i)^l : ℕ) : ℤ))

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.H3 := by
  intro squares higher a l r ha ho hl hr h
  have digit := first_digit (by omega : 0 < a) hr h
  obtain ⟨har, hlr⟩ := exponent_le_index ha ho hl hr digit
  by_cases hsmall : l = 1
  · subst l
    simp only [pow_one, Nat.add_sub_cancel_left] at digit
    have := Nat.le_of_dvd (by decide : 0 < 1) digit
    omega
  by_cases htwo : l = 2
  · subst l
    exact squares a r ha ho har (square_congruence a r (by omega) (by omega) h) h
  · exact higher a l r ha ho har (by omega) hlr digit h

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R3
