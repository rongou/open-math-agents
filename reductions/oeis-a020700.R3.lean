import OMAStatements.S_oeis_a020700
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A shifted-divisor sieve for A020700. The variable t runs through dyadic intervals.
The first estimate counts survivors below a cutoff. The second bounds their
incidences with two quadratic congruences in the remaining prime range.
Both estimates are open. The constants are targets, not assumed asymptotics.
-/
namespace OMA.R_oeis_a020700_R3
open Finset

/-- The d=5 shift gives 3pr+1=2qs and p+r=q+s. -/
theorem transfer (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hs : s.Prime) (hr : r.Prime) (eq : 3*p*r+1 = 2*q*s) (bal : p+r=q+s) :
    1 ≤ 3*p*r ∧ OMA.S_oeis_a020700.a075254 (3*p*r) =
      OMA.S_oeis_a020700.a075254 (3*p*r+1) := by
  have sum (a b : ℕ) (ha : a.Prime) (hb : b.Prime) :
      (a*b).primeFactorsList.sum = a+b := by
    rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).sum_eq]
    simp [Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb]
  have triple (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
      (a*b*c).primeFactorsList.sum = a+b+c := by
    rw [(Nat.perm_primeFactorsList_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero).sum_eq,
      List.sum_append,sum a b ha hb,Nat.primeFactorsList_prime hc]
    simp
  change 1 ≤ 3*p*r ∧ 3*p*r+(3*p*r).primeFactorsList.sum =
    3*p*r+1+(3*p*r+1).primeFactorsList.sum
  constructor
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hr.pos
  rw [eq,triple 3 p r (by decide) hp hr,triple 2 q s Nat.prime_two hq hs]
  omega

theorem linear_prime {m z : ℕ} (hm : 2 ≤ m) (small : m < z^2)
    (rough : ∀ l : ℕ, l.Prime → l < z → ¬l ∣ m) : m.Prime := by
  by_contra neg
  have h := Nat.minFac_sq_le_self (by omega : 0 < m) neg
  have lt : m.minFac < z := by
    by_contra! g
    have := Nat.pow_le_pow_left g 2
    omega
  exact rough m.minFac (Nat.minFac_prime (by omega)) lt (Nat.minFac_dvd m)

theorem quadratic_prime {m x z u D : ℕ} (hm : 2 ≤ m) (small : m < (32*x)^2)
    (rough : ∀ l : ℕ, l.Prime → l < z → ¬l ∣ m)
    (disc : u^2 = 480*m+D)
    (avoid : ∀ l : ℕ, l.Prime → z ≤ l → l < 32*x → u^2 % l ≠ D % l) :
    m.Prime := by
  by_contra neg
  let l := m.minFac
  have hp : l.Prime := Nat.minFac_prime (by omega)
  have hd : l ∣ m := Nat.minFac_dvd m
  have low : z ≤ l := le_of_not_gt (fun lt => rough l hp lt hd)
  have hi : l < 32*x := by
    have h : l^2 ≤ m := Nat.minFac_sq_le_self (by omega) neg
    by_contra! g
    have := Nat.pow_le_pow_left g 2
    omega
  apply avoid l hp low hi
  rw [disc,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd 480),zero_add,Nat.mod_mod]

/-- Recurrent lower bound for the count after sieving primes below X^(99/100). -/
def H1 : Prop := ∀ b : ℕ, ∃ n : ℕ, b < n ∧
  let X := 2^(100*n)
  let z := 2^(99*n)
  let S := (Ico X (2*X)).filter fun t =>
    ∀ l ∈ range z, Nat.Prime l →
      ¬l ∣ (20*t+11)*(30*t+19)*(120*t^2+162*t+53)*(120*t^2+172*t+61)
  64*X < (100*n)^4 * S.card

/-- Upper bound for the medium-prime root incidences, with multiplicity across primes. -/
def H2 : Prop := ∃ b : ℕ, ∀ n : ℕ, b < n →
  let X := 2^(100*n)
  let z := 2^(99*n)
  let S := (Ico X (2*X)).filter fun t =>
    ∀ l ∈ range z, Nat.Prime l →
      ¬l ∣ (20*t+11)*(30*t+19)*(120*t^2+162*t+53)*(120*t^2+172*t+61)
  let P := (Ico z (32*X)).filter Nat.Prime
  (100*n)^4 * (∑ l ∈ P, (S.filter fun t =>
    (240*t+162)^2 % l = 804 % l ∨ (240*t+172)^2 % l = 304 % l).card) ≤ 64*X

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a020700.main := by
  intro lower upper
  obtain ⟨b,hu⟩ := upper
  intro finite
  obtain ⟨B,hB⟩ := finite.bddAbove
  obtain ⟨n,hn,hl⟩ := lower (b+B)
  have hb := hu n (by omega)
  let X := 2^(100*n)
  let z := 2^(99*n)
  let S := (Ico X (2*X)).filter fun t =>
    ∀ l ∈ range z, Nat.Prime l →
      ¬l ∣ (20*t+11)*(30*t+19)*(120*t^2+162*t+53)*(120*t^2+172*t+61)
  let P := (Ico z (32*X)).filter Nat.Prime
  let E (l : ℕ) := S.filter fun t =>
    (240*t+162)^2 % l = 804 % l ∨ (240*t+172)^2 % l = 304 % l
  change 64*X < (100*n)^4 * S.card at hl
  change (100*n)^4 * (∑ l ∈ P, (E l).card) ≤ 64*X at hb
  have out : ¬S ⊆ P.biUnion E := by
    intro sub
    have h := Nat.mul_le_mul_left ((100*n)^4)
      ((card_le_card sub).trans (card_biUnion_le : (P.biUnion E).card ≤ ∑ l ∈ P, (E l).card))
    exact hl.not_ge (h.trans hb)
  obtain ⟨t,ht,he⟩ := not_subset.mp out
  obtain ⟨hi,rough⟩ := mem_filter.mp ht
  obtain ⟨tx,tx'⟩ := mem_Ico.mp hi
  have avoid (l : ℕ) (hp : l.Prime) (lo : z ≤ l) (hi : l < 32*X) :
      (240*t+162)^2 % l ≠ 804 % l ∧ (240*t+172)^2 % l ≠ 304 % l := by
    apply not_or.mp
    intro hit
    exact he (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,hp⟩,
      mem_filter.mpr ⟨ht,hit⟩⟩)
  have xp : 0 < X := by unfold X; positivity
  have scale : 128*X ≤ z^2 := by
    unfold X z
    rw [show 128 = (2:ℕ)^7 by decide,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have lin1 : (20*t+11).Prime := by
    apply linear_prime (z := z) (by omega) (by omega)
    intro l lp lt hd
    exact rough l (mem_range.mpr lt) lp (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
  have lin2 : (30*t+19).Prime := by
    apply linear_prime (z := z) (by omega) (by omega)
    intro l lp lt hd
    exact rough l (mem_range.mpr lt) lp (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
  have sq := Nat.pow_le_pow_left tx'.le 2
  have big : 120*t^2+172*t+61 < (32*X)^2 := by nlinarith
  have quad1 : (120*t^2+162*t+53).Prime := by
    apply quadratic_prime (x := X) (z := z) (u := 240*t+162) (D := 804)
      (by omega) (by omega) _ (by ring) (fun l hp lo hi => (avoid l hp lo hi).1)
    intro l lp lt hd
    exact rough l (mem_range.mpr lt) lp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  have quad2 : (120*t^2+172*t+61).Prime := by
    apply quadratic_prime (x := X) (z := z) (u := 240*t+172) (D := 304)
      (by omega) big _ (by ring) (fun l hp lo hi => (avoid l hp lo hi).2)
    intro l lp lt hd
    exact rough l (mem_range.mpr lt) lp (dvd_mul_of_dvd_right hd _)
  have bound : 3*(20*t+11)*(120*t^2+172*t+61) ≤ B :=
    hB (transfer _ _ _ _ lin1 lin2 quad1 quad2 (by ring) (by ring))
  have xlarge : 100*n < X := Nat.lt_two_pow_self
  have := Nat.le_mul_of_pos_right (3*(20*t+11)) quad2.pos
  omega

end OMA.R_oeis_a020700_R3
