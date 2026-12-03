import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1
import Mathlib

/-!
# Finite exponent tests for consecutive binomial rows

For each row index r, a divisibility counterexample must have a ≤ r.
Every prime p dividing a gives a second explicit bound on the exponent l.
Expanding the first two row terms gives a^l dividing (r+1)^l-r^l.
Fermat's theorem and lifting the exponent then bound l in terms of
the p-adic valuation of (r+1)^(p-1)-r^(p-1), independently of l.
Thus only finitely many pairs (a,l) remain at each fixed row index.

Source: Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
-/
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2

private theorem valuation_bound {p l r : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hd : p^l ∣ (r+1)^l-r^l) :
    l ≤ 2*padicValNat p ((r+1)^(p-1)-r^(p-1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hab : r^l ≡ (r+1)^l [MOD p^l] :=
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega) l)).2 hd
  have habp := hab.of_dvd (dvd_pow dvd_rfl hl.ne')
  have hc : p ∣ r^l ↔ p ∣ (r+1)^l := habp.dvd_iff dvd_rfl
  have hn : ¬p ∣ r := by
    intro hr
    have hh := hp.dvd_of_dvd_pow (hc.mp (dvd_pow hr hl.ne'))
    have := Nat.dvd_sub hh hr
    simp [hp.not_dvd_one] at this
  have hn' : ¬p ∣ r+1 := by
    intro hh
    exact hn (hp.dvd_of_dvd_pow (hc.mpr (dvd_pow hh hl.ne')))
  let X := (r+1)^(p-1)
  let Y := r^(p-1)
  have hlt : Y < X := Nat.pow_lt_pow_left (by omega) (by have := hp.two_le; omega)
  have hmod : Y ≡ X [MOD p] := by
    have hY := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hn).symm
    have hX := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hn').symm
    simpa only [Nat.totient_prime hp] using hY.trans hX.symm
  have hpm : Y^l ≡ X^l [MOD p^l] := by
    have hh := hab.pow (p-1)
    dsimp [X,Y]
    simpa only [← pow_mul, Nat.mul_comm l] using hh
  have hlt' : Y^l < X^l := Nat.pow_lt_pow_left hlt hl.ne'
  have hd' := (Nat.modEq_iff_dvd' hlt'.le).1 hpm
  have hval := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt')).1 hd'
  rw [padicValNat.pow_sub_pow ho hlt ((Nat.modEq_iff_dvd' hlt.le).1 hmod)
    (fun hh => hn' (hp.dvd_of_dvd_pow hh)) hl.ne'] at hval
  have half (k : ℕ) : 2*k ≤ p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < p^k := pow_pos hp.pos _
      have h3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t,ht⟩ := ho; omega
      rw [pow_succ]; nlinarith only [ih,hpos,h3,mul_le_mul_of_nonneg_left h3 hpos.le]
  have hpl := Nat.le_of_dvd hl (pow_padicValNat_dvd (p:=p) (n:=l))
  have hh := half (padicValNat p l)
  change l ≤ 2*padicValNat p (X-Y)
  omega

private def row (a l r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r+1), (r.choose i*a^i)^l

private def divisible (a l r : ℕ) : Prop :=
  (a:ℤ)^(l*(r+1)) ∣ (row a l (r+1):ℤ) - (row a l r:ℤ)

private theorem first_digit {a l r : ℕ} (ha : 0<a) (hr : 1≤r)
    (hd : divisible a l r) : a^l ∣ (r+1)^l-r^l := by
  have decomp (n : ℕ) (hn : 1≤n) :
      ∃ k : ℕ, row a l n = 1+a^l*n^l+a^l*a^l*k := by
    obtain ⟨s,rfl⟩ : ∃ s, n=s+1 := ⟨n-1,by omega⟩
    exact OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.row_two a (s+1) l s
  obtain ⟨A,hA⟩ := decomp (r+1) (by omega)
  obtain ⟨B,hB⟩ := decomp r hr
  have hx : (a:ℤ)^(l*2) ∣ (a:ℤ)^(l*(r+1)) :=
    pow_dvd_pow _ (Nat.mul_le_mul_left l (by omega))
  obtain ⟨k,hk⟩ := hx.trans hd
  rw [pow_mul,hA,hB] at hk
  push_cast at hk
  have hz : (a:ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l := by
    refine ⟨k-(A:ℤ)+B,?_⟩
    apply mul_left_cancel₀ (show (a:ℤ)^l ≠ 0 by positivity)
    linear_combination hk
  have hw : r^l ≤ (r+1)^l := Nat.pow_le_pow_left (by omega) _
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub hw]
  push_cast
  exact hz

private def bounded (a l r : ℕ) : Prop :=
  a ≤ r ∧ ∀ p : ℕ, p.Prime → p ∣ a → l ≤ 2*padicValNat p ((r+1)^(p-1)-r^(p-1))

/-- For prime bases only a finite list of exponents at each row remains. -/
def H1 : Prop := ∀ a l r : ℕ, 3 ≤ a → a.Prime → Odd a → 0 < l → 1 ≤ r →
  bounded a l r → ¬ divisible a l r

/-- For composite bases the finite bound must hold for every prime divisor. -/
def H2 : Prop := ∀ a l r : ℕ, 3 ≤ a → ¬ a.Prime → Odd a → 0 < l → 1 ≤ r →
  bounded a l r → ¬ divisible a l r

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.H3 := by
  intro h1 h2 a l r ha ho hl hr hd
  have hh := first_digit (by omega : 0<a) hr hd
  have hlt : r^l < (r+1)^l := Nat.pow_lt_pow_left (by omega) hl.ne'
  have hv : a^l ≤ (r+1)^l-r^l := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hh
  have ha' : a ≤ r := by
    by_contra! hn
    have hpow : (r+1)^l ≤ a^l := Nat.pow_le_pow_left hn l
    have hpos : 0<r^l := pow_pos (by omega) _
    omega
  have hb : bounded a l r := by
    refine ⟨ha',?_⟩
    intro p hp hpa
    have ho' : Odd p := by
      rcases hp.eq_two_or_odd with rfl|h
      · exact False.elim (ho.not_two_dvd_nat hpa)
      · exact Nat.odd_iff.mpr h
    exact valuation_bound hp ho' hl ((pow_dvd_pow_of_dvd hpa l).trans hh)
  by_cases h : a.Prime
  · exact h1 a l r ha h ho hl hr hb hd
  · exact h2 a l r ha h ho hl hr hb hd

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2
