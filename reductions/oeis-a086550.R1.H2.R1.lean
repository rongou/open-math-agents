import OMAReductions.R_oeis_a086550_R1

/-!
# Consecutive divisor-count differences divisible by four

Credit: @pRizz
The three slopes 6, 8 and 9 from Goldston, Graham, Pintz and Yıldırım,
with prescribed factors chosen for an exact difference rather than a ratio.
H1 is a specialization of their semiprime sieve theorem, in the formulation
of Eberhard, arXiv:2505.00727, Theorem 1. H2 holds the remaining differences.
-/

namespace OMA.R_oeis_a086550_R1_H2_R1

/-- One successful pair of semiprime quotients for the fixed weighted triple. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ x : ℕ, B < x ∧
    let E (v r : ℕ) := ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 < p ∧ 11 < q ∧ v = r * (p*q)
    let e₁ := E (6*x+1) (5^(2*m-1))
    let e₂ := E (8*x+1) (27*7^(m-1))
    let e₃ := E (9*x+1) (2*11^(m-1))
    (e₁ ∧ e₂) ∨ (e₁ ∧ e₃) ∨ (e₂ ∧ e₃)

/-- The tail outside the differences covered by the semiprime construction. -/
def H2 : Prop :=
  ∀ n : ℕ, 106 < n → ¬ 4 ∣ n →
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k-1).divisors.card + n

private theorem small_coprime_prime {a p : ℕ} (ha : 0 < a) (ha11 : a ≤ 11)
    (hp : p.Prime) (hp11 : 11 < p) : a.Coprime p :=
  ((hp.coprime_iff_not_dvd).mpr (fun h => (not_le_of_gt (ha11.trans_lt hp11))
    (Nat.le_of_dvd ha h))).symm

private theorem card_four_factors {a b p q i j : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (ha11 : a ≤ 11) (hb11 : b ≤ 11)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp11 : 11 < p) (hq11 : 11 < q) :
    ((a^i*b^j)*(p*q)).divisors.card = 4*(i+1)*(j+1) := by
  have hbase : a.Coprime b := (ha.coprime_iff_not_dvd).mpr
    (fun h => hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp h))
  have hpair : p.Coprime q := (hp.coprime_iff_not_dvd).mpr
    (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have base_pow : (a^i).Coprime (b^j) := (hbase.pow_left i).pow_right j
  have hcp : (a^i*b^j).Coprime p :=
    ((small_coprime_prime ha.pos ha11 hp hp11).pow_left i).mul_left
      ((small_coprime_prime hb.pos hb11 hp hp11).pow_left j)
  have hcq : (a^i*b^j).Coprime q :=
    ((small_coprime_prime ha.pos ha11 hq hq11).pow_left i).mul_left
      ((small_coprime_prime hb.pos hb11 hq hq11).pow_left j)
  have hall : (a^i*b^j).Coprime (p*q) := hcp.mul_right hcq
  have hcard {r k : ℕ} (hr : r.Prime) : (r^k).divisors.card = k+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hr]
  have hcardPrime {r : ℕ} (hr : r.Prime) : r.divisors.card = 2 := by
    simpa using (hcard (k:=1) hr)
  rw [hall.card_divisors_mul,base_pow.card_divisors_mul,hpair.card_divisors_mul,
    hcard ha,hcard hb,hcardPrime hp,hcardPrime hq]
  ring

/-- The arithmetic holds whichever pair the sieve supplies. -/
theorem infinitely_many_multiples_four (sieve : H1) {m : ℕ} (hm : 0 < m) :
    {k : ℕ | 2 ≤ k ∧ k.divisors.card = (k-1).divisors.card + 4*m}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨x,hx,h⟩ := sieve m hm (B+2)
  rcases h with h|h|h
  · obtain ⟨⟨p,q,hp,hq,hpq,hp11,hq11,h6⟩,⟨u,v,hu,hv,huv,hu11,hv11,h8⟩⟩ := h
    refine ⟨4*(6*x+1),⟨by omega,?_⟩,by omega⟩
    have pred : 4*(6*x+1)-1=3*(8*x+1) := by omega
    have above : 4*(6*x+1) = (2^2*5^(2*m-1))*(p*q) := by rw [h6]; ring
    have below : 3*(8*x+1) = (3^4*7^(m-1))*(u*v) := by rw [h8]; ring
    rw [pred,above,below,
      card_four_factors (by decide) (by decide) (by decide) (by decide) (by decide)
        hp hq hpq hp11 hq11,
      card_four_factors (by decide) (by decide) (by decide) (by decide) (by decide)
        hu hv huv hu11 hv11]
    omega
  · obtain ⟨⟨p,q,hp,hq,hpq,hp11,hq11,h6⟩,⟨u,v,hu,hv,huv,hu11,hv11,h9⟩⟩ := h
    refine ⟨3*(6*x+1),⟨by omega,?_⟩,by omega⟩
    have pred : 3*(6*x+1)-1=2*(9*x+1) := by omega
    have above : 3*(6*x+1) = (3^1*5^(2*m-1))*(p*q) := by rw [h6]; ring
    have below : 2*(9*x+1) = (2^2*11^(m-1))*(u*v) := by rw [h9]; ring
    rw [pred,above,below,
      card_four_factors (by decide) (by decide) (by decide) (by decide) (by decide)
        hp hq hpq hp11 hq11,
      card_four_factors (by decide) (by decide) (by decide) (by decide) (by decide)
        hu hv huv hu11 hv11]
    omega
  · obtain ⟨⟨p,q,hp,hq,hpq,hp11,hq11,h8⟩,⟨u,v,hu,hv,huv,hu11,hv11,h9⟩⟩ := h
    refine ⟨9*(8*x+1),⟨by omega,?_⟩,by omega⟩
    have pred : 9*(8*x+1)-1=8*(9*x+1) := by omega
    have above : 9*(8*x+1) = (3^5*7^(m-1))*(p*q) := by rw [h8]; ring
    have below : 8*(9*x+1) = (2^4*11^(m-1))*(u*v) := by rw [h9]; ring
    rw [pred,above,below,
      card_four_factors (by decide) (by decide) (by decide) (by decide) (by decide)
        hp hq hpq hp11 hq11,
      card_four_factors (by decide) (by decide) (by decide) (by decide) (by decide)
        hu hv huv hu11 hv11]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a086550_R1.H2 := by
  intro sieve residual n hn
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have hm : 0 < m := by omega
    obtain ⟨k, hk, _⟩ := Set.infinite_iff_exists_gt.mp (infinitely_many_multiples_four sieve hm) 0
    exact ⟨k,hk⟩
  · exact residual n hn h4

end OMA.R_oeis_a086550_R1_H2_R1
