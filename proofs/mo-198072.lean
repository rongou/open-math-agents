import OMAStatements.S_mo_198072

theorem OMA.solution : type_of% @OMA.S_mo_198072.main := by
  intro G _ _ _ P Q hd hu
  have hprime (p : ℕ) (hp : p ∈ P ∪ Q) : p.Prime := (hu ▸ hp).1
  have hpq (p q : ℕ) (hp : p ∈ P) (hq : q ∈ Q) : p.Coprime q :=
    (Nat.coprime_primes (hprime p (Or.inl hp)) (hprime q (Or.inr hq))).2
      (fun e => Set.disjoint_left.mp hd hp (e ▸ hq))
  have hpow (x : G) (p q : ℕ) (hp : p.Prime) (hx : orderOf x = p*q) : orderOf (x^p) = q := by
    rw [orderOf_pow, hx, Nat.gcd_eq_right (dvd_mul_right p q), Nat.mul_div_cancel_left _ hp.pos]
  have hcentral (a : G) (p q : ℕ) (ha : orderOf a = p) (hc : p.Coprime q)
      (h : a^q ∈ Subgroup.center G) : a ∈ Subgroup.center G := by
    let H := Subgroup.center G
    have hh : (QuotientGroup.mk' H a)^q = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact h
    have hd₁ : orderOf (QuotientGroup.mk' H a) ∣ p := by
      rw [← ha]
      exact orderOf_map_dvd _ _
    have hd₂ := orderOf_dvd_of_pow_eq_one hh
    have ho : orderOf (QuotientGroup.mk' H a) = 1 := Nat.eq_one_of_dvd_coprimes hc hd₁ hd₂
    exact (QuotientGroup.eq_one_iff a).mp (orderOf_eq_one_iff.mp ho)
  constructor
  · intro h x p q hp hq hx
    by_contra! hn
    exact h _ _ hn.2 hn.1
      (hpow x q p (hprime q (Or.inr hq)) (by simpa [Nat.mul_comm] using hx) ▸ hp)
      (hpow x p q (hprime p (Or.inl hp)) hx ▸ hq)
      ((Commute.refl x).pow_pow q p)
  · intro h a b ha hb hp hq hab
    have hc := hpq _ _ hp hq
    have ho : orderOf (a*b) = orderOf a * orderOf b := hab.orderOf_mul_eq_mul_orderOf_of_coprime hc
    rcases h (a*b) _ _ hp hq ho with h₁ | h₂
    · rw [hab.mul_pow, pow_orderOf_eq_one, one_mul] at h₁
      exact hb (hcentral b _ _ rfl hc.symm h₁)
    · rw [hab.mul_pow, pow_orderOf_eq_one, mul_one] at h₂
      exact ha (hcentral a _ _ rfl hc h₂)
