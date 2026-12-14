import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t s u : ℕ) (V : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ V ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ V ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        s.Prime ∧ s ≠ 2 ∧ s ≠ q ∧ ¬ q ∣ 1 + s ∧ s ∉ V ∧ r < s ∧ 1 + s = r * u ∧
        V.card + 3 ≤ a + 1 - k₀ ∧
        (∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) = s * ∏ p ∈ V, p ∧
        (1 + d) * t * u * (∏ p ∈ V, (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j'}.Finite

def H2 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t s u : ℕ) (V : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ V ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ V ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        s.Prime ∧ s ≠ 2 ∧ s ≠ q ∧ ¬ q ∣ 1 + s ∧ s ∉ V ∧ r < s ∧ 1 + s = r * u ∧
        V.card + 3 ≤ a + 1 - k₀ ∧
        (∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ∃ c L : ℕ, ordCompl[q] (2 ^ a + 1) = s * c ∧ (∏ p ∈ V, p) = c * L ∧
          (1 + d) * t * u * (∏ p ∈ V, (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j' * L ∧
          ∃ w ∈ V, ¬ w ∣ c ∧ (w ∣ (1 + d) * t * u ∨ ∃ z ∈ V, w < z ∧ w ∣ 1 + z)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ q k v j b hq hn hk hv hj hw hb hd hf
  apply ((h₁ q k v j b hq hn hk hv hj hw hb hd hf).union
    (h₂ q k v j b hq hn hk hv hj hw hb hd hf)).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d,r,t,s,u,V,dp,dn,dq,du,
    rp,rn,rq,rs,ru,hdr,ht,hshift,sp,sn,sq,ss,su,hrs,hu,card,hall,c,ec,hdiv,he⟩
  obtain ⟨L, eL⟩ := hdiv
  have cp : 0 < c := by
    by_contra! hh
    rw [ec, Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at hgt
    omega
  have e : (1+d)*t*u*(∏ p ∈ V, (1+p)) = 2^(b*m+1-k)*q^j*L := by
    apply Nat.eq_of_mul_eq_mul_left cp
    rw [eL] at he
    convert he using 1 <;> ring
  by_cases h : ∀ w ∈ V, w ∣ c
  · have eq := Nat.dvd_antisymm (Finset.prod_primes_dvd c (fun w hw => (hall w hw).1.prime) h)
        (show c ∣ ∏ w ∈ V, w from ⟨L,eL⟩)
    have one : L = 1 := by
      apply Nat.eq_of_mul_eq_mul_left cp
      simpa [← eL] using eq
    left
    exact ⟨hm,ho,hqm,hcop,hka,h5,hval,hgt,hsq,d,r,t,s,u,V,dp,dn,dq,du,rp,rn,rq,rs,ru,
      hdr,ht,hshift,sp,sn,sq,ss,su,hrs,hu,card,hall, by simpa [eq] using ec, by simpa [one] using e⟩
  · push Not at h
    obtain ⟨w,hwV,hwc⟩ := h
    have wp := (hall w hwV).1
    have dw : w ∣ ∏ p ∈ V, p := Finset.dvd_prod_of_mem _ hwV
    rw [eL] at dw
    have wl := (wp.dvd_mul.mp dw).resolve_left hwc
    have wb : w ∣ (1+d)*t*u*(∏ p ∈ V, (1+p)) := e ▸ dvd_mul_of_dvd_right wl _
    right
    refine ⟨hm,ho,hqm,hcop,hka,h5,hval,hgt,hsq,d,r,t,s,u,V,dp,dn,dq,du,rp,rn,rq,rs,ru,
      hdr,ht,hshift,sp,sn,sq,ss,su,hrs,hu,card,hall,c,L,ec,eL,e,w,hwV,hwc,?_⟩
    rcases wp.dvd_mul.mp wb with h | h
    · exact Or.inl h
    obtain ⟨z,hz,hz'⟩ := (wp.prime.dvd_finsetProd_iff _).mp h
    have := Nat.le_of_dvd (by omega : 0 < 1+z) hz'
    obtain ⟨i,hi⟩ := wp.odd_of_ne_two (hall w hwV).2.1
    obtain ⟨l,hl⟩ := (hall z hz).1.odd_of_ne_two (hall z hz).2.1
    have ne : w ≠ z := by
      rintro rfl
      exact wp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl w)).mpr hz')
    exact Or.inr ⟨z,hz,by omega,hz'⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
