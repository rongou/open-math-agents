import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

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
        ∃ c : ℕ, ordCompl[q] (2 ^ a + 1) = s * c ∧ c ∣ ∏ p ∈ V, p ∧
          c * (1 + d) * t * u * (∏ p ∈ V, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ V, p}.Finite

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
        (∃ w ∈ V, s < w ∧ s ∣ 1 + w) ∧ ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ V, p ∧
          ordCompl[q] (2 ^ a + 1) * (1 + d) * t * u * (∏ p ∈ V, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * (s * ∏ p ∈ V, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro h₁ h₂ q k v j b hq hn hk hv hj hw hb hd hf
  apply ((h₁ q k v j b hq hn hk hv hj hw hb hd hf).union
    (h₂ q k v j b hq hn hk hv hj hw hb hd hf)).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq, du,
    rp, rn, rq, rshift, ru, hdr, ht, hshift, hc, hall, ⟨s, hs, hrs, u, hu⟩, hdiv, he⟩
  let V := U.erase s
  obtain ⟨sp, sn, sq, ss⟩ := hall s hs
  have card : V.card + 3 ≤ b * m + 1 - k := by
    have := Finset.card_erase_add_one hs
    dsimp [V]
    omega
  have sub : ∀ {p}, p ∈ V → p ∈ U := fun h => Finset.mem_of_mem_erase h
  let C := ordCompl[q] (2 ^ (b * m) + 1)
  let A := 2 ^ (b * m + 1 - k) * q ^ j
  let P := ∏ p ∈ V, p
  let B := ∏ p ∈ V, (1 + p)
  have ep : (∏ p ∈ U, p) = s * P := (Finset.mul_prod_erase U _ hs).symm
  have eb : (∏ p ∈ U, (1 + p)) = (1 + s) * B := (Finset.mul_prod_erase U _ hs).symm
  change C ∣ ∏ p ∈ U, p at hdiv
  rw [ep] at hdiv
  change C * (1 + d) * t * (∏ p ∈ U, (1 + p)) = A * (r * ∏ p ∈ U, p) at he
  rw [ep, eb, hu] at he
  have e : C * (1 + d) * t * u * B = A * (s * P) := by
    apply Nat.eq_of_mul_eq_mul_left rp.pos
    convert he using 1 <;> ring
  by_cases h : s ∣ C
  · obtain ⟨c, ec⟩ := h
    left
    refine ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d,r,t,s,u,V,dp,dn,dq,
      fun h => du (sub h),rp,rn,rq,rshift,fun h => ru (sub h),hdr,ht,hshift,sp,sn,sq,ss,
      Finset.notMem_erase _ _,hrs,hu,card,fun p h => hall p (sub h),c,ec,?_,?_⟩
    · rw [ec] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left sp.pos hdiv
    · rw [ec] at e
      apply Nat.eq_of_mul_eq_mul_left sp.pos
      convert e using 1 <;> ring
  · right
    have hsd : ¬ s ∣ 1 + d := fun h => by
      have := Nat.le_of_dvd (by omega : 0 < 1 + d) h
      omega
    have hst : ¬ s ∣ t := fun h => by
      have ht' : t ≤ 1 + r := ht ▸ Nat.le_mul_of_pos_left _ dp.pos
      have htpos : 0 < t := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ht
      have := Nat.le_of_dvd htpos h
      obtain ⟨i, hi⟩ := rp.odd_of_ne_two rn
      obtain ⟨l, hl⟩ := sp.odd_of_ne_two sn
      omega
    have hsu : ¬ s ∣ u := fun h => by
      have hx : s ∣ 1 + s := hu ▸ dvd_mul_of_dvd_right h _
      exact sp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl s)).mpr hx)
    have hx : s ∣ C * (1 + d) * t * u * B := e ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hB : s ∣ B := by simpa only [sp.dvd_mul, h, hsd, hst, hsu, false_or, or_false] using hx
    obtain ⟨w, hwV, hsw⟩ := (sp.prime.dvd_finsetProd_iff _).mp hB
    have hl := Nat.le_of_dvd (by omega : 0 < 1 + w) hsw
    obtain ⟨i, hi⟩ := sp.odd_of_ne_two sn
    obtain ⟨l, hl'⟩ := (hall w (sub hwV)).1.odd_of_ne_two (hall w (sub hwV)).2.1
    have hne : w ≠ s := Finset.ne_of_mem_erase hwV
    exact ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d,r,t,s,u,V,dp,dn,dq,
      fun h => du (sub h),rp,rn,rq,rshift,fun h => ru (sub h),hdr,ht,hshift,sp,sn,sq,ss,
      Finset.notMem_erase _ _,hrs,hu,card,fun p h => hall p (sub h),⟨w,hwV,by omega,hsw⟩,
      (sp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hdiv,e⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
