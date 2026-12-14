import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t : ℕ) (U : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ U ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ U ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        U.card + 2 ≤ a + 1 - k₀ ∧
        (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ∃ c : ℕ, ordCompl[q] (2 ^ a + 1) = r * c ∧ c ∣ ∏ p ∈ U, p ∧
          c * (1 + d) * t * (∏ p ∈ U, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ U, p}.Finite

def H2 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t : ℕ) (U : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ U ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ U ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        U.card + 2 ≤ a + 1 - k₀ ∧
        (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (∃ s ∈ U, r < s ∧ r ∣ 1 + s) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ U, p ∧
        ordCompl[q] (2 ^ a + 1) * (1 + d) * t * (∏ p ∈ U, (1 + p)) =
          2 ^ (a + 1 - k₀) * q ^ j' * (r * ∏ p ∈ U, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ q k v j b hq hn hk hv hj hw hb hd hf
  apply ((h₁ q k v j b hq hn hk hv hj hw hb hd hf).union
    (h₂ q k v j b hq hn hk hv hj hw hb hd hf)).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, T, dp, dn, dq, dout,
    hshift, hc, hall, ⟨r, hr, hdr, t, ht⟩, hdiv, he⟩
  let U := T.erase r
  obtain ⟨rp, rn, rq, rshift⟩ := hall r hr
  have hcard : U.card + 2 ≤ b * m + 1 - k := by
    have := Finset.card_erase_add_one hr
    dsimp [U]
    omega
  have hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p :=
    fun p h => hall p (Finset.mem_of_mem_erase h)
  let C := ordCompl[q] (2 ^ (b * m) + 1)
  let A := 2 ^ (b * m + 1 - k) * q ^ j
  let P := ∏ p ∈ U, p
  let V := ∏ p ∈ U, (1 + p)
  have eP : (∏ p ∈ T, p) = r * P := (Finset.mul_prod_erase T (fun p : ℕ => p) hr).symm
  have eV : (∏ p ∈ T, (1 + p)) = (1 + r) * V :=
    (Finset.mul_prod_erase T (fun p : ℕ => 1 + p) hr).symm
  change C ∣ ∏ p ∈ T, p at hdiv
  rw [eP] at hdiv
  change C * ((1 + d) * ∏ p ∈ T, (1 + p)) = A * (d * ∏ p ∈ T, p) at he
  rw [eP, eV, ht] at he
  have e : C * (1 + d) * t * V = A * (r * P) := by
    apply Nat.eq_of_mul_eq_mul_left dp.pos
    convert he using 1 <;> ring
  have du : d ∉ U := fun h => dout (Finset.mem_of_mem_erase h)
  by_cases h : r ∣ C
  · obtain ⟨c, ec⟩ := h
    left
    refine ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq, du,
      rp, rn, rq, rshift, Finset.notMem_erase _ _, hdr, ht, hshift, hcard, hU, c, ec, ?_, ?_⟩
    · rw [ec] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left rp.pos hdiv
    · rw [ec] at e
      apply Nat.eq_of_mul_eq_mul_left rp.pos
      convert e using 1 <;> ring
  · right
    have hx : r ∣ C * (1 + d) * t * V := e ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hrd : ¬ r ∣ 1 + d := by
      intro hh
      have hl := Nat.le_of_dvd (by omega : 0 < 1 + d) hh
      obtain ⟨x, hx⟩ := dp.odd_of_ne_two dn
      obtain ⟨y, hy⟩ := rp.odd_of_ne_two rn
      omega
    have hrt : ¬ r ∣ t := by
      intro hh
      have hl : r ∣ 1 + r := ht ▸ dvd_mul_of_dvd_right hh _
      exact rp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hl)
    have hnprod : ¬ r ∣ C * (1 + d) * t := by
      simpa only [rp.dvd_mul, not_or] using And.intro (And.intro h hrd) hrt
    obtain ⟨s, hs, hrs⟩ := (rp.prime.dvd_finsetProd_iff _).mp ((rp.dvd_mul.mp hx).resolve_left hnprod)
    have hl := Nat.le_of_dvd (by omega : 0 < 1 + s) hrs
    have hne := Finset.ne_of_mem_erase hs
    obtain ⟨x, hxr⟩ := rp.odd_of_ne_two rn
    obtain ⟨y, hys⟩ := (hU s hs).1.odd_of_ne_two (hU s hs).2.1
    exact ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, r, t, U, dp, dn, dq, du,
      rp, rn, rq, rshift, Finset.notMem_erase _ _, hdr, ht, hshift, hcard, hU,
      ⟨s, hs, by omega, hrs⟩, (rp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hdiv, e⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2
