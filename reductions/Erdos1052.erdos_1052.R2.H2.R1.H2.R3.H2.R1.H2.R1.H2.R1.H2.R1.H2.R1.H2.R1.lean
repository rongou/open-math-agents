import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t s u w x : ℕ) (V : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ V ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ V ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        s.Prime ∧ s ≠ 2 ∧ s ≠ q ∧ ¬ q ∣ 1 + s ∧ s ∉ V ∧ r < s ∧ 1 + s = r * u ∧
        w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ ¬ q ∣ 1 + w ∧ w ∉ V ∧ s < w ∧ 1 + w = s * x ∧
        V.card + 4 ≤ a + 1 - k₀ ∧
        (∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (∃ c : ℕ, ordCompl[q] (2 ^ a + 1) = w * c ∧ c ∣ ∏ p ∈ V, p ∧
          c * (1 + d) * t * u * x * (∏ p ∈ V, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ V, p)}.Finite

def H2 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d r t s u w x : ℕ) (V : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ V ∧
        r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ ¬ q ∣ 1 + r ∧ r ∉ V ∧
        d < r ∧ 1 + r = d * t ∧ 2 * q ^ j' ∣ 1 + d ∧
        s.Prime ∧ s ≠ 2 ∧ s ≠ q ∧ ¬ q ∣ 1 + s ∧ s ∉ V ∧ r < s ∧ 1 + s = r * u ∧
        w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ ¬ q ∣ 1 + w ∧ w ∉ V ∧ s < w ∧ 1 + w = s * x ∧
        V.card + 4 ≤ a + 1 - k₀ ∧
        (∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (∃ z ∈ V, w < z ∧ w ∣ 1 + z) ∧ ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ V, p ∧
          ordCompl[q] (2 ^ a + 1) * (1 + d) * t * u * x * (∏ p ∈ V, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * (w * ∏ p ∈ V, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ q k v j b hq hn hk hv hj hw hb hd hf
  apply ((h₁ q k v j b hq hn hk hv hj hw hb hd hf).union
    (h₂ q k v j b hq hn hk hv hj hw hb hd hf)).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d,r,t,s,u,U,dp,dn,dq,du,
    rp,rn,rq,rshift,ru,hdr,ht,hshift,sp,sn,sq,ss,su,hrs,hu,hc,hall,⟨w,hw,hsw,x,hx⟩,hdiv,he⟩
  let V := U.erase w
  obtain ⟨wp, wn, wq, ws⟩ := hall w hw
  have card : V.card + 4 ≤ b * m + 1 - k := by
    have := Finset.card_erase_add_one hw
    dsimp [V]
    omega
  have sub : ∀ {p}, p ∈ V → p ∈ U := fun h => Finset.mem_of_mem_erase h
  let C := ordCompl[q] (2 ^ (b * m) + 1)
  let A := 2 ^ (b * m + 1 - k) * q ^ j
  let P := ∏ p ∈ V, p
  let B := ∏ p ∈ V, (1 + p)
  have ep : (∏ p ∈ U, p) = w * P := (Finset.mul_prod_erase U _ hw).symm
  have eb : (∏ p ∈ U, (1 + p)) = (1 + w) * B := (Finset.mul_prod_erase U _ hw).symm
  change C ∣ ∏ p ∈ U, p at hdiv
  rw [ep] at hdiv
  change C * (1 + d) * t * u * (∏ p ∈ U, (1 + p)) = A * (s * ∏ p ∈ U, p) at he
  rw [ep, eb, hx] at he
  have e : C * (1 + d) * t * u * x * B = A * (w * P) := by
    apply Nat.eq_of_mul_eq_mul_left sp.pos
    convert he using 1 <;> ring
  by_cases h : w ∣ C
  · obtain ⟨c, ec⟩ := h
    left
    refine ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d,r,t,s,u,w,x,V,dp,dn,dq,
      fun h => du (sub h),rp,rn,rq,rshift,fun h => ru (sub h),hdr,ht,hshift,sp,sn,sq,ss,fun h => su (sub h),hrs,hu,wp,wn,wq,ws,
      Finset.notMem_erase _ _,hsw,hx,card,fun p h => hall p (sub h),c,ec,?_,?_⟩
    · rw [ec] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left wp.pos hdiv
    · rw [ec] at e
      apply Nat.eq_of_mul_eq_mul_left wp.pos
      convert e using 1 <;> ring
  · right
    have hsd : ¬ w ∣ 1 + d := fun h => by
      have := Nat.le_of_dvd (by omega : 0 < 1 + d) h
      omega
    have hst : ¬ w ∣ t := fun h => by
      have ht' : t ≤ 1 + r := ht ▸ Nat.le_mul_of_pos_left _ dp.pos
      have htpos : 0 < t := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ht
      have := Nat.le_of_dvd htpos h
      obtain ⟨i, hi⟩ := rp.odd_of_ne_two rn
      obtain ⟨l, hl⟩ := wp.odd_of_ne_two wn
      omega
    have hwu : ¬ w ∣ u := fun h => by
      have hle : u ≤ 1 + s := hu ▸ Nat.le_mul_of_pos_left _ rp.pos
      have hp : 0 < u := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hu
      have := Nat.le_of_dvd hp h
      obtain ⟨i, hi⟩ := sp.odd_of_ne_two sn
      obtain ⟨l, hl⟩ := wp.odd_of_ne_two wn
      omega
    have hsu : ¬ w ∣ x := fun h => by
      have hx : w ∣ 1 + w := hx ▸ dvd_mul_of_dvd_right h _
      exact wp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl w)).mpr hx)
    have hprod : w ∣ C * (1 + d) * t * u * x * B := e ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hB : w ∣ B := by simpa only [wp.dvd_mul, h, hsd, hst, hwu, hsu, false_or, or_false] using hprod
    obtain ⟨z, hwV, hwz⟩ := (wp.prime.dvd_finsetProd_iff _).mp hB
    have hl := Nat.le_of_dvd (by omega : 0 < 1 + z) hwz
    obtain ⟨i, hi⟩ := wp.odd_of_ne_two wn
    obtain ⟨l, hl'⟩ := (hall z (sub hwV)).1.odd_of_ne_two (hall z (sub hwV)).2.1
    have hne : z ≠ w := Finset.ne_of_mem_erase hwV
    exact ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d,r,t,s,u,w,x,V,dp,dn,dq,
      fun h => du (sub h),rp,rn,rq,rshift,fun h => ru (sub h),hdr,ht,hshift,sp,sn,sq,ss,fun h => su (sub h),hrs,hu,wp,wn,wq,ws,
      Finset.notMem_erase _ _,hsw,hx,card,fun p h => hall p (sub h),⟨z,hwV,by omega,hwz⟩,
      (wp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hdiv,e⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
