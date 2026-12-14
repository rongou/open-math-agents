import OMAReductions.R_arxiv_2107_03197_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A difference-of-squares reduction for the shortest-even perfect triangle case. -/

namespace OMA.R_arxiv_2107_03197_R2_H1_R1

private lemma nat_root {z : ℤ} (h : IsSquare (z : ℚ)) : ∃ n : ℕ, (n : ℤ)^2 = z := by
  rw [Rat.isSquare_intCast_iff] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x.natAbs, by rw [Int.natAbs_sq, pow_two, hx]⟩

/-- The even side and half-sum and half-difference of the odd sides supply
integer coordinates for the short-side median. -/
theorem short_median_coordinates {A B C : ℕ} (hA : Even A) (hB : Odd B) (hC : Odd C)
    (hBC : B ≤ C) (hm : IsSquare ((2*(B:ℤ)^2+2*(C:ℤ)^2-(A:ℤ)^2 : ℤ) : ℚ)) :
    ∃ h s d u : ℕ, A = 2*h ∧ B+d = s ∧ C = s+d ∧
      (u : ℤ)^2 + (h : ℤ)^2 = (s : ℤ)^2 + (d : ℤ)^2 := by
  obtain ⟨h, hh⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  let s := b+c+1
  let d := c-b
  have hcb : b ≤ c := by omega
  have heA : A = 2*h := by omega
  have heB : B+d = s := by dsimp [s,d]; omega
  have heC : C = s+d := by dsimp [s,d]; omega
  have heB' : (B:ℤ) = (s:ℤ)-(d:ℤ) := by
    have ht : (B:ℤ)+(d:ℤ)=(s:ℤ) := by exact_mod_cast heB
    omega
  have heC' : (C:ℤ) = (s:ℤ)+(d:ℤ) := by exact_mod_cast heC
  obtain ⟨v, hv⟩ := nat_root hm
  have hv4 : (v:ℤ)^2 = 4*((s:ℤ)^2+(d:ℤ)^2-(h:ℤ)^2) := by
    rw [hv, heB', heC', heA]
    push_cast
    ring
  have hvEven : Even v := by
    rcases Nat.even_or_odd v with h | ⟨t, ht⟩
    · exact h
    · rw [ht] at hv4
      push_cast at hv4
      ring_nf at hv4
      omega
  obtain ⟨u, hu⟩ := hvEven
  refine ⟨h,s,d,u,heA,heB,heC,?_⟩
  rw [hu] at hv4
  push_cast at hv4
  nlinarith only [hv4]

/-- The two positive factors of the short-side median equation are
s−u and s+u. The smaller factor is strictly less than h/3. -/
theorem short_median_factor_bounds {h s d u : ℕ} (hh : 0 < h) (hd : d < h)
    (hs : 2*h+d ≤ s)
    (hm : (u:ℤ)^2+(h:ℤ)^2=(s:ℤ)^2+(d:ℤ)^2) :
    ∃ j k : ℕ, 0 < j ∧ 3*j < h ∧ j < k ∧
      j+k = 2*s ∧ j*k = h^2-d^2 := by
  have hds : (d:ℤ) < h := by exact_mod_cast hd
  have hD : 0 < (h:ℤ)^2-(d:ℤ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hds) (show 0 < (h:ℤ)+(d:ℤ) by positivity)]
  have hus : u < s := by
    by_contra! hsus
    have hI : (s:ℤ) ≤ u := by exact_mod_cast hsus
    have hsq := pow_le_pow_left₀ (show (0:ℤ) ≤ s by positivity) hI 2
    omega
  have hhu : h < u := by
    by_contra! hsmall
    have hI : (u:ℤ) ≤ h := by exact_mod_cast hsmall
    have hsq := pow_le_pow_left₀ (show (0:ℤ) ≤ u by positivity) hI 2
    have hSI : 2*(h:ℤ) ≤ s := by exact_mod_cast (show 2*h ≤ s by omega)
    have hsq' := pow_le_pow_left₀ (show (0:ℤ) ≤ 2*h by positivity) hSI 2
    have hh' : (h:ℤ)^2 > 0 := by positivity
    nlinarith only [hsq, hsq', hm, hh', sq_nonneg (d:ℤ)]
  let j := s-u
  let k := s+u
  have hprod : (j:ℤ)*(k:ℤ) = (h:ℤ)^2-(d:ℤ)^2 := by
    dsimp [j,k]
    rw [Nat.cast_sub hus.le]
    nlinarith only [hm]
  have hj : 0 < j := Nat.sub_pos_of_lt hus
  have hbig : 3*j < h := by
    by_contra! hhj
    have hz : (h:ℤ) ≤ 3*j := by exact_mod_cast hhj
    have hk : 3*(h:ℤ) < k := by
      change 3*(h:ℤ) < ((s+u:ℕ):ℤ)
      push_cast
      have hSI : 2*(h:ℤ) ≤ s := by exact_mod_cast (show 2*h ≤ s by omega)
      have huI : (h:ℤ) < u := by exact_mod_cast hhu
      omega
    have hp := mul_pos (show (0:ℤ) < j by exact_mod_cast hj) (sub_pos.mpr hk)
    have hm' := mul_nonneg (sub_nonneg.mpr hz) (show (0:ℤ) ≤ h by positivity)
    nlinarith only [hp, hm', hprod, sq_nonneg (d:ℤ)]
  refine ⟨j,k,hj,hbig,by dsimp [j,k]; omega, by dsimp [j,k]; omega,?_⟩
  have hd2 : d^2 ≤ h^2 := Nat.pow_le_pow_left hd.le 2
  exact_mod_cast (show (j:ℤ)*(k:ℤ) = ((h^2-d^2:ℕ):ℤ) by
    rw [Nat.cast_sub hd2]
    push_cast
    exact hprod)

private lemma square_to_ZMod {p : ℕ} {z : ℤ} (h : IsSquare (z : ℚ)) :
    IsSquare (z : ZMod p) := by
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp h
  refine ⟨(r:ZMod p), ?_⟩
  simpa only [Int.cast_mul] using congrArg (fun x : ℤ ↦ (x:ZMod p)) hr

/-- If two sides share an odd prime that does not divide the third, the
two corresponding median expressions force both 2 and −1 to be squares
modulo that prime. -/
theorem common_prime_mod_eight {p a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : p ∣ a) (hb : p ∣ b) (hc : ¬p ∣ c)
    (hma : IsSquare ((2*(b:ℤ)^2+2*(c:ℤ)^2-(a:ℤ)^2 : ℤ) : ℚ))
    (hmc : IsSquare ((2*(a:ℤ)^2+2*(b:ℤ)^2-(c:ℤ)^2 : ℤ) : ℚ)) :
    p % 8 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr ha
  have hb' : (b:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hb
  have hc' : (c:ZMod p) ≠ 0 := fun h ↦ hc ((ZMod.natCast_eq_zero_iff c p).mp h)
  have h2 := square_to_ZMod (p := p) hma
  have hn := square_to_ZMod (p := p) hmc
  push_cast at h2 hn
  simp only [ha',hb',zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add,add_zero,sub_zero,zero_sub]
    at h2 hn
  have hcsq : IsSquare ((c:ZMod p)^2) := ⟨c,pow_two _⟩
  have h2' : IsSquare (2 : ZMod p) := by
    have h := h2.div hcsq
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ hc')] at h
  have hn' : IsSquare (-1 : ZMod p) := by
    have h := hn.div hcsq
    rwa [neg_div,div_self (pow_ne_zero _ hc')] at h
  have hp8 := (ZMod.exists_sq_eq_two_iff hp2).mp h2'
  have hp4 := ZMod.exists_sq_eq_neg_one_iff.mp hn'
  omega

/-- The isosceles case with the even base shortest, formulated as two simultaneous squares. -/
def H1 : Prop :=
  ∀ h s u : ℕ, 0 < h → 2*h ≤ s → Odd s → Nat.Coprime h s →
    (u:ℤ)^2+(h:ℤ)^2 = (s:ℤ)^2 →
      ¬ IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2 : ℤ) : ℚ)

/-- The scalene case after fixing the short-side median by a factor pair. -/
def H2 : Prop :=
  ¬ ∃ h s d j k : ℕ, 0 < h ∧ 0 < d ∧ d < h ∧ 2*h+d ≤ s ∧ Odd (s+d) ∧
    Nat.gcd (2*h) (Nat.gcd (s-d) (s+d)) = 1 ∧
    0 < j ∧ 3*j < h ∧ j < k ∧ j+k = 2*s ∧ j*k = h^2-d^2 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      ((p ∣ 2*h ∧ p ∣ s-d) ∨ (p ∣ 2*h ∧ p ∣ s+d) ∨ (p ∣ s-d ∧ p ∣ s+d)) →
      p % 8 = 1) ∧
    IsSquare ((((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ)

theorem main : H1 → H2 → OMA.R_arxiv_2107_03197_R2.H1 := by
  intro hiso hsc
  rintro ⟨A,B,C,hA,hAB,hBC,htri,hg,he,hoB,hoC,hArea,hmA,hmB,hmC⟩
  obtain ⟨h,s,d,u,ha,hb,hc,hU⟩ := short_median_coordinates he hoB hoC hBC hmA
  have hh : 0 < h := by omega
  have hd : d < h := by omega
  have hs : 2*h+d ≤ s := by omega
  have hB' : B = s-d := by omega
  have hg' : Nat.gcd (2*h) (Nat.gcd (s-d) (s+d)) = 1 := by
    simpa only [ha,hB',hc] using hg
  have hodd : Odd (s+d) := by simpa only [hc] using hoC
  have hbi : (B:ℤ)=(s:ℤ)-(d:ℤ) := by
    have ht : (B:ℤ)+(d:ℤ)=(s:ℤ) := by exact_mod_cast hb
    omega
  have hci : (C:ℤ)=(s:ℤ)+(d:ℤ) := by exact_mod_cast hc
  have hmedB : IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ) := by
    have h : 2*(A:ℤ)^2+2*(C:ℤ)^2-(B:ℤ)^2 =
        8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) := by
      rw [ha,hbi,hci]
      push_cast
      ring
    simpa only [h] using hmB
  have hmedC : IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ) := by
    have h : 2*(A:ℤ)^2+2*(B:ℤ)^2-(C:ℤ)^2 =
        8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) := by
      rw [ha,hbi,hci]
      push_cast
      ring
    simpa only [h] using hmC
  have hcommon : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ((p ∣ 2*h ∧ p ∣ s-d) ∨ (p ∣ 2*h ∧ p ∣ s+d) ∨ (p ∣ s-d ∧ p ∣ s+d)) →
      p % 8 = 1 := by
    intro p hp hp2 hpairs
    simp only [← ha, ← hB', ← hc] at hpairs
    have hn (h1 : p ∣ A) (h2 : p ∣ B) (h3 : p ∣ C) : False :=
      hp.not_dvd_one (hg ▸ Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3))
    rcases hpairs with ⟨h1,h2⟩ | ⟨h1,h3⟩ | ⟨h2,h3⟩
    · exact common_prime_mod_eight hp hp2 h1 h2 (hn h1 h2) hmA hmC
    · exact common_prime_mod_eight hp hp2 h1 h3
        (fun h2 ↦ hn h1 h2 h3) (by simpa [add_comm (2*(B:ℤ)^2)] using hmA) hmB
    · exact common_prime_mod_eight hp hp2 h2 h3
        (fun h1 ↦ hn h1 h2 h3) (by simpa [add_comm (2*(A:ℤ)^2)] using hmB) hmA
  by_cases hd0 : d=0
  · subst d
    simp only [Nat.sub_zero,Nat.add_zero,Nat.gcd_self] at hg' hodd hs
    have hco : Nat.Coprime h s := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.dvd_one.mp <| hg' ▸
      Nat.dvd_gcd ((Nat.gcd_dvd_left h s).trans (dvd_mul_left h 2)) (Nat.gcd_dvd_right h s)
    exact hiso h s u hh hs hodd hco (by simpa using hU) (by simpa using hmedB)
  · obtain ⟨j,k,hj,hj3,hjk,hplus,hprod⟩ := short_median_factor_bounds hh hd hs hU
    have hAreaEq : (A+B+C : ℤ)*(-A+B+C)*(A-B+C)*(A+B-C) =
        16*(((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2)) := by
      rw [ha,hbi,hci]
      push_cast
      ring
    rw [hAreaEq] at hArea
    obtain ⟨r,hr⟩ := hArea
    have hsq : IsSquare ((((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2) : ℤ) : ℚ) := by
      refine ⟨r/4,?_⟩
      push_cast at hr ⊢
      nlinarith only [hr]
    exact hsc ⟨h,s,d,j,k,hh,Nat.pos_of_ne_zero hd0,hd,hs,hodd,hg',hj,hj3,hjk,hplus,hprod,hcommon,
      hsq,hmedB,hmedC⟩

end OMA.R_arxiv_2107_03197_R2_H1_R1
