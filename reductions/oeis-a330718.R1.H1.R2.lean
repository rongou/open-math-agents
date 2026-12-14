import OMAReductions.R_oeis_a330718_R1
import Mathlib

/-!
A330718. Reduction of the odd-prime-power branch to a prime-index test.
Credit: @Deldor14. OEIS statement: https://oeis.org/A330718
Parent: https://github.com/lefttosolve2/open-math-agents/pull/249988
The base-three descent through mn_iter and the p=3 application are due to
@wispiANT, https://github.com/lefttosolve2/open-math-agents/pull/123063
(blob 416c0fcb058d4ece6c67ef75c1af353e88faaef1).
The numerator valuation bridge scale_test comes from Deldor14's A332786 work
https://github.com/Deldor14/open-math-agents/tree/f09c797242c19e66462ffa5fea16daf6058f4e81/supplements/2026-12-12
The earlier reduction left tests at p^2 and p^3. Here stabilization with
the prime level changes the residual question to divisibility of a(p) alone.
-/

namespace OMA.R_oeis_a330718_R1_H1_R2

open OMA.S_oeis_a330718

theorem ds_gen (p : ℕ) [Fact p.Prime] (Z n : ℕ) (hn : n ≠ 0)
    (h : p ^ (padicValNat p n + 1) ∣ Z) :
    (Z : ℚ) / n = 0 ∨ 1 ≤ padicValRat p ((Z : ℚ) / n) := by
  rcases Nat.eq_zero_or_pos Z with hZ | hZ
  · left; simp [hZ]
  right
  have hZ' : Z ≠ 0 := by omega
  rw [padicValRat.div (by exact_mod_cast hZ') (by exact_mod_cast hn), padicValRat.of_nat,
    padicValRat.of_nat]
  have := (padicValNat_dvd_iff_le hZ').mp h
  omega

theorem ds_sum (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ 1 ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ 1 ≤ padicValRat p (∑ i ∈ s, g i) := by
  apply Finset.sum_induction g (fun x => x = 0 ∨ 1 ≤ padicValRat p x) _ (Or.inl rfl) h
  intro a b ha hb
  rcases ha with ha | ha
  · simpa [ha] using hb
  rcases hb with hb | hb
  · simpa [hb] using Or.inr ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · exact Or.inr (le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab))

theorem ds_lte (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ) (hj : j ≠ 0) :
    p ^ (padicValNat p j + 1) ∣ 2 ^ (p * j) - 2 ^ j := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h1 : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
  have hferm : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp.out (n := 2)
      ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
    exact (Nat.modEq_iff_dvd' (by omega)).mp h.symm
  have hnd : ¬ p ∣ 2 ^ (p - 1) := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow hd)
    exact hp2 this
  have hv := padicValNat.pow_sub_pow (p := p) (x := 2 ^ (p - 1)) (y := 1) hodd h1 hferm hnd hj
  rw [one_pow] at hv
  have hv1 : 1 ≤ padicValNat p (2 ^ (p - 1) - 1) := by
    have hne : 2 ^ (p - 1) - 1 ≠ 0 := by omega
    exact (padicValNat_dvd_iff_le hne).mp (by simpa using hferm)
  have hne2 : (2 ^ (p - 1)) ^ j - 1 ≠ 0 := by
    have : 1 < (2 ^ (p - 1)) ^ j := Nat.one_lt_pow hj h1
    omega
  have hd : p ^ (padicValNat p j + 1) ∣ (2 ^ (p - 1)) ^ j - 1 :=
    (padicValNat_dvd_iff_le hne2).mpr (by omega)
  have heq : 2 ^ (p * j) - 2 ^ j = 2 ^ j * ((2 ^ (p - 1)) ^ j - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_mul, ← pow_add]
    congr 2
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [heq]
  exact Dvd.dvd.mul_left hd _

theorem descent (p K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hK : 2 ≤ K)
    (hne : ∑ k ∈ Finset.Icc 1 (p ^ (K - 1)), ((2 : ℚ) ^ k - 2) / k ≠ 0)
    (hv : padicValRat p (∑ k ∈ Finset.Icc 1 (p ^ (K - 1)), ((2 : ℚ) ^ k - 2) / k) ≤ 0) :
    ∑ k ∈ Finset.Icc 1 (p ^ K), ((2 : ℚ) ^ k - 2) / k ≠ 0 ∧
    padicValRat p (∑ k ∈ Finset.Icc 1 (p ^ K), ((2 : ℚ) ^ k - 2) / k) =
      padicValRat p (∑ k ∈ Finset.Icc 1 (p ^ (K - 1)), ((2 : ℚ) ^ k - 2) / k) - 1 := by
  have := Fact.mk hp
  set m := p ^ (K - 1) with hm
  have hpK : p ^ K = p * m := by
    rw [hm, ← pow_succ']; congr 1; omega
  rw [hpK]
  set Sm := ∑ k ∈ Finset.Icc 1 m, ((2 : ℚ) ^ k - 2) / k with hSm
  set Spm := ∑ k ∈ Finset.Icc 1 (p * m), ((2 : ℚ) ^ k - 2) / k with hSpm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set A := ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => ¬ p ∣ k), (p : ℚ) * (((2 : ℚ) ^ k - 2) / k)
  set E := ∑ j ∈ Finset.Icc 1 m, (((2 : ℚ) ^ (p * j) - 2 ^ j) / j)
  have himg : (Finset.Icc 1 m).image (fun j => p * j) =
      (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p j⟩
      exact le_trans h1 (Nat.le_mul_of_pos_left j hp.pos)
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at h1
      · exact h
  have h1 : ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) =
      ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have h2 : ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) =
      Sm + E := by
    rw [hSm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp
    ring
  have h3 : (p : ℚ) * Spm = ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) + A := by
    rw [hSpm, Finset.mul_sum, Finset.sum_filter_add_sum_filter_not]
  have hid : (p : ℚ) * Spm = Sm + (A + E) := by
    rw [h3, h1, h2]; ring
  have hR : A + E = 0 ∨ 1 ≤ padicValRat p (A + E) := by
    have hA : A = 0 ∨ 1 ≤ padicValRat p A := by
      apply ds_sum
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1.1
      have hc : (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) = ((p * (2 ^ k - 2) : ℕ) : ℚ) / k := by
        rw [Nat.cast_mul, Nat.cast_sub h2k]; push_cast; ring
      rw [hc]
      apply ds_gen p _ k hk0
      rw [padicValNat.eq_zero_of_not_dvd hk.2, zero_add, pow_one]
      exact dvd_mul_right p _
    have hE : E = 0 ∨ 1 ≤ padicValRat p E := by
      apply ds_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by omega
      have hle : 2 ^ j ≤ 2 ^ (p * j) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left j hp.pos)
      have hc : (((2 : ℚ) ^ (p * j) - 2 ^ j) / j) = ((2 ^ (p * j) - 2 ^ j : ℕ) : ℚ) / j := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hc]
      exact ds_gen p _ j hj0 (ds_lte p hp2 j hj0)
    rcases hA with hA | hA
    · rw [hA, zero_add]; exact hE
    rcases hE with hE | hE
    · rw [hE, add_zero]; exact Or.inr hA
    by_cases hAE : A + E = 0
    · exact Or.inl hAE
    · exact Or.inr (le_trans (le_min hA hE) (padicValRat.min_le_padicValRat_add hAE))
  have key : (p : ℚ) * Spm ≠ 0 ∧ padicValRat p ((p : ℚ) * Spm) = padicValRat p Sm := by
    rw [hid]
    rcases hR with h0 | h1
    · rw [h0, add_zero]; exact ⟨hne, rfl⟩
    · have hR0 : A + E ≠ 0 := by
        intro h; rw [h, padicValRat.zero] at h1; norm_num at h1
      have hsum : Sm + (A + E) ≠ 0 := by
        intro h
        have : A + E = -Sm := by linarith
        rw [this, padicValRat.neg] at h1; linarith
      exact ⟨hsum, padicValRat.add_eq_of_lt hsum hne hR0 (by linarith)⟩
  have hS0 : Spm ≠ 0 := by
    intro h; apply key.1; rw [h, mul_zero]
  refine ⟨hS0, ?_⟩
  have := key.2
  rw [padicValRat.mul hp0 hS0, padicValRat.self hp.one_lt] at this
  linarith




theorem br_core (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) (S : ℚ) (hne : S ≠ 0)
    (hv : padicValRat q S < e) : ¬ (q : ℤ) ^ e ∣ S.num := by
  have := Fact.mk hq
  intro hd
  have hnum : S.num ≠ 0 := Rat.num_ne_zero.mpr hne
  have h1 : (e : ℕ) ≤ padicValInt q S.num := by
    rcases (padicValInt_dvd_iff e S.num).mp hd with h | h
    · exact absurd h hnum
    · exact h
  have hqn : (q : ℤ) ∣ S.num := (dvd_pow_self (q : ℤ) (by omega)).trans hd
  have hqd : ¬ q ∣ S.den := by
    intro h
    have h2 : q ∣ S.num.natAbs := Int.natCast_dvd.mp hqn
    exact (Nat.Prime.coprime_iff_not_dvd hq).mp (Nat.Coprime.coprime_dvd_left h2 S.reduced) h
  have h0 : padicValNat q S.den = 0 := padicValNat.eq_zero_of_not_dvd hqd
  unfold padicValRat at hv
  rw [h0] at hv
  omega

theorem bridge (q n e : ℕ) (hq : q.Prime) (he : 1 ≤ e)
    (hne : ∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k ≠ 0)
    (hv : padicValRat q (∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k) < e) :
    ¬ (q : ℤ) ^ e ∣ a n := by
  unfold a
  exact br_core q e hq he _ hne hv

theorem br_sum9 : ∑ k ∈ Finset.Icc 1 (9 : ℕ), ((2 : ℚ) ^ k - 2) / k = 517 / 4 := by
  simp [Finset.sum_Icc_succ_top]
  norm_num

theorem base3 :
    ∑ k ∈ Finset.Icc 1 (9 : ℕ), ((2 : ℚ) ^ k - 2) / k ≠ 0 ∧
    padicValRat 3 (∑ k ∈ Finset.Icc 1 (9 : ℕ), ((2 : ℚ) ^ k - 2) / k) = 0 := by
  rw [br_sum9]
  refine ⟨by norm_num, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [padicValRat.div (by norm_num) (by norm_num)]
  have a1 : padicValRat 3 (517 : ℚ) = 0 := by
    rw [show (517 : ℚ) = ((517 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 517 by norm_num)]
  have a2 : padicValRat 3 (4 : ℚ) = 0 := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num)]
  rw [a1, a2]; rfl

theorem mn_iter (p K0 : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hK0 : 1 ≤ K0)
    (hne : ∑ k ∈ Finset.Icc 1 (p ^ K0), ((2 : ℚ) ^ k - 2) / k ≠ 0)
    (hv : padicValRat p (∑ k ∈ Finset.Icc 1 (p ^ K0), ((2 : ℚ) ^ k - 2) / k) ≤ 0) (j : ℕ) :
    ∑ k ∈ Finset.Icc 1 (p ^ (K0 + j)), ((2 : ℚ) ^ k - 2) / k ≠ 0 ∧
    padicValRat p (∑ k ∈ Finset.Icc 1 (p ^ (K0 + j)), ((2 : ℚ) ^ k - 2) / k) =
      padicValRat p (∑ k ∈ Finset.Icc 1 (p ^ K0), ((2 : ℚ) ^ k - 2) / k) - j := by
  induction j with
  | zero => exact ⟨hne, by simp⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hK : 2 ≤ K0 + j + 1 := by omega
    have e1 : K0 + j + 1 - 1 = K0 + j := by omega
    have hv' : padicValRat p (∑ k ∈ Finset.Icc 1 (p ^ (K0 + j + 1 - 1)), ((2 : ℚ) ^ k - 2) / k) ≤ 0 := by
      rw [e1, h2]; omega
    have hne' : ∑ k ∈ Finset.Icc 1 (p ^ (K0 + j + 1 - 1)), ((2 : ℚ) ^ k - 2) / k ≠ 0 := by
      rw [e1]; exact h1
    obtain ⟨d1, d2⟩ := descent p (K0 + j + 1) hp hp2 hK hne' hv'
    rw [e1, h2] at d2
    refine ⟨by rw [show K0 + (j + 1) = K0 + j + 1 by omega]; exact d1, ?_⟩
    rw [show K0 + (j + 1) = K0 + j + 1 by omega, d2]; push_cast; ring

theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p : ℤ)^k ∣ x.num ↔
      (p : ℚ)^e * x = 0 ∨ (e:ℤ)+k ≤ padicValRat p ((p : ℚ)^e*x) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : x.num ≠ 0 := by
    intro he
    apply hx
    simpa [he] using (Rat.num_div_den x).symm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p:ℚ)^e*x ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hx
  rw [or_iff_right hz, padicValRat.mul (pow_ne_zero _ hpq) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat_def p x]
  constructor
  · intro hd
    have hnum := ((padicValInt_dvd_iff (p:=p) k x.num).mp hd).resolve_left hn
    have hn1 : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans hd
    have hden : ¬ p ∣ x.den := by
      intro hq
      have ha : p ∣ x.num.natAbs := by
        obtain ⟨z,he⟩ := hn1
        rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right p _
      exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro h
    exact (padicValInt_dvd_iff (p:=p) k x.num).mpr (Or.inr (by omega))

private theorem subtract_deep {p : ℕ} [Fact p.Prime] {x y : ℚ} (a : ℤ)
    (hx : x=0 ∨ a≤padicValRat p x) (hy : y=0 ∨ a≤padicValRat p y) :
    x-y=0 ∨ a≤padicValRat p (x-y) := by
  rcases hx with rfl|hx
  · simpa [padicValRat.neg] using hy
  rcases hy with rfl|hy
  · simp [hx]
  by_cases z : x+ -y=0
  · left;simpa only [sub_eq_add_neg] using z
  · right
    rw [sub_eq_add_neg]
    apply (le_min hx (by simpa using hy : a≤padicValRat p (-y))).trans
    exact padicValRat.min_le_padicValRat_add z



/-- Scaled values on a prime-power tower stabilize at precision six after the first level. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 5≤p → 1≤e →
  let S := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((2:ℚ)^k-2)/k
  let d := (p:ℚ)^e*S (p^e)-(p:ℚ)*S p
  d=0 ∨ 6≤padicValRat p d

/-- The residual one-index problem: exclude a fifth power from the prime numerator. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5≤p → ¬(p:ℤ)^5 ∣ OMA.S_oeis_a330718.a p

theorem main : H1 → H2 → OMA.R_oeis_a330718_R1.H1 := by
  intro stable prime_test p e hp p2 he
  by_cases p3 : p=3
  · subst p
    have ep : 1≤e*2 := by omega
    obtain ⟨b1,b2⟩ := base3
    obtain ⟨j,rfl⟩ : ∃ j, e=2+j := ⟨e-2,by omega⟩
    obtain ⟨nz,v⟩ := mn_iter 3 2 Nat.prime_three (by decide) (by decide)
      (by norm_num at b1 ⊢; exact b1) (by norm_num at b2 ⊢; rw [b2]) j
    rw [Nat.cast_pow,←pow_mul]
    refine bridge 3 _ _ Nat.prime_three ep nz ?_
    rw [v]; norm_num at b2 ⊢; rw [b2];push_cast;omega
  have p5 : 5≤p := by
    have := hp.two_le
    by_contra! h
    interval_cases p <;> norm_num at *
  let S := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((2:ℚ)^k-2)/k
  have : Fact p.Prime := ⟨hp⟩
  intro passes
  rw [Nat.cast_pow,←pow_mul] at passes
  have high := (scale_test (e:=e) hp (by omega : 0<e*2) (S (p^e))).mp passes
  have first : (p:ℚ)^e*S (p^e)=0 ∨ 6≤padicValRat p ((p:ℚ)^e*S (p^e)) :=
    high.imp_right (fun v => by omega)
  have diff := stable p e hp p5 (by omega)
  have base := subtract_deep 6 first diff
  rw [sub_sub_cancel] at base
  apply prime_test p hp p5
  apply (scale_test (e:=1) hp (by decide : 0<5) (S p)).mpr
  norm_num only [Nat.cast_ofNat,Int.reduceAdd,pow_one]
  exact base

end OMA.R_oeis_a330718_R1_H1_R2
