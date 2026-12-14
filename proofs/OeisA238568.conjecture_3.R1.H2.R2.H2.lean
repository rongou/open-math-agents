import OMAReductions.R_OeisA238568_conjecture_3_R1_H2_R2
import Mathlib.Analysis.Complex.ExponentialBounds
set_option maxHeartbeats 1200000 in
section
set_option maxRecDepth 8192 in
section


/-! Bound the von Mangoldt mass by grouping prime squares and higher powers.
The finite part checks dyadic weight bounds on adjacent intervals. The tail
combines a mod-30 count for square roots with Chebyshev's bound for cubes and higher powers. -/

namespace OMA.P_OeisA238568_conjecture_3_R1_H2_R2_H2
open Finset ArithmeticFunction

private noncomputable def mas (n u : ℕ) : ℝ :=
  ∑ m ∈ (Icc (n ^ 2) u).filter (fun m => ¬m.Prime ∧ IsPrimePow m), vonMangoldt m

private theorem mas_eq (n u : ℕ) (hn : 0 < n) (hu : n ^ 2 ≤ u) :
    (Chebyshev.psi u - Chebyshev.theta u) -
      (Chebyshev.psi ((n ^ 2 - 1 : ℕ) : ℝ) - Chebyshev.theta ((n ^ 2 - 1 : ℕ) : ℝ)) = mas n u := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp only [Nat.floor_natCast]
  let A := (Ioc 0 (n ^ 2 - 1)).filter (fun m => ¬Nat.Prime m)
  let B := (Icc (n ^ 2) u).filter (fun m => ¬Nat.Prime m)
  have hpos : 0 < n ^ 2 := pow_pos hn _
  have h : (Ioc 0 u).filter (fun m => ¬Nat.Prime m) = A ∪ B := by
    ext m
    simp only [A, B, mem_union, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨hm0,hmu⟩,hp⟩
      by_cases hmn : m < n ^ 2
      · exact Or.inl ⟨⟨hm0, by omega⟩,hp⟩
      · exact Or.inr ⟨⟨by omega,hmu⟩,hp⟩
    · rintro (⟨⟨hm0,hml⟩,hp⟩ | ⟨⟨hmn,hmu⟩,hp⟩) <;> exact ⟨⟨by omega,by omega⟩,hp⟩
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m ha hb
    simp only [A, B, mem_filter, mem_Ioc, mem_Icc] at ha hb
    omega
  rw [h, sum_union hd]
  change ((∑ m ∈ A, vonMangoldt m) + ∑ m ∈ B, vonMangoldt m) -
    (∑ m ∈ A, vonMangoldt m) = mas n u
  rw [add_sub_cancel_left]
  have hh : B.filter IsPrimePow = (Icc (n ^ 2) u).filter (fun m => ¬m.Prime ∧ IsPrimePow m) := by
    ext m
    simp only [B, mem_filter]
    tauto
  rw [mas, ← hh]
  rw [sum_filter (s := B)]
  apply sum_congr rfl
  intro m _
  by_cases hm : IsPrimePow m <;> simp [hm, vonMangoldt_apply]

private theorem in_power {n u m : ℕ}
    (hm : m ∈ (Icc (n ^ 2) u).filter (fun m => ¬m.Prime ∧ IsPrimePow m)) :
    ∃ k : ℕ, 2 ≤ k ∧ m.minFac.Prime ∧ m.minFac ^ k = m ∧ vonMangoldt m = Real.log m.minFac := by
  obtain ⟨_, hnp, hpp⟩ := mem_filter.mp hm
  obtain ⟨p,k,hp,hk,hm⟩ := (isPrimePow_nat_iff m).1 hpp
  have hk2 : 2 ≤ k := by
    by_contra he
    have hk1 : k = 1 := by omega
    subst k
    simp only [pow_one] at hm
    exact hnp (hm ▸ hp)
  have hmin : m.minFac = p := by
    rw [← hm, Nat.pow_minFac hk.ne', hp.minFac_eq]
  refine ⟨k, hk2, hmin.symm ▸ hp, ?_, ?_⟩
  · rwa [hmin]
  · simp [vonMangoldt_apply, hpp]

private theorem sum_bound_image {α β : Type*} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → β) (g : β → ℝ) (hmap : ∀ a ∈ A, f a ∈ B)
    (hinj : Set.InjOn f (↑A : Set α)) (hnn : ∀ b ∈ B, 0 ≤ g b) :
    ∑ a ∈ A, g (f a) ≤ ∑ b ∈ B, g b := by
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact hmap a ha
  · intro b hb _
    exact hnn b hb

private theorem power_unique {n u p k j : ℕ} (_hn : 0 < n) (hu : u < 2 * n^2)
    (hp : 2 ≤ p) (hk : n ^ 2 ≤ p ^ k) (hj : p ^ j ≤ u) : j ≤ k := by
  by_contra h
  have hjk : k+1 ≤ j := by omega
  have e := Nat.pow_le_pow_right (by omega : 0 < p) hjk
  rw [pow_succ] at e
  have le : 2 * n^2 ≤ p ^ k * p := by nlinarith
  omega

private theorem minFac_injective {n u : ℕ} (hn : 0 < n) (hu : u < 2 * n^2) :
    Set.InjOn Nat.minFac (↑((Icc (n ^ 2) u).filter (fun m => ¬m.Prime ∧ IsPrimePow m)) : Set ℕ) := by
  intro a ha b hb he
  have ha' := (mem_Icc.mp (mem_filter.mp ha).1)
  have hb' := (mem_Icc.mp (mem_filter.mp hb).1)
  obtain ⟨i,_,hp,hi,_⟩ := in_power ha
  obtain ⟨j,_,_,hj,_⟩ := in_power hb
  rw [← he] at hj
  have hji := power_unique hn hu hp.two_le (hi ▸ ha'.1) (hj ▸ hb'.2)
  have hij := power_unique hn hu hp.two_le (hj ▸ hb'.1) (hi ▸ ha'.2)
  rw [le_antisymm hij hji, hj] at hi
  exact hi.symm

private theorem mas_bound {n u : ℕ} (hn : 0 < n) (hu : u < 2 * n^2) (S T : Finset ℕ)
    (hS : ∀ p : ℕ, p.Prime → n^2 ≤ p^2 → p^2 ≤ u → p ∈ S)
    (hT : ∀ p k : ℕ, p.Prime → 3 ≤ k → n^2 ≤ p^k → p^k ≤ u → p ∈ T) :
    mas n u ≤ (∑ p ∈ S, Real.log p) + ∑ p ∈ T, Real.log p := by
  let P := (Icc (n ^ 2) u).filter (fun m => ¬m.Prime ∧ IsPrimePow m)
  let isSq := fun m : ℕ => m.minFac ^ 2 = m
  unfold mas
  change (∑ m ∈ P, vonMangoldt m) ≤ _
  rw [← sum_filter_add_sum_filter_not P isSq (fun m => vonMangoldt m)]
  refine add_le_add ?_ ?_
  · calc
      (∑ m ∈ P.filter isSq, vonMangoldt m) = ∑ m ∈ P.filter isSq, Real.log m.minFac := by
        apply sum_congr rfl
        intro m hm
        exact (in_power (mem_filter.mp hm).1).choose_spec.2.2.2
      _ ≤ ∑ p ∈ S, Real.log p := by
        refine sum_bound_image _ _ Nat.minFac (fun p => Real.log (p : ℝ)) ?_ ?_ ?_
        · intro m hm
          obtain ⟨hmP, he⟩ := mem_filter.mp hm
          obtain ⟨_,_,hp,_,_⟩ := in_power hmP
          obtain ⟨hl,hu'⟩ := mem_Icc.mp (mem_filter.mp hmP).1
          change m.minFac ^ 2 = m at he
          exact hS m.minFac hp (by rwa [he]) (by rwa [he])
        · exact (minFac_injective hn hu).mono (by intro m hm; exact (mem_filter.mp hm).1)
        · exact fun p _ => Real.log_natCast_nonneg p
  · calc
      (∑ m ∈ P.filter (fun m => ¬isSq m), vonMangoldt m) =
          ∑ m ∈ P.filter (fun m => ¬isSq m), Real.log m.minFac := by
        apply sum_congr rfl
        intro m hm
        exact (in_power (mem_filter.mp hm).1).choose_spec.2.2.2
      _ ≤ ∑ p ∈ T, Real.log p := by
        refine sum_bound_image _ _ Nat.minFac (fun p => Real.log (p : ℝ)) ?_ ?_ ?_
        · intro m hm
          obtain ⟨hmP, hne⟩ := mem_filter.mp hm
          obtain ⟨k,hk,hp,he,_⟩ := in_power hmP
          obtain ⟨hl,hu'⟩ := mem_Icc.mp (mem_filter.mp hmP).1
          have hk3 : 3 ≤ k := by
            by_contra hh
            have e : k = 2 := by omega
            subst k
            exact hne he
          exact hT m.minFac k hp hk3 (by rwa [he]) (by rwa [he])
        · exact (minFac_injective hn hu).mono (by intro m hm; exact (mem_filter.mp hm).1)
        · exact fun p _ => Real.log_natCast_nonneg p

private theorem prime_coprime_wheel {p w : ℕ} (hp : p.Prime) (_hw : 0 < w)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ w → q < p) : p.Coprime w := by
  rw [hp.coprime_iff_not_dvd]
  exact fun h => (hsmall p hp h).false

private theorem card_wheel {l u w : ℕ} (hw : 0 < w) :
    #((Icc l u).filter (fun p => p.Coprime w)) ≤
      (u / w + 1 - l / w) * #((range w).filter (fun r => r.Coprime w)) := by
  rw [← Nat.card_Icc, ← card_product]
  apply card_le_card_of_injOn (fun p : ℕ => (p / w, p % w))
  · intro p hp
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp hp
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.div_le_div_right hl, Nat.div_le_div_right hu⟩, mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact mem_range.mpr (Nat.mod_lt p hw)
    · change Nat.gcd p w = 1 at hc
      change Nat.gcd (p % w) w = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hc
  · intro a _ b _ hab
    have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg Prod.snd hab
    change a / w = b / w at h₁
    change a % w = b % w at h₂
    rw [← Nat.mod_add_div a w, h₁, h₂, Nat.mod_add_div]

private theorem log_le_bits {p e : ℕ} (hp : 0 < p) (h : p ≤ 2 ^ e) :
    Real.log p ≤ (e : ℝ) * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)

private theorem small_prime_dvd_210 {p : ℕ} (hp : p.Prime) (hd : p ∣ 210) : p ≤ 7 := by
  have h : p ∣ 2 * (3 * (5 * 7)) := hd
  rcases hp.dvd_mul.mp h with h | h
  · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
  rcases hp.dvd_mul.mp h with h | h
  · exact (Nat.le_of_dvd (by decide : 0 < 3) h).trans (by decide)
  rcases hp.dvd_mul.mp h with h | h
  · exact (Nat.le_of_dvd (by decide : 0 < 5) h).trans (by decide)
  · exact Nat.le_of_dvd (by decide) h

private theorem pi_wheel (x : ℕ) : Nat.primeCounting x ≤ (x / 210 + 1) * 48 + 6 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  let S := (Icc 8 x).filter (fun p => p.Coprime 210)
  have hs : Nat.primesLE x ⊆ S ∪ Icc 2 7 := by
    intro p hp
    obtain ⟨hx,hp'⟩ := Nat.mem_primesLE.mp hp
    by_cases h : 8 ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h,hx⟩,
        prime_coprime_wheel hp' (by decide) (fun q hq hqd => lt_of_le_of_lt (small_prime_dvd_210 hq hqd) h)⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨hp'.two_le, by omega⟩)
  have hcard := card_wheel (l := 8) (u := x) (w := 210) (by decide)
  have hphi : #((range 210).filter (fun p => p.Coprime 210)) = 48 := by decide
  rw [hphi] at hcard
  change #S ≤ (x / 210 + 1 - 0) * 48 at hcard
  have h7 : #(Icc (2 : ℕ) 7) = 6 := by decide
  exact (card_le_card hs).trans (card_union_le S _ |>.trans (by rw [h7]; simpa using Nat.add_le_add_right hcard 6))

private def upper (n : ℕ) : ℕ := n*n + ((n*(n-1))/210+1)*48+6

private theorem upper_mono {l h : ℕ} (hlh : l ≤ h) : upper l ≤ upper h := by
  unfold upper
  gcongr

private theorem upper_real {n : ℕ} : n^2 + Nat.primeCounting (n*(n-1)) ≤ upper n := by
  have h := pi_wheel (n*(n-1))
  unfold upper
  rw [pow_two]
  omega
private theorem log_budget {n : ℕ} (hn : 8192 ≤ n) :
    13 * Real.log 2 ≤ Real.log n ∧ Real.log n ≤ (n : ℝ) / 512 := by
  have hnR : (8192 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.log 8192 = 13 * Real.log 2 := by
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, Real.log_pow]; norm_num
  have hL := Real.log_le_log (by norm_num : (0 : ℝ) < 8192) hnR
  rw [he] at hL
  refine ⟨hL,?_⟩
  have hd : 0 < (n : ℝ) / 8192 := by positivity
  have hur := Real.log_le_sub_one_of_pos hd
  rw [Real.log_div (by positivity) (by norm_num), he] at hur
  have ht := Real.log_two_lt_d9
  linarith

private theorem small_prime_dvd_30 {p : ℕ} (hp : p.Prime) (hd : p ∣ 30) : p ≤ 5 := by
  apply le_of_not_gt
  intro h
  have h' : p ∣ 2 * (3 * 5) := hd
  rcases hp.dvd_mul.mp h' with hd | hd
  · have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  rcases hp.dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  · exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) hd)) h

private theorem two_log (n : ℕ) (hn : 8192 ≤ n) :
    Real.log (2 * (n : ℝ)) ≤ 14 / 13 * Real.log n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.log_mul (by norm_num) hnR.ne']
  linarith [(log_budget hn).1]

private theorem mass_tail (n : ℕ) (hn : 8192 ≤ n) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 := by
  let u := n^2 + Nat.primeCounting (n*(n-1))
  let r := u.sqrt
  have hnn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnn
  have nlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi_bound : Nat.primeCounting (n*(n-1)) ≤ n*(n-1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine (card_le_card (t := Icc 1 (n*(n-1))) ?_).trans ?_
    · intro p hp
      obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨hr.one_le,hl⟩
    · simp [Nat.card_Icc]
  have hu : u < 2*n^2 := by
    unfold u
    have he : n*(n-1)+n = n^2 := by
      rw [← Nat.mul_succ, show (n-1).succ = n by omega, pow_two]
    omega
  have hnr : n ≤ r := Nat.le_sqrt'.2 (by simp [u])
  have hrsq : r^2 ≤ u := Nat.sqrt_le' u
  have hr : r ≤ 2*n := by
    by_contra ht
    have hz : (2*n)^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) _
    nlinarith
  have hpi_mono : Nat.primeCounting (n*(n-1)) ≤ Nat.primeCounting (n^2) := by
    apply Nat.monotone_primeCounting
    rw [pow_two]
    gcongr
    omega
  have hp := Chebyshev.pi_le_log4_mul_div (x := (n : ℝ)^2) (by
    have hl : (8192 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hnR.le] : 1 < (n : ℝ)^2)
  rw [Real.sqrt_sq hnR.le] at hp
  have hf : ⌊(n : ℝ)^2⌋₊ = n^2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hf, show Real.log 4 = 2 * Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num] at hp
  have hpR : (Nat.primeCounting (n*(n-1)) : ℝ) ≤ (Nat.primeCounting (n^2) : ℝ) := by exact_mod_cast hpi_mono
  have hdiff : 2 * (n : ℝ) * ((r : ℝ) - n) ≤ (Nat.primeCounting (n*(n-1)) : ℝ) := by
    have hsq : (r : ℝ)^2 ≤ ((n : ℝ)^2 + (Nat.primeCounting (n*(n-1)) : ℝ)) := by
      exact_mod_cast hrsq
    nlinarith [sq_nonneg ((r : ℝ) - n)]
  have hd : ((r : ℝ) - n) * Real.log n ≤ (n : ℝ) * Real.log 2 + Real.log n / 2 := by
    have hA := (le_div_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mpr
      (show ((r : ℝ) - n) * (2 * (n : ℝ)) ≤ 2 * Real.log 2 * (n : ℝ)^2 / Real.log n + n by
        linarith)
    apply (mul_le_mul_of_nonneg_right hA nlog.le).trans
    apply le_of_eq
    field_simp
  let S := (Icc n r).filter (fun p => p.Coprime 30)
  let T := Nat.primesLE (n/16)
  have hm := mas_bound hnn hu S T
    (fun p hp hl hr' => mem_filter.mpr ⟨mem_Icc.mpr ⟨by
      by_contra! h; exact (not_lt_of_ge hl) ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).2 h), Nat.le_sqrt'.2 hr'⟩,
      prime_coprime_wheel hp (by decide) (fun q hq hqd => lt_of_le_of_lt (small_prime_dvd_30 hq hqd) (by
        have : n ≤ p := by
          by_contra! h; exact (not_lt_of_ge hl) ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).2 h)
        omega))⟩)
    (fun p k hp hk _ hr' => Nat.mem_primesLE.mpr ⟨by
      have hc : p^3 ≤ u := (Nat.pow_le_pow_right hp.pos hk).trans hr'
      have hn3 : 2*n^2 ≤ (n : ℝ)^3/4096 := by
        have e : (8192 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [mul_nonneg (sub_nonneg.mpr e) (sq_nonneg (n : ℝ))]
      have hcR : (p : ℝ)^3 ≤ (u : ℝ) := by exact_mod_cast hc
      have huR : (u : ℝ) < 2*(n : ℝ)^2 := by exact_mod_cast hu
      have hc' : (p : ℝ)^3 ≤ ((n : ℝ)/16)^3 := by nlinarith
      have hp' : (p : ℝ) ≤ (n : ℝ)/16 := by
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1 hc'
      have hp'' : 16*p ≤ n := by exact_mod_cast (show 16*(p : ℝ) ≤ n by linarith)
      omega, hp⟩)
  have hC := card_wheel (l := n) (u := r) (w := 30) (by decide)
  have hphi : #((range 30).filter (fun p => p.Coprime 30)) = 8 := by decide
  rw [hphi] at hC
  change #S ≤ (r/30+1-n/30)*8 at hC
  have hCint : 30 * #S ≤ 8 * (r - n) + 480 := by omega
  have hCR : (#S : ℝ) ≤ (4/15)*((r : ℝ)-n)+16 := by
    have hcast : ((30 * #S : ℕ) : ℝ) ≤ ((8 * (r - n) + 480 : ℕ) : ℝ) := by
      exact_mod_cast hCint
    push_cast [Nat.cast_sub hnr] at hcast
    linarith
  have hS : ∑ p ∈ S, Real.log p ≤ (14/13) * ((4/15)*((n : ℝ)*Real.log 2 + Real.log n/2) + 16 * Real.log n) := by
    have hs : ∑ p ∈ S, Real.log p ≤ (#S : ℝ) * (14/13 * Real.log n) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p hp
      obtain ⟨hl,hu'⟩ := mem_Icc.mp (mem_filter.mp hp).1
      refine (Real.log_le_log (by exact_mod_cast (hnn.trans_le hl)) ?_).trans (two_log n hn)
      exact_mod_cast (hu'.trans hr)
    nlinarith [mul_le_mul_of_nonneg_right hCR nlog.le]
  have hT : ∑ p ∈ T, Real.log p ≤ (n : ℝ) * Real.log 2 / 8 := by
    change ∑ p ∈ Nat.primesLE (n/16), Real.log p ≤ _
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    have ht := Chebyshev.theta_le_log4_mul_x (x := ((n/16 : ℕ) : ℝ)) (by positivity)
    rw [show Real.log 4 = 2 * Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num] at ht
    have hd' : ((n/16 : ℕ) : ℝ) ≤ (n : ℝ)/16 := by
      have : n/16*16 ≤ n := Nat.div_mul_le_self _ _
      have hh : ((n/16 : ℕ) : ℝ)*16 ≤ n := by exact_mod_cast this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hd' hln2.le]
  have hb := (log_budget hn).2
  have hc : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hc hnR.le]
private theorem sum_biUnion_le' {α : Type*} (A : Finset α) (B : α → Finset ℕ) :
    ∑ p ∈ A.biUnion B, Real.log p ≤ ∑ a ∈ A, ∑ p ∈ B a, Real.log p := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have he := sum_union_inter (s₁ := B a) (s₂ := A.biUnion B) (f := fun p : ℕ => Real.log p)
    have hn : 0 ≤ ∑ p ∈ B a ∩ A.biUnion B, Real.log p :=
      sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
    linarith

private theorem at_most_log (S : Finset ℕ) (b : ℕ) (hs : ∀ p ∈ S, 0 < p ∧ p ≤ b) :
    ∑ p ∈ S, Real.log p ≤ (#S * Nat.clog 2 b : ℕ) * Real.log 2 := by
  push_cast
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun p h => log_le_bits (hs p h).1 ((hs p h).2.trans (Nat.le_pow_clog (by decide) b)))

private def sqSet (l h : ℕ) : Finset ℕ := (Icc l (upper h).sqrt).filter fun p => p.Coprime 210
private def weight (v : ℕ × ℕ) : ℕ := (v.2-v.1) * Nat.clog 2 v.2

private theorem interval_valid (n : ℕ) (hn : 0 < n) : n^2 + Nat.primeCounting (n*(n-1)) < 2*n^2 := by
  have hp : Nat.primeCounting (n*(n-1)) ≤ n*(n-1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine (card_le_card (t := Icc 1 (n*(n-1))) ?_).trans ?_
    · intro p hp
      obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨hr.one_le,hl⟩
    · simp [Nat.card_Icc]
  have he : n*(n-1)+n = n^2 := by
    rw [← Nat.mul_succ, show (n-1).succ = n by omega, pow_two]
  omega

private theorem row_sound (l h : ℕ) (v : Fin 24 → ℕ × ℕ) (hl : 101 ≤ l)
    (hc : upper h < 2^27)
    (hv : ∀ i : Fin 24, (v i).1 ^ (i.val+3) < l^2 ∧ upper h < ((v i).2+1) ^ (i.val+3))
    (hb : 2 * (#(sqSet l h) * Nat.clog 2 (upper h).sqrt + ∑ i : Fin 24, weight (v i)) ≤ l)
    (n : ℕ) (hn : l ≤ n) (hnh : n ≤ h) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 := by
  let u := n^2 + Nat.primeCounting (n*(n-1))
  let W := fun i : Fin 24 => Ioc (v i).1 (v i).2
  let T := univ.biUnion W
  have hnn : 0 < n := by omega
  have hu : u ≤ upper h := upper_real.trans (upper_mono hnh)
  have hn' : l ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn _
  have hm := mas_bound hnn (interval_valid n hnn) (sqSet l h) T
    (fun p hp hpl hpu => by
      have hnp : n ≤ p := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 hpl
      have hc : p.Coprime 210 := prime_coprime_wheel hp (by decide) (fun q hq hqd => by
        have := small_prime_dvd_210 hq hqd
        omega)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.trans hnp, Nat.le_sqrt'.2 (hpu.trans hu)⟩, hc⟩)
    (fun p k hp hk hpl hpu => by
      have hk26 : k < 27 := by
        by_contra! h
        have he : 2 ^ 27 ≤ p ^ k := (Nat.pow_le_pow_left hp.two_le _).trans (Nat.pow_le_pow_right hp.pos h)
        exact (not_lt_of_ge he) (hpu.trans_lt (hu.trans_lt hc))
      let i : Fin 24 := ⟨k-3, by omega⟩
      have hie : i.val + 3 = k := by dsimp [i]; omega
      have hi := hv i
      rw [hie] at hi
      apply mem_biUnion.mpr
      refine ⟨i,mem_univ _,mem_Ioc.mpr ⟨?_,?_⟩⟩
      · exact (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).1 (hi.1.trans_le (hn'.trans hpl))
      · have htt := (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).1 (hpu.trans_lt (hu.trans_lt hi.2))
        omega)
  have hs : ∑ p ∈ sqSet l h, Real.log p ≤ (#(sqSet l h) * Nat.clog 2 (upper h).sqrt : ℕ) * Real.log 2 := by
    apply at_most_log
    intro p hp
    obtain ⟨hp',_⟩ := mem_filter.mp hp
    obtain ⟨hla,hha⟩ := mem_Icc.mp hp'
    exact ⟨by omega,hha⟩
  have ht : ∑ p ∈ T, Real.log p ≤ (↑(∑ i : Fin 24, weight (v i))) * Real.log 2 := by
    apply (sum_biUnion_le' univ W).trans
    push_cast
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have he := at_most_log (W i) (v i).2 (fun p hp => by
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
      exact ⟨by omega,hr⟩)
    simpa [W, weight] using he
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc' : (↑(2 * (#(sqSet l h) * Nat.clog 2 (upper h).sqrt + ∑ i : Fin 24, weight (v i))) : ℝ) ≤ n := by
    exact_mod_cast hb.trans hn
  push_cast at hc' hs ht
  nlinarith [mul_le_mul_of_nonneg_right hc' hL]
private theorem row101 (n : ℕ) (hl : 101 ≤ n) (hh : n ≤ 109) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 101 109 ![(21,24), (10,10), (6,6), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row110 (n : ℕ) (hl : 110 ≤ n) (hh : n ≤ 118) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 110 118 ![(22,25), (10,11), (6,7), (4,5), (3,4), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row119 (n : ℕ) (hl : 119 ≤ n) (hh : n ≤ 125) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 119 125 ![(24,26), (10,11), (6,7), (4,5), (3,4), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row126 (n : ℕ) (hl : 126 ≤ n) (hh : n ≤ 133) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 126 133 ![(25,27), (11,12), (6,7), (5,5), (3,4), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row134 (n : ℕ) (hl : 134 ≤ n) (hh : n ≤ 141) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 134 141 ![(26,29), (11,12), (7,7), (5,5), (4,4), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row142 (n : ℕ) (hl : 142 ≤ n) (hh : n ≤ 152) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 142 152 ![(27,30), (11,12), (7,7), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row153 (n : ℕ) (hl : 153 ≤ n) (hh : n ≤ 163) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 153 163 ![(28,31), (12,13), (7,7), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row164 (n : ℕ) (hl : 164 ≤ n) (hh : n ≤ 172) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 164 172 ![(29,33), (12,13), (7,8), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row173 (n : ℕ) (hl : 173 ≤ n) (hh : n ≤ 179) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 173 179 ![(31,34), (13,14), (7,8), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row180 (n : ℕ) (hl : 180 ≤ n) (hh : n ≤ 190) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 180 190 ![(31,35), (13,14), (7,8), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row191 (n : ℕ) (hl : 191 ≤ n) (hh : n ≤ 203) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 191 203 ![(33,36), (13,14), (8,8), (5,6), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row204 (n : ℕ) (hl : 204 ≤ n) (hh : n ≤ 217) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 204 217 ![(34,38), (14,15), (8,8), (5,6), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row218 (n : ℕ) (hl : 218 ≤ n) (hh : n ≤ 228) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 218 228 ![(36,39), (14,15), (8,9), (6,6), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row229 (n : ℕ) (hl : 229 ≤ n) (hh : n ≤ 237) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 229 237 ![(37,41), (15,16), (8,9), (6,6), (4,4), (3,4), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row238 (n : ℕ) (hl : 238 ≤ n) (hh : n ≤ 249) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 238 249 ![(38,42), (15,16), (8,9), (6,6), (4,4), (3,4), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row250 (n : ℕ) (hl : 250 ≤ n) (hh : n ≤ 260) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 250 260 ![(39,43), (15,16), (9,9), (6,6), (4,5), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row261 (n : ℕ) (hl : 261 ≤ n) (hh : n ≤ 280) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 261 280 ![(40,45), (16,17), (9,9), (6,6), (4,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row281 (n : ℕ) (hl : 281 ≤ n) (hh : n ≤ 292) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 281 292 ![(42,47), (16,17), (9,10), (6,6), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row293 (n : ℕ) (hl : 293 ≤ n) (hh : n ≤ 313) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 293 313 ![(44,49), (17,18), (9,10), (6,7), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row314 (n : ℕ) (hl : 314 ≤ n) (hh : n ≤ 336) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 314 336 ![(46,51), (17,19), (9,10), (6,7), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row337 (n : ℕ) (hl : 337 ≤ n) (hh : n ≤ 358) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 337 358 ![(48,53), (18,19), (10,10), (6,7), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row359 (n : ℕ) (hl : 359 ≤ n) (hh : n ≤ 378) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 359 378 ![(50,55), (18,20), (10,11), (7,7), (5,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row379 (n : ℕ) (hl : 379 ≤ n) (hh : n ≤ 399) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 379 399 ![(52,58), (19,21), (10,11), (7,7), (5,5), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row400 (n : ℕ) (hl : 400 ≤ n) (hh : n ≤ 421) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 400 421 ![(54,60), (19,21), (10,11), (7,7), (5,5), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row422 (n : ℕ) (hl : 422 ≤ n) (hh : n ≤ 450) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 422 450 ![(56,62), (20,22), (11,11), (7,7), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row451 (n : ℕ) (hl : 451 ≤ n) (hh : n ≤ 472) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 451 472 ![(58,64), (21,22), (11,12), (7,8), (5,5), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row473 (n : ℕ) (hl : 473 ≤ n) (hh : n ≤ 494) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 473 494 ![(60,66), (21,23), (11,12), (7,8), (5,6), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row495 (n : ℕ) (hl : 495 ≤ n) (hh : n ≤ 520) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 495 520 ![(62,69), (22,24), (11,12), (7,8), (5,6), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row521 (n : ℕ) (hl : 521 ≤ n) (hh : n ≤ 542) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 521 542 ![(64,71), (22,24), (12,12), (8,8), (5,6), (4,4), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row543 (n : ℕ) (hl : 543 ≤ n) (hh : n ≤ 569) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 543 569 ![(66,73), (23,25), (12,13), (8,8), (6,6), (4,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row570 (n : ℕ) (hl : 570 ≤ n) (hh : n ≤ 596) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 570 596 ![(68,75), (23,25), (12,13), (8,8), (6,6), (4,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row597 (n : ℕ) (hl : 597 ≤ n) (hh : n ≤ 623) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 597 623 ![(70,78), (24,26), (12,13), (8,8), (6,6), (4,5), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row624 (n : ℕ) (hl : 624 ≤ n) (hh : n ≤ 659) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 624 659 ![(73,81), (24,27), (13,13), (8,9), (6,6), (4,5), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row660 (n : ℕ) (hl : 660 ≤ n) (hh : n ≤ 694) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 660 694 ![(75,83), (25,27), (13,14), (8,9), (6,6), (5,5), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row695 (n : ℕ) (hl : 695 ≤ n) (hh : n ≤ 732) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 695 732 ![(78,86), (26,28), (13,14), (8,9), (6,6), (5,5), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row733 (n : ℕ) (hl : 733 ≤ n) (hh : n ≤ 773) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 733 773 ![(81,90), (27,29), (13,14), (9,9), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row774 (n : ℕ) (hl : 774 ≤ n) (hh : n ≤ 818) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 774 818 ![(84,93), (27,30), (14,15), (9,9), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row819 (n : ℕ) (hl : 819 ≤ n) (hh : n ≤ 867) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 819 867 ![(87,97), (28,30), (14,15), (9,9), (6,7), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row868 (n : ℕ) (hl : 868 ≤ n) (hh : n ≤ 915) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 868 915 ![(90,100), (29,31), (14,15), (9,10), (6,7), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row916 (n : ℕ) (hl : 916 ≤ n) (hh : n ≤ 962) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 916 962 ![(94,104), (30,32), (15,16), (9,10), (7,7), (5,5), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row963 (n : ℕ) (hl : 963 ≤ n) (hh : n ≤ 1007) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 963 1007 ![(97,107), (31,33), (15,16), (9,10), (7,7), (5,5), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1008 (n : ℕ) (hl : 1008 ≤ n) (hh : n ≤ 1055) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1008 1055 ![(100,110), (31,34), (15,16), (10,10), (7,7), (5,5), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1056 (n : ℕ) (hl : 1056 ≤ n) (hh : n ≤ 1105) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1056 1105 ![(103,114), (32,34), (16,17), (10,10), (7,7), (5,5), (4,4), (4,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1106 (n : ℕ) (hl : 1106 ≤ n) (hh : n ≤ 1157) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1106 1157 ![(106,118), (33,35), (16,17), (10,10), (7,7), (5,5), (4,4), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1158 (n : ℕ) (hl : 1158 ≤ n) (hh : n ≤ 1215) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1158 1215 ![(110,121), (34,36), (16,17), (10,11), (7,7), (5,6), (4,4), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1216 (n : ℕ) (hl : 1216 ≤ n) (hh : n ≤ 1271) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1216 1271 ![(113,125), (34,37), (17,18), (10,11), (7,7), (5,6), (4,5), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1272 (n : ℕ) (hl : 1272 ≤ n) (hh : n ≤ 1325) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1272 1325 ![(117,129), (35,38), (17,18), (10,11), (7,8), (5,6), (4,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1326 (n : ℕ) (hl : 1326 ≤ n) (hh : n ≤ 1383) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1326 1383 ![(120,132), (36,39), (17,18), (10,11), (7,8), (6,6), (4,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1384 (n : ℕ) (hl : 1384 ≤ n) (hh : n ≤ 1449) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1384 1449 ![(124,137), (37,40), (18,19), (11,11), (7,8), (6,6), (4,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1450 (n : ℕ) (hl : 1450 ≤ n) (hh : n ≤ 1525) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1450 1525 ![(128,141), (38,41), (18,19), (11,11), (8,8), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1526 (n : ℕ) (hl : 1526 ≤ n) (hh : n ≤ 1603) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1526 1603 ![(132,146), (39,42), (18,19), (11,12), (8,8), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1604 (n : ℕ) (hl : 1604 ≤ n) (hh : n ≤ 1684) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1604 1684 ![(137,151), (40,43), (19,20), (11,12), (8,8), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1685 (n : ℕ) (hl : 1685 ≤ n) (hh : n ≤ 1769) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1685 1769 ![(141,156), (41,44), (19,20), (11,12), (8,8), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1770 (n : ℕ) (hl : 1770 ≤ n) (hh : n ≤ 1848) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1770 1848 ![(146,161), (42,45), (19,21), (12,12), (8,8), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1849 (n : ℕ) (hl : 1849 ≤ n) (hh : n ≤ 1920) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1849 1920 ![(150,165), (42,46), (20,21), (12,12), (8,8), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1921 (n : ℕ) (hl : 1921 ≤ n) (hh : n ≤ 1993) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1921 1993 ![(154,169), (43,46), (20,21), (12,13), (8,9), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row1994 (n : ℕ) (hl : 1994 ≤ n) (hh : n ≤ 2072) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 1994 2072 ![(158,174), (44,47), (20,22), (12,13), (8,9), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2073 (n : ℕ) (hl : 2073 ≤ n) (hh : n ≤ 2155) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2073 2155 ![(162,178), (45,48), (21,22), (12,13), (8,9), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2156 (n : ℕ) (hl : 2156 ≤ n) (hh : n ≤ 2245) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2156 2245 ![(166,183), (46,49), (21,22), (12,13), (8,9), (6,7), (5,5), (4,4), (4,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2246 (n : ℕ) (hl : 2246 ≤ n) (hh : n ≤ 2337) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2246 2337 ![(171,188), (47,50), (21,23), (13,13), (9,9), (6,7), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2338 (n : ℕ) (hl : 2338 ≤ n) (hh : n ≤ 2436) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2338 2436 ![(176,193), (48,51), (22,23), (13,13), (9,9), (6,7), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2437 (n : ℕ) (hl : 2437 ≤ n) (hh : n ≤ 2534) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2437 2534 ![(181,199), (49,52), (22,23), (13,14), (9,9), (7,7), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2535 (n : ℕ) (hl : 2535 ≤ n) (hh : n ≤ 2637) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2535 2637 ![(185,204), (50,54), (22,24), (13,14), (9,9), (7,7), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2638 (n : ℕ) (hl : 2638 ≤ n) (hh : n ≤ 2749) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2638 2749 ![(190,210), (51,55), (23,24), (13,14), (9,9), (7,7), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2750 (n : ℕ) (hl : 2750 ≤ n) (hh : n ≤ 2868) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2750 2868 ![(196,216), (52,56), (23,25), (14,14), (9,10), (7,7), (5,6), (4,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2869 (n : ℕ) (hl : 2869 ≤ n) (hh : n ≤ 2992) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2869 2992 ![(201,222), (53,57), (24,25), (14,14), (9,10), (7,7), (5,6), (4,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row2993 (n : ℕ) (hl : 2993 ≤ n) (hh : n ≤ 3122) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 2993 3122 ![(207,228), (54,58), (24,26), (14,15), (9,10), (7,7), (5,6), (4,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row3123 (n : ℕ) (hl : 3123 ≤ n) (hh : n ≤ 3254) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 3123 3254 ![(213,235), (55,60), (24,26), (14,15), (9,10), (7,7), (5,6), (4,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row3255 (n : ℕ) (hl : 3255 ≤ n) (hh : n ≤ 3398) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 3255 3398 ![(219,242), (57,61), (25,26), (14,15), (10,10), (7,7), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row3399 (n : ℕ) (hl : 3399 ≤ n) (hh : n ≤ 3557) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 3399 3557 ![(226,249), (58,62), (25,27), (15,15), (10,10), (7,7), (6,6), (5,5), (4,4), (3,3), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row3558 (n : ℕ) (hl : 3558 ≤ n) (hh : n ≤ 3696) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 3558 3696 ![(233,256), (59,64), (26,27), (15,16), (10,10), (7,8), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row3697 (n : ℕ) (hl : 3697 ≤ n) (hh : n ≤ 3815) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 3697 3815 ![(239,261), (60,65), (26,28), (15,16), (10,10), (7,8), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row3816 (n : ℕ) (hl : 3816 ≤ n) (hh : n ≤ 3945) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 3816 3945 ![(244,267), (61,66), (27,28), (15,16), (10,10), (7,8), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row3946 (n : ℕ) (hl : 3946 ≤ n) (hh : n ≤ 4075) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 3946 4075 ![(249,273), (62,67), (27,28), (15,16), (10,11), (7,8), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row4076 (n : ℕ) (hl : 4076 ≤ n) (hh : n ≤ 4210) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 4076 4210 ![(255,279), (63,68), (27,29), (15,16), (10,11), (7,8), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row4211 (n : ℕ) (hl : 4211 ≤ n) (hh : n ≤ 4347) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 4211 4347 ![(260,285), (64,69), (28,29), (16,16), (10,11), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row4348 (n : ℕ) (hl : 4348 ≤ n) (hh : n ≤ 4493) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 4348 4493 ![(266,291), (65,70), (28,30), (16,17), (10,11), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row4494 (n : ℕ) (hl : 4494 ≤ n) (hh : n ≤ 4656) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 4494 4656 ![(272,298), (67,71), (28,30), (16,17), (11,11), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row4657 (n : ℕ) (hl : 4657 ≤ n) (hh : n ≤ 4816) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 4657 4816 ![(278,305), (68,73), (29,30), (16,17), (11,11), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row4817 (n : ℕ) (hl : 4817 ≤ n) (hh : n ≤ 4986) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 4817 4986 ![(285,312), (69,74), (29,31), (16,17), (11,11), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row4987 (n : ℕ) (hl : 4987 ≤ n) (hh : n ≤ 5163) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 4987 5163 ![(291,319), (70,75), (30,31), (17,17), (11,11), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row5164 (n : ℕ) (hl : 5164 ≤ n) (hh : n ≤ 5343) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 5164 5343 ![(298,327), (71,76), (30,32), (17,18), (11,11), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row5344 (n : ℕ) (hl : 5344 ≤ n) (hh : n ≤ 5531) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 5344 5531 ![(305,334), (73,78), (30,32), (17,18), (11,12), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row5532 (n : ℕ) (hl : 5532 ≤ n) (hh : n ≤ 5731) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 5532 5731 ![(312,342), (74,79), (31,33), (17,18), (11,12), (8,8), (6,6), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row5732 (n : ℕ) (hl : 5732 ≤ n) (hh : n ≤ 5937) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 5732 5937 ![(320,351), (75,81), (31,33), (17,18), (11,12), (8,9), (6,7), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row5938 (n : ℕ) (hl : 5938 ≤ n) (hh : n ≤ 6153) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 5938 6153 ![(327,359), (77,82), (32,34), (18,18), (11,12), (8,9), (6,7), (5,5), (4,4), (4,4), (3,3), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row6154 (n : ℕ) (hl : 6154 ≤ n) (hh : n ≤ 6377) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 6154 6377 ![(335,368), (78,84), (32,34), (18,19), (12,12), (8,9), (6,7), (5,5), (4,5), (4,4), (3,3), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row6378 (n : ℕ) (hl : 6378 ≤ n) (hh : n ≤ 6610) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 6378 6610 ![(343,377), (79,85), (33,35), (18,19), (12,12), (8,9), (7,7), (5,5), (4,5), (4,4), (3,3), (3,3), (3,3), (2,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row6611 (n : ℕ) (hl : 6611 ≤ n) (hh : n ≤ 6848) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 6611 6848 ![(352,386), (81,87), (33,35), (18,19), (12,12), (9,9), (7,7), (5,5), (4,5), (4,4), (3,3), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row6849 (n : ℕ) (hl : 6849 ≤ n) (hh : n ≤ 7103) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 6849 7103 ![(360,395), (82,88), (34,36), (18,19), (12,12), (9,9), (7,7), (5,6), (4,5), (4,4), (3,3), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row7104 (n : ℕ) (hl : 7104 ≤ n) (hh : n ≤ 7371) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 7104 7371 ![(369,405), (84,90), (34,36), (19,20), (12,13), (9,9), (7,7), (5,6), (5,5), (4,4), (3,3), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,1)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row7372 (n : ℕ) (hl : 7372 ≤ n) (hh : n ≤ 7579) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 7372 7579 ![(378,413), (85,91), (35,37), (19,20), (12,13), (9,9), (7,7), (5,6), (5,5), (4,4), (3,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row7580 (n : ℕ) (hl : 7580 ≤ n) (hh : n ≤ 7801) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 7580 7801 ![(385,421), (87,92), (35,37), (19,20), (12,13), (9,9), (7,7), (5,6), (5,5), (4,4), (3,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row7802 (n : ℕ) (hl : 7802 ≤ n) (hh : n ≤ 8030) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 7802 8030 ![(393,429), (88,94), (36,37), (19,20), (12,13), (9,9), (7,7), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem row8031 (n : ℕ) (hl : 8031 ≤ n) (hh : n ≤ 8191) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 :=
  row_sound 8031 8191 ![(401,435), (89,95), (36,38), (20,20), (13,13), (9,9), (7,7), (6,6), (5,5), (4,4), (3,4), (3,3), (3,3), (3,3), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (1,2)]
    (by decide) (by decide) (by decide) (by decide +kernel) n hl hh

private theorem bounded_mass (n : ℕ) (hl : 101 ≤ n) (hu : n < 8192) :
    mas n (n^2 + Nat.primeCounting (n*(n-1))) ≤ n * Real.log 2 / 2 := by
  by_cases h1325 : n ≤ 1325
  · skip
    by_cases h399 : n ≤ 399
    · skip
      by_cases h203 : n ≤ 203
      · skip
        by_cases h141 : n ≤ 141
        · skip
          by_cases h118 : n ≤ 118
          · skip
            by_cases h109 : n ≤ 109
            · skip
              exact row101 n (by omega) (by omega)
            · skip
              exact row110 n (by omega) (by omega)
          · skip
            by_cases h125 : n ≤ 125
            · skip
              exact row119 n (by omega) (by omega)
            · skip
              by_cases h133 : n ≤ 133
              · skip
                exact row126 n (by omega) (by omega)
              · skip
                exact row134 n (by omega) (by omega)
        · skip
          by_cases h172 : n ≤ 172
          · skip
            by_cases h152 : n ≤ 152
            · skip
              exact row142 n (by omega) (by omega)
            · skip
              by_cases h163 : n ≤ 163
              · skip
                exact row153 n (by omega) (by omega)
              · skip
                exact row164 n (by omega) (by omega)
          · skip
            by_cases h179 : n ≤ 179
            · skip
              exact row173 n (by omega) (by omega)
            · skip
              by_cases h190 : n ≤ 190
              · skip
                exact row180 n (by omega) (by omega)
              · skip
                exact row191 n (by omega) (by omega)
      · skip
        by_cases h280 : n ≤ 280
        · skip
          by_cases h237 : n ≤ 237
          · skip
            by_cases h217 : n ≤ 217
            · skip
              exact row204 n (by omega) (by omega)
            · skip
              by_cases h228 : n ≤ 228
              · skip
                exact row218 n (by omega) (by omega)
              · skip
                exact row229 n (by omega) (by omega)
          · skip
            by_cases h249 : n ≤ 249
            · skip
              exact row238 n (by omega) (by omega)
            · skip
              by_cases h260 : n ≤ 260
              · skip
                exact row250 n (by omega) (by omega)
              · skip
                exact row261 n (by omega) (by omega)
        · skip
          by_cases h336 : n ≤ 336
          · skip
            by_cases h292 : n ≤ 292
            · skip
              exact row281 n (by omega) (by omega)
            · skip
              by_cases h313 : n ≤ 313
              · skip
                exact row293 n (by omega) (by omega)
              · skip
                exact row314 n (by omega) (by omega)
          · skip
            by_cases h358 : n ≤ 358
            · skip
              exact row337 n (by omega) (by omega)
            · skip
              by_cases h378 : n ≤ 378
              · skip
                exact row359 n (by omega) (by omega)
              · skip
                exact row379 n (by omega) (by omega)
    · skip
      by_cases h732 : n ≤ 732
      · skip
        by_cases h542 : n ≤ 542
        · skip
          by_cases h472 : n ≤ 472
          · skip
            by_cases h421 : n ≤ 421
            · skip
              exact row400 n (by omega) (by omega)
            · skip
              by_cases h450 : n ≤ 450
              · skip
                exact row422 n (by omega) (by omega)
              · skip
                exact row451 n (by omega) (by omega)
          · skip
            by_cases h494 : n ≤ 494
            · skip
              exact row473 n (by omega) (by omega)
            · skip
              by_cases h520 : n ≤ 520
              · skip
                exact row495 n (by omega) (by omega)
              · skip
                exact row521 n (by omega) (by omega)
        · skip
          by_cases h623 : n ≤ 623
          · skip
            by_cases h569 : n ≤ 569
            · skip
              exact row543 n (by omega) (by omega)
            · skip
              by_cases h596 : n ≤ 596
              · skip
                exact row570 n (by omega) (by omega)
              · skip
                exact row597 n (by omega) (by omega)
          · skip
            by_cases h659 : n ≤ 659
            · skip
              exact row624 n (by omega) (by omega)
            · skip
              by_cases h694 : n ≤ 694
              · skip
                exact row660 n (by omega) (by omega)
              · skip
                exact row695 n (by omega) (by omega)
      · skip
        by_cases h1007 : n ≤ 1007
        · skip
          by_cases h867 : n ≤ 867
          · skip
            by_cases h773 : n ≤ 773
            · skip
              exact row733 n (by omega) (by omega)
            · skip
              by_cases h818 : n ≤ 818
              · skip
                exact row774 n (by omega) (by omega)
              · skip
                exact row819 n (by omega) (by omega)
          · skip
            by_cases h915 : n ≤ 915
            · skip
              exact row868 n (by omega) (by omega)
            · skip
              by_cases h962 : n ≤ 962
              · skip
                exact row916 n (by omega) (by omega)
              · skip
                exact row963 n (by omega) (by omega)
        · skip
          by_cases h1157 : n ≤ 1157
          · skip
            by_cases h1055 : n ≤ 1055
            · skip
              exact row1008 n (by omega) (by omega)
            · skip
              by_cases h1105 : n ≤ 1105
              · skip
                exact row1056 n (by omega) (by omega)
              · skip
                exact row1106 n (by omega) (by omega)
          · skip
            by_cases h1215 : n ≤ 1215
            · skip
              exact row1158 n (by omega) (by omega)
            · skip
              by_cases h1271 : n ≤ 1271
              · skip
                exact row1216 n (by omega) (by omega)
              · skip
                exact row1272 n (by omega) (by omega)
  · skip
    by_cases h3696 : n ≤ 3696
    · skip
      by_cases h2245 : n ≤ 2245
      · skip
        by_cases h1769 : n ≤ 1769
        · skip
          by_cases h1525 : n ≤ 1525
          · skip
            by_cases h1383 : n ≤ 1383
            · skip
              exact row1326 n (by omega) (by omega)
            · skip
              by_cases h1449 : n ≤ 1449
              · skip
                exact row1384 n (by omega) (by omega)
              · skip
                exact row1450 n (by omega) (by omega)
          · skip
            by_cases h1603 : n ≤ 1603
            · skip
              exact row1526 n (by omega) (by omega)
            · skip
              by_cases h1684 : n ≤ 1684
              · skip
                exact row1604 n (by omega) (by omega)
              · skip
                exact row1685 n (by omega) (by omega)
        · skip
          by_cases h1993 : n ≤ 1993
          · skip
            by_cases h1848 : n ≤ 1848
            · skip
              exact row1770 n (by omega) (by omega)
            · skip
              by_cases h1920 : n ≤ 1920
              · skip
                exact row1849 n (by omega) (by omega)
              · skip
                exact row1921 n (by omega) (by omega)
          · skip
            by_cases h2072 : n ≤ 2072
            · skip
              exact row1994 n (by omega) (by omega)
            · skip
              by_cases h2155 : n ≤ 2155
              · skip
                exact row2073 n (by omega) (by omega)
              · skip
                exact row2156 n (by omega) (by omega)
      · skip
        by_cases h2868 : n ≤ 2868
        · skip
          by_cases h2534 : n ≤ 2534
          · skip
            by_cases h2337 : n ≤ 2337
            · skip
              exact row2246 n (by omega) (by omega)
            · skip
              by_cases h2436 : n ≤ 2436
              · skip
                exact row2338 n (by omega) (by omega)
              · skip
                exact row2437 n (by omega) (by omega)
          · skip
            by_cases h2637 : n ≤ 2637
            · skip
              exact row2535 n (by omega) (by omega)
            · skip
              by_cases h2749 : n ≤ 2749
              · skip
                exact row2638 n (by omega) (by omega)
              · skip
                exact row2750 n (by omega) (by omega)
        · skip
          by_cases h3254 : n ≤ 3254
          · skip
            by_cases h2992 : n ≤ 2992
            · skip
              exact row2869 n (by omega) (by omega)
            · skip
              by_cases h3122 : n ≤ 3122
              · skip
                exact row2993 n (by omega) (by omega)
              · skip
                exact row3123 n (by omega) (by omega)
          · skip
            by_cases h3398 : n ≤ 3398
            · skip
              exact row3255 n (by omega) (by omega)
            · skip
              by_cases h3557 : n ≤ 3557
              · skip
                exact row3399 n (by omega) (by omega)
              · skip
                exact row3558 n (by omega) (by omega)
    · skip
      by_cases h5531 : n ≤ 5531
      · skip
        by_cases h4493 : n ≤ 4493
        · skip
          by_cases h4075 : n ≤ 4075
          · skip
            by_cases h3815 : n ≤ 3815
            · skip
              exact row3697 n (by omega) (by omega)
            · skip
              by_cases h3945 : n ≤ 3945
              · skip
                exact row3816 n (by omega) (by omega)
              · skip
                exact row3946 n (by omega) (by omega)
          · skip
            by_cases h4210 : n ≤ 4210
            · skip
              exact row4076 n (by omega) (by omega)
            · skip
              by_cases h4347 : n ≤ 4347
              · skip
                exact row4211 n (by omega) (by omega)
              · skip
                exact row4348 n (by omega) (by omega)
        · skip
          by_cases h4986 : n ≤ 4986
          · skip
            by_cases h4656 : n ≤ 4656
            · skip
              exact row4494 n (by omega) (by omega)
            · skip
              by_cases h4816 : n ≤ 4816
              · skip
                exact row4657 n (by omega) (by omega)
              · skip
                exact row4817 n (by omega) (by omega)
          · skip
            by_cases h5163 : n ≤ 5163
            · skip
              exact row4987 n (by omega) (by omega)
            · skip
              by_cases h5343 : n ≤ 5343
              · skip
                exact row5164 n (by omega) (by omega)
              · skip
                exact row5344 n (by omega) (by omega)
      · skip
        by_cases h6848 : n ≤ 6848
        · skip
          by_cases h6153 : n ≤ 6153
          · skip
            by_cases h5731 : n ≤ 5731
            · skip
              exact row5532 n (by omega) (by omega)
            · skip
              by_cases h5937 : n ≤ 5937
              · skip
                exact row5732 n (by omega) (by omega)
              · skip
                exact row5938 n (by omega) (by omega)
          · skip
            by_cases h6377 : n ≤ 6377
            · skip
              exact row6154 n (by omega) (by omega)
            · skip
              by_cases h6610 : n ≤ 6610
              · skip
                exact row6378 n (by omega) (by omega)
              · skip
                exact row6611 n (by omega) (by omega)
        · skip
          by_cases h7579 : n ≤ 7579
          · skip
            by_cases h7103 : n ≤ 7103
            · skip
              exact row6849 n (by omega) (by omega)
            · skip
              by_cases h7371 : n ≤ 7371
              · skip
                exact row7104 n (by omega) (by omega)
              · skip
                exact row7372 n (by omega) (by omega)
          · skip
            by_cases h7801 : n ≤ 7801
            · skip
              exact row7580 n (by omega) (by omega)
            · skip
              by_cases h8030 : n ≤ 8030
              · skip
                exact row7802 n (by omega) (by omega)
              · skip
                exact row8031 n (by omega) (by omega)

end OMA.P_OeisA238568_conjecture_3_R1_H2_R2_H2

open OMA.P_OeisA238568_conjecture_3_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R1_H2_R2.H2 := by
  intro n hn
  dsimp only
  rw [mas_eq n _ (by omega) (by omega)]
  by_cases h : n < 8192
  · exact bounded_mass n (by omega) h
  · exact mass_tail n (by omega)

end
end
