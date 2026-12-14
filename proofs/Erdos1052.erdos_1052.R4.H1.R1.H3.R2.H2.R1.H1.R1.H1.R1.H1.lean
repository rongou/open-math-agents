import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R1.H3.R2.H2.R1.H1.R1.H1.R1.H1: Zsigmondy via cyclotomic values: for each odd prime p of e there is a prime r whose order of q is 2^(v2(e)+1)*p; r divides q^e+1 and distinct p give distinct r, so the odd primes of e inject into the filtered set
-- Credit: @jacobtop-tcg

open Classical in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1.H1 := by
  have gDvd : ∀ c n d : ℕ, 2 ≤ c → d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs * (c ^ d - 1) ∣ c ^ n - 1 := by
    intro c n d hc hdn hlt hd0
    have h := Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨hdn, hlt⟩)
    have h2 := Polynomial.eval_dvd (x := (c : ℤ)) h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h2
    have hc1 : (1 : ℤ) < (c : ℤ) := by exact_mod_cast (show 1 < c by omega)
    have hpos : 0 ≤ (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := (Polynomial.cyclotomic_pos' n hc1).le
    have h3 : (Polynomial.cyclotomic n ℤ).eval (c : ℤ) * ((c : ℤ) ^ d - 1) ∣ (c : ℤ) ^ n - 1 := by
      rw [mul_comm]; exact h2
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Int.natAbs_of_nonneg hpos, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    exact h3
  have gOrd : ∀ c n p : ℕ, p.Prime → p ∣ ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → ¬ p ∣ n → orderOf (c : ZMod p) = n := by
    intro c n p hp hdvd hpn
    haveI hprime : Fact p.Prime := ⟨hp⟩
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic n (ZMod p)) (c : ZMod p) := by
      have h2 : (c : ZMod p) = Int.castRingHom (ZMod p) (c : ℤ) := by simp
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int n (ZMod p), Polynomial.eval_map, h2,
        Polynomial.eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.mpr hdvd)
    haveI : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) hpn
    exact (Polynomial.isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm
  have gNonprim : ∀ c n p F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → 2 ≤ c → 0 < n → p.Prime → Odd p → p ∣ F → p ∣ n → ¬ p ^ 2 ∣ F ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q < p := by
    intro c n p F hF hc hn hp hpodd hpF hpn
    haveI : Fact p.Prime := ⟨hp⟩
    have hcd : ∀ c n d : ℕ, 2 ≤ c → d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs * (c ^ d - 1) ∣ c ^ n - 1 := gDvd
    have hc1 : (1 : ℤ) < (c : ℤ) := by exact_mod_cast (show 1 < c by omega)
    have hF0 : F ≠ 0 := by
      rw [hF]
      exact Int.natAbs_ne_zero.mpr (Polynomial.cyclotomic_pos' n hc1).ne'
    have hdv : ∀ d : ℕ, d ∣ n → d < n → 0 < d → F * (c ^ d - 1) ∣ c ^ n - 1 := by
      intro d h1 h2 h3; rw [hF]; exact hcd c n d hc h1 h2 h3
    have hn2 : 2 ≤ n := le_trans hp.two_le (Nat.le_of_dvd hn hpn)
    have hF2 : F ∣ c ^ n - 1 := by
      have h := hdv 1 (one_dvd n) (by omega) one_pos
      exact dvd_trans (Dvd.intro _ rfl) h
    have hp2n : p ∣ c ^ n - 1 := dvd_trans hpF hF2
    have h1n : ∀ m : ℕ, 1 ≤ c ^ m := fun m => Nat.one_le_pow _ _ (by omega)
    have hp2 : ¬ p ∣ c := by
      intro h
      have h1 : p ∣ c ^ n := dvd_pow h (by omega)
      have h2 : p ∣ c ^ n - (c ^ n - 1) := by
        first
          | exact Nat.dvd_sub h1 hp2n
          | exact Nat.dvd_sub (Nat.sub_le _ _) h1 hp2n
          | exact (Nat.dvd_sub_iff_right (Nat.sub_le _ _) hp2n).mpr h1
      rw [Nat.sub_sub_self (h1n n)] at h2
      have h3 := Nat.le_of_dvd one_pos h2
      have h4 := hp.two_le
      omega
    have conv : ∀ m : ℕ, p ∣ c ^ m - 1 ↔ (c : ZMod p) ^ m = 1 := by
      intro m
      rw [← CharP.cast_eq_zero_iff (ZMod p) p (c ^ m - 1), Nat.cast_sub (h1n m), sub_eq_zero]
      simp
    have hvF : 1 ≤ padicValNat p F := one_le_padicValNat_of_dvd hF0 hpF
    have K : ∀ q : ℕ, q.Prime → q ∣ n → p ∣ c ^ (n / q) - 1 → padicValNat p F ≤ padicValNat p q := by
      intro q hq hqn hpe
      have he0 : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos
      have helt : n / q < n := Nat.div_lt_self hn hq.one_lt
      have hen : n / q ∣ n := Nat.div_dvd_of_dvd hqn
      have D := hdv (n / q) hen helt he0
      have hx1 : 1 < c ^ (n / q) := Nat.one_lt_pow (by omega) (by omega)
      have hnd : ¬ p ∣ c ^ (n / q) := fun h => hp2 (hp.dvd_of_dvd_pow h)
      have L := padicValNat.pow_sub_pow hpodd hx1 hpe hnd hq.ne_zero
      rw [one_pow, ← pow_mul, Nat.div_mul_cancel hqn] at L
      have hne1 : c ^ (n / q) - 1 ≠ 0 := by omega
      have hne2 : c ^ n - 1 ≠ 0 := by
        have h2 : 1 < c ^ n := Nat.one_lt_pow (by omega) (by omega)
        omega
      have M := padicValNat.mul (p := p) hF0 hne1
      have hle : padicValNat p (F * (c ^ (n / q) - 1)) ≤ padicValNat p (c ^ n - 1) :=
        (padicValNat_dvd_iff_le hne2).mp (dvd_trans pow_padicValNat_dvd D)
      omega
    refine ⟨?_, ?_⟩
    · intro hsq
      have h2 : 2 ≤ padicValNat p F := (padicValNat_dvd_iff_le hF0).mp hsq
      have hpe : p ∣ c ^ (n / p) - 1 := by
        rw [conv]
        have h1 : (c : ZMod p) ^ n = 1 := (conv n).mp hp2n
        have h3 : ((c : ZMod p) ^ (n / p)) ^ p = (c : ZMod p) ^ (n / p) := ZMod.pow_card _
        rw [← h3, ← pow_mul, Nat.div_mul_cancel hpn]
        exact h1
      have h4 := K p hp hpn hpe
      have hself : padicValNat p p = 1 := padicValNat.self hp.one_lt
      omega
    · intro q hq hqn hqp
      have hne : (c : ZMod p) ≠ 0 := by
        intro h0
        have h1 : (c : ZMod p) ^ n = 1 := (conv n).mp hp2n
        rw [h0, zero_pow (by omega)] at h1
        exact zero_ne_one h1
      have hd1 : orderOf (c : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
      have hdn : orderOf (c : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one ((conv n).mp hp2n)
      have hd0 : 0 < orderOf (c : ZMod p) := Nat.pos_of_dvd_of_pos hdn hn
      have hnot : ¬ orderOf (c : ZMod p) ∣ n / q := by
        intro hdiv
        have hpe : p ∣ c ^ (n / q) - 1 := by
          rw [conv]
          obtain ⟨k, hk⟩ := hdiv
          rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        have h1 := K q hq hqn hpe
        have hpq : ¬ p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
        have h0 : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd hpq
        omega
      have hqd : q ∣ orderOf (c : ZMod p) := by
        by_contra hqd
        have hcop : Nat.Coprime (orderOf (c : ZMod p)) q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
        apply hnot
        have h3 : orderOf (c : ZMod p) ∣ n / q * q := by
          rw [Nat.div_mul_cancel hqn]; exact hdn
        exact hcop.dvd_of_dvd_mul_right h3
      have h1 : q ≤ orderOf (c : ZMod p) := Nat.le_of_dvd hd0 hqd
      have h2le := hp.two_le
      have h2 : orderOf (c : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hd1
      omega
  have gCast : ∀ c n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval (c : ℝ) → 2 ≤ c → r < ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := by
    intro c n r h hc
    have hcz := Polynomial.cyclotomic.eval_apply (c : ℤ) n (Int.castRingHom ℝ)
    have hc2 : (((Polynomial.cyclotomic n ℤ).eval (c : ℤ) : ℤ) : ℝ) = (Polynomial.cyclotomic n ℝ).eval (c : ℝ) := by
      first
        | simpa using hcz.symm
        | (rw [eq_intCast, eq_intCast] at hcz; rw [← hcz]; norm_num)
    have hc1 : (1 : ℤ) < (c : ℤ) := by exact_mod_cast (show 1 < c by omega)
    have hpos : 0 ≤ (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := (Polynomial.cyclotomic_pos' n hc1).le
    have h3 : ((((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs : ℕ) : ℤ) = (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := Int.natAbs_of_nonneg hpos
    have h4 : (r : ℤ) < (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := by
      have h5 : ((r : ℤ) : ℝ) < (((Polynomial.cyclotomic n ℤ).eval (c : ℤ) : ℤ) : ℝ) := by
        rw [hc2]; exact_mod_cast h
      exact_mod_cast h5
    have h6 : (r : ℤ) < ((((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs : ℕ) : ℤ) := by
      rw [h3]; exact h4
    exact_mod_cast h6
  have zsE : ∀ c e : ℕ, 3 ≤ c → 2 ≤ e → Even e → ∃ r : ℕ, r.Prime ∧ orderOf (c : ZMod r) = 2 * e := by
    intro c e hc he hev
    have hgd : ∀ c n d : ℕ, 2 ≤ c → d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs * (c ^ d - 1) ∣ c ^ n - 1 := gDvd
    have hgo : ∀ c n p : ℕ, p.Prime → p ∣ ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → ¬ p ∣ n → orderOf (c : ZMod p) = n := gOrd
    have hgn : ∀ c n p F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → 2 ≤ c → 0 < n → p.Prime → Odd p → p ∣ F → p ∣ n → ¬ p ^ 2 ∣ F ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q < p := gNonprim
    have hgc : ∀ c n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval (c : ℝ) → 2 ≤ c → r < ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := gCast
    obtain ⟨F, hF⟩ : ∃ F : ℕ, F = ((Polynomial.cyclotomic (2 * e) ℤ).eval (c : ℤ)).natAbs := ⟨_, rfl⟩
    have hn0 : 0 < 2 * e := by omega
    obtain ⟨f, hf⟩ := hev
    have h4n : 4 ∣ 2 * e := ⟨f, by omega⟩
    have hsize : ∀ s : ℕ, s ≤ 2 ^ Nat.totient (2 * e) → s < F := by
      intro s hs
      rw [hF]
      apply hgc c (2 * e) s _ (by omega)
      have hcr : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (show 1 < c by omega)
      have h := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval (n := 2 * e) (q := (c : ℝ)) (by omega) hcr
      have h2 : (2 : ℝ) ^ Nat.totient (2 * e) ≤ ((c : ℝ) - 1) ^ Nat.totient (2 * e) := by
        apply pow_le_pow_left₀ (by norm_num)
        have h3c : (3 : ℝ) ≤ c := by exact_mod_cast hc
        linarith
      have h3 : (s : ℝ) ≤ 2 ^ Nat.totient (2 * e) := by exact_mod_cast hs
      linarith
    have hF2 : 2 < F := by
      apply hsize
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.totient (2 * e) := Nat.pow_le_pow_right (by norm_num) (Nat.totient_pos.mpr hn0)
    have hdvdF : ∀ d : ℕ, d ∣ 2 * e → d < 2 * e → 0 < d → F * (c ^ d - 1) ∣ c ^ (2 * e) - 1 := by
      intro d h1 h2 h3; rw [hF]; exact hgd c (2 * e) d (by omega) h1 h2 h3
    have h4F : ¬ 4 ∣ F := by
      intro h4
      have h := hdvdF e (Dvd.intro_left 2 rfl) (by omega) (by omega)
      have hce : 1 < c ^ e := Nat.one_lt_pow (by omega) (by omega)
      obtain ⟨x, hx⟩ : ∃ x : ℕ, c ^ e = x + 1 := ⟨c ^ e - 1, by omega⟩
      have e1 : c ^ (2 * e) - 1 = (x + 2) * x := by
        rw [mul_comm 2 e, pow_mul, hx]
        apply Nat.sub_eq_of_eq_add
        ring
      rw [e1, hx, Nat.add_sub_cancel] at h
      have hxpos : 0 < x := by omega
      have h5 : F ∣ x + 2 := Nat.dvd_of_mul_dvd_mul_right hxpos h
      have h6 : 4 ∣ x + 2 := dvd_trans h4 h5
      have e3 : c ^ e = (c ^ f) ^ 2 := by
        rw [hf, ← pow_mul, mul_two]
      obtain ⟨y, hy⟩ : ∃ y : ℕ, y = c ^ f := ⟨_, rfl⟩
      rw [← hy] at e3
      rcases Nat.even_or_odd' y with ⟨k, hk | hk⟩
      · have e4 : y ^ 2 = 4 * (k * k) := by rw [hk]; ring
        omega
      · have e4 : y ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
        omega
    have hex : ∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ¬ p ∣ 2 * e := by
      by_contra hcon
      push_neg at hcon
      have hodd : ∃ P : ℕ, P.Prime ∧ P ∣ F ∧ P ≠ 2 := by
        by_contra hno
        push_neg at hno
        have hFp := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : F ≠ 0) (fun {d} hd hdF => hno d hd hdF)
        obtain ⟨t, ht⟩ : ∃ t : ℕ, t = F.primeFactorsList.length := ⟨_, rfl⟩
        rw [← ht] at hFp
        rcases Nat.lt_or_ge t 2 with h | h
        · have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with h0 | h1
          · rw [h0, pow_zero] at hFp; omega
          · rw [h1, pow_one] at hFp; omega
        · apply h4F
          rw [hFp]
          exact Dvd.dvd.trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (pow_dvd_pow 2 h)
      obtain ⟨P, hP, hPF, hP2⟩ := hodd
      have hPodd : Odd P := hP.eq_two_or_odd'.resolve_left hP2
      have hPn : P ∣ 2 * e := hcon P hP hPF
      obtain ⟨hsq, hbig⟩ := hgn c (2 * e) P F hF (by omega) hn0 hP hPodd hPF hPn
      obtain ⟨G, hG⟩ := hPF
      have hG0 : G ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hG
        omega
      have hGp : ∀ {d : ℕ}, d.Prime → d ∣ G → d = 2 := by
        intro d hd hdG
        by_contra hne
        have hdF : d ∣ F := by
          rw [hG]; exact Dvd.dvd.mul_left hdG P
        have hdn := hcon d hd hdF
        have hdodd : Odd d := hd.eq_two_or_odd'.resolve_left hne
        by_cases hdP : d = P
        · apply hsq
          have hPG : P ∣ G := by
            rw [← hdP]; exact hdG
          rw [hG, pow_two]
          exact Nat.mul_dvd_mul_left P hPG
        · obtain ⟨_, hbig'⟩ := hgn c (2 * e) d F hF (by omega) hn0 hd hdodd hdF hdn
          have h1 := hbig d hd hdn hdP
          have h2 := hbig' P hP hPn (Ne.symm hdP)
          omega
      have hGpow := Nat.eq_prime_pow_of_unique_prime_dvd hG0 hGp
      obtain ⟨t, ht⟩ : ∃ t : ℕ, t = G.primeFactorsList.length := ⟨_, rfl⟩
      rw [← ht] at hGpow
      have hG2 : G ≤ 2 := by
        rcases Nat.lt_or_ge t 2 with h | h
        · have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with h0 | h1
          · rw [h0, pow_zero] at hGpow; omega
          · rw [h1, pow_one] at hGpow; omega
        · exfalso
          apply h4F
          rw [hG, hGpow]
          exact Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (pow_dvd_pow 2 h)) P
      have hFle : F ≤ 2 * P := by
        rw [hG]
        calc P * G ≤ P * 2 := Nat.mul_le_mul_left P hG2
          _ = 2 * P := mul_comm _ _
      have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
      have hcop : Nat.Coprime 4 P := by
        apply Nat.Coprime.symm
        apply (Nat.Prime.coprime_iff_not_dvd hP).mpr
        intro h
        rw [h22] at h
        exact hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 (hP.dvd_of_dvd_pow h))
      have h4P : 4 * P ∣ 2 * e := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h4n hPn
      have h4t : Nat.totient 4 = 2 := by decide
      have hφ : 2 * (P - 1) ≤ Nat.totient (2 * e) := by
        have h := Nat.totient_dvd_of_dvd h4P
        rw [Nat.totient_mul hcop, Nat.totient_prime hP, h4t] at h
        exact Nat.le_of_dvd (Nat.totient_pos.mpr hn0) h
      have hP2le := hP.two_le
      have hbnd : 2 * P ≤ 2 ^ Nat.totient (2 * e) := by
        have h1 : P - 1 < 2 ^ (P - 1) := by
          first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _
        have h2 : 2 ^ (2 * (P - 1)) ≤ 2 ^ Nat.totient (2 * e) := Nat.pow_le_pow_right (by norm_num) hφ
        have h3 : 2 ^ (2 * (P - 1)) = 2 ^ (P - 1) * 2 ^ (P - 1) := by rw [two_mul, pow_add]
        have h4 : 2 ≤ 2 ^ (P - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (P - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h5 : P * 2 ≤ 2 ^ (P - 1) * 2 ^ (P - 1) := Nat.mul_le_mul (by omega) h4
        calc 2 * P = P * 2 := mul_comm _ _
          _ ≤ 2 ^ (P - 1) * 2 ^ (P - 1) := h5
          _ = 2 ^ (2 * (P - 1)) := h3.symm
          _ ≤ 2 ^ Nat.totient (2 * e) := h2
      have h7 := hsize (2 * P) hbnd
      omega
    obtain ⟨p, hp, hpF, hpn⟩ := hex
    have hord := hgo c (2 * e) p hp (by rw [← hF]; exact hpF) hpn
    exact ⟨p, hp, hord⟩
  have gOddF : ∀ c n l : ℕ, 2 ≤ c → l.Prime → l ≠ 2 → l ∣ n → 0 < n → ¬ 2 ∣ ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := by
    intro c n l hc hl hl2 hln hn h2
    have hgd : ∀ c n d : ℕ, 2 ≤ c → d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs * (c ^ d - 1) ∣ c ^ n - 1 := gDvd
    have hd0 : 0 < n / l := Nat.div_pos (Nat.le_of_dvd hn hln) hl.pos
    have hdlt : n / l < n := Nat.div_lt_self hn hl.one_lt
    have hdn : n / l ∣ n := Nat.div_dvd_of_dvd hln
    have D := hgd c n (n / l) hc hdn hdlt hd0
    obtain ⟨F, hF⟩ : ∃ F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := ⟨_, rfl⟩
    rw [← hF] at D h2
    obtain ⟨y, hy⟩ : ∃ y : ℕ, y = c ^ (n / l) := ⟨_, rfl⟩
    have hyn : c ^ n = y ^ l := by
      rw [hy, ← pow_mul, Nat.div_mul_cancel hln]
    rw [hyn, ← hy] at D
    have hy2 : 2 ≤ y := by
      rw [hy]
      calc 2 ≤ c := hc
        _ = c ^ 1 := (pow_one c).symm
        _ ≤ c ^ (n / l) := Nat.pow_le_pow_right (by omega) hd0
    have hy1 : 1 ≤ y ^ l := Nat.one_le_pow _ _ (by omega)
    have hS : (∑ i ∈ Finset.range l, y ^ i) * (y - 1) = y ^ l - 1 := by
      have h1 : 1 ≤ y := by omega
      zify [h1, hy1]
      exact geom_sum_mul (y : ℤ) l
    rw [← hS] at D
    have hFS : F ∣ ∑ i ∈ Finset.range l, y ^ i := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < y - 1) D
    have h2S : 2 ∣ ∑ i ∈ Finset.range l, y ^ i := dvd_trans h2 hFS
    have hlodd : l % 2 = 1 := by
      rcases hl.eq_two_or_odd with h | h
      · exact absurd h hl2
      · exact h
    rcases Nat.even_or_odd y with hev | hod
    · have h3 : 2 ∣ y ^ l - 1 := by
        rw [← hS]; exact Dvd.dvd.mul_right h2S _
      have h4 : 2 ∣ y ^ l := Dvd.dvd.trans hev.two_dvd (dvd_pow_self y hl.ne_zero)
      omega
    · have hmod : (∑ i ∈ Finset.range l, y ^ i) % 2 = 1 := by
        rw [Finset.sum_nat_mod]
        have h6 : ∀ i ∈ Finset.range l, y ^ i % 2 = 1 := by
          intro i _
          exact Nat.odd_iff.mp hod.pow
        rw [Finset.sum_congr rfl h6]
        simp [hlodd]
      omega
  have zsO : ∀ c e : ℕ, 3 ≤ c → 3 ≤ e → Odd e → ∃ r : ℕ, r.Prime ∧ orderOf (c : ZMod r) = 2 * e := by
    intro c e hc he hodd
    have hgo : ∀ c n p : ℕ, p.Prime → p ∣ ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → ¬ p ∣ n → orderOf (c : ZMod p) = n := gOrd
    have hgn : ∀ c n p F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → 2 ≤ c → 0 < n → p.Prime → Odd p → p ∣ F → p ∣ n → ¬ p ^ 2 ∣ F ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q < p := gNonprim
    have hgc : ∀ c n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval (c : ℝ) → 2 ≤ c → r < ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := gCast
    have hgf : ∀ c n l : ℕ, 2 ≤ c → l.Prime → l ≠ 2 → l ∣ n → 0 < n → ¬ 2 ∣ ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := gOddF
    obtain ⟨F, hF⟩ : ∃ F : ℕ, F = ((Polynomial.cyclotomic (2 * e) ℤ).eval (c : ℤ)).natAbs := ⟨_, rfl⟩
    have hn0 : 0 < 2 * e := by omega
    have hsize : ∀ s : ℕ, s ≤ 2 ^ Nat.totient (2 * e) → s < F := by
      intro s hs
      rw [hF]
      apply hgc c (2 * e) s _ (by omega)
      have hcr : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (show 1 < c by omega)
      have h := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval (n := 2 * e) (q := (c : ℝ)) (by omega) hcr
      have h2 : (2 : ℝ) ^ Nat.totient (2 * e) ≤ ((c : ℝ) - 1) ^ Nat.totient (2 * e) := by
        apply pow_le_pow_left₀ (by norm_num)
        have h3c : (3 : ℝ) ≤ c := by exact_mod_cast hc
        linarith
      have h3 : (s : ℝ) ≤ 2 ^ Nat.totient (2 * e) := by exact_mod_cast hs
      linarith
    have hF2 : 2 < F := by
      apply hsize
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.totient (2 * e) := Nat.pow_le_pow_right (by norm_num) (Nat.totient_pos.mpr hn0)
    have hl : (e.minFac).Prime := Nat.minFac_prime (by omega)
    have hle : e.minFac ∣ e := Nat.minFac_dvd e
    have hl2 : e.minFac ≠ 2 := by
      intro h
      rw [h] at hle
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hle)
    have hFodd : ¬ 2 ∣ F := by
      rw [hF]
      exact hgf c (2 * e) e.minFac (by omega) hl hl2 (Dvd.dvd.mul_left hle 2) hn0
    have hex : ∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ¬ p ∣ 2 * e := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨P, hPdef⟩ : ∃ P : ℕ, P = F.minFac := ⟨_, rfl⟩
      have hP : P.Prime := by
        rw [hPdef]; exact Nat.minFac_prime (by omega)
      have hPF : P ∣ F := by
        rw [hPdef]; exact Nat.minFac_dvd F
      have hoddOf : ∀ d : ℕ, d.Prime → d ∣ F → Odd d := by
        intro d hd hdF
        rcases hd.eq_two_or_odd' with h | h
        · exfalso
          rw [h] at hdF
          exact hFodd hdF
        · exact h
      have hPn : P ∣ 2 * e := hcon P hP hPF
      obtain ⟨hsq, hbig⟩ := hgn c (2 * e) P F hF (by omega) hn0 hP (hoddOf P hP hPF) hPF hPn
      have huniq : ∀ {d : ℕ}, d.Prime → d ∣ F → d = P := by
        intro d hd hdF
        by_contra hne
        have hdn := hcon d hd hdF
        obtain ⟨_, hbig'⟩ := hgn c (2 * e) d F hF (by omega) hn0 hd (hoddOf d hd hdF) hdF hdn
        have h1 := hbig d hd hdn hne
        have h2 := hbig' P hP hPn (Ne.symm hne)
        omega
      have hFr := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : F ≠ 0) huniq
      obtain ⟨t, ht⟩ : ∃ t : ℕ, t = F.primeFactorsList.length := ⟨_, rfl⟩
      rw [← ht] at hFr
      have hFeq : F = P := by
        rcases Nat.lt_or_ge t 2 with h | h
        · have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with h0 | h1
          · rw [h0, pow_zero] at hFr; omega
          · rw [h1, pow_one] at hFr; exact hFr
        · exfalso
          apply hsq
          rw [hFr]
          exact pow_dvd_pow P h
      have hφ : P - 1 ≤ Nat.totient (2 * e) := by
        have h := Nat.totient_dvd_of_dvd hPn
        rw [Nat.totient_prime hP] at h
        exact Nat.le_of_dvd (Nat.totient_pos.mpr hn0) h
      have hbnd : P ≤ 2 ^ Nat.totient (2 * e) := by
        have h1 : P - 1 < 2 ^ (P - 1) := by
          first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _
        have h2 : 2 ^ (P - 1) ≤ 2 ^ Nat.totient (2 * e) := Nat.pow_le_pow_right (by norm_num) hφ
        have h3 := hP.two_le
        omega
      have h7 := hsize P hbnd
      omega
    obtain ⟨p, hp, hpF, hpn⟩ := hex
    have hord := hgo c (2 * e) p hp (by rw [← hF]; exact hpF) hpn
    exact ⟨p, hp, hord⟩
  have ordCons : ∀ r e : ℕ, r.Prime → 0 < e → ∀ x : ZMod r, orderOf x = 2 * e → x ^ e = -1 ∧ 2 * e ∣ r - 1 := by
    intro r e hr he x hord
    haveI : Fact r.Prime := ⟨hr⟩
    have h1 : (x ^ e) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm e 2, ← hord]
      exact pow_orderOf_eq_one _
    have h2 : x ^ e ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; omega)
    have h3 : x ^ e = -1 := (sq_eq_one_iff.mp h1).resolve_left h2
    have hne : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), zero_pow (by norm_num)] at h1
      exact zero_ne_one h1
    refine ⟨h3, ?_⟩
    have h5 := ZMod.orderOf_dvd_card_sub_one hne
    rw [hord] at h5
    exact h5
  intro q e hq hq2 he
  have hzE : ∀ c e : ℕ, 3 ≤ c → 2 ≤ e → Even e → ∃ r : ℕ, r.Prime ∧ orderOf (c : ZMod r) = 2 * e := zsE
  have hzO : ∀ c e : ℕ, 3 ≤ c → 3 ≤ e → Odd e → ∃ r : ℕ, r.Prime ∧ orderOf (c : ZMod r) = 2 * e := zsO
  have hoc : ∀ r e : ℕ, r.Prime → 0 < e → ∀ x : ZMod r, orderOf x = 2 * e → x ^ e = -1 ∧ 2 * e ∣ r - 1 := ordCons
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = e.factorization 2 := ⟨_, rfl⟩
  rw [← hj]
  have hjd : 2 ^ j ∣ e := by
    rw [hj]
    first | exact Nat.ordProj_dvd e 2 | exact Nat.ord_proj_dvd e 2
  obtain ⟨u, hu⟩ := hjd
  have hu2 : ¬ 2 ∣ u := by
    intro h
    obtain ⟨v, hv⟩ := h
    have h2 : 2 ^ (j + 1) ∣ e := ⟨v, by rw [hu, hv, pow_succ]; ring⟩
    have h3 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : e ≠ 0)).mp h2
    omega
  have key : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ r : ℕ, r.Prime ∧ orderOf (q : ZMod r) = 2 ^ (j + 1) * p := by
    intro p hp hp2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hE : 2 ^ (j + 1) * p = 2 * (2 ^ j * p) := by
      rw [pow_succ]; ring
    rw [hE]
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, one_mul]
      exact hzO q p hq3 hp3 (hp.eq_two_or_odd'.resolve_left hp2)
    · apply hzE q (2 ^ j * p) hq3
      · have h1 : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hpos
        calc 2 ≤ 2 * 1 := by norm_num
          _ ≤ 2 ^ j * p := Nat.mul_le_mul h1 (by omega)
      · exact Even.mul_right (Nat.even_pow.mpr ⟨even_two, hpos.ne'⟩) p
  choose! f hf using key
  have hsub : (2 * e).primeFactors ⊆ insert 2 (e.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpd, _⟩ := hp
    rw [Finset.mem_insert, Finset.mem_filter, Nat.mem_primeFactors]
    by_cases h2 : p = 2
    · left; exact h2
    · right
      refine ⟨⟨hpp, ?_, by omega⟩, h2⟩
      rcases (Nat.Prime.dvd_mul hpp).1 hpd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 h) h2
      · exact h
  have hcard1 : (2 * e).primeFactors.card ≤ (e.primeFactors.filter (fun p => p ≠ 2)).card + 1 :=
    le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  refine le_trans hcard1 (Nat.add_le_add_right ?_ 1)
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpe, _⟩, hp2⟩ := hp
    obtain ⟨hrp, hord⟩ := hf p hpp hp2
    have hE : 2 ^ (j + 1) * p = 2 * (2 ^ j * p) := by
      rw [pow_succ]; ring
    have hord2 : orderOf (q : ZMod (f p)) = 2 * (2 ^ j * p) := by
      rw [← hE]; exact hord
    have hEpos : 0 < 2 ^ j * p := Nat.mul_pos (by positivity) hpp.pos
    obtain ⟨hneg, _⟩ := hoc (f p) (2 ^ j * p) hrp hEpos (q : ZMod (f p)) hord2
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hrp, ?_, by positivity⟩, p, hpp, hp2, hord⟩
    have h4 : ((q ^ (2 ^ j * p) + 1 : ℕ) : ZMod (f p)) = 0 := by
      push_cast
      rw [hneg]
      ring
    have h5 : f p ∣ q ^ (2 ^ j * p) + 1 := (CharP.cast_eq_zero_iff (ZMod (f p)) (f p) (q ^ (2 ^ j * p) + 1)).mp h4
    have hpu : p ∣ u := by
      rw [hu] at hpe
      rcases (Nat.Prime.dvd_mul hpp).1 hpe with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h)) hp2
      · exact h
    obtain ⟨m, hm⟩ := hpu
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with h | h
      · exfalso
        apply hu2
        rw [hm]
        exact Dvd.dvd.mul_left h.two_dvd p
      · exact h
    have h6 : q ^ (2 ^ j * p) + 1 ∣ (q ^ (2 ^ j * p)) ^ m + 1 ^ m := Odd.nat_add_dvd_pow_add_pow _ _ hmodd
    have hem : 2 ^ j * p * m = e := by
      rw [hu, hm]; ring
    rw [one_pow, ← pow_mul, hem] at h6
    exact dvd_trans h5 h6
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors] at hp1 hp2
    have h1 := (hf p1 hp1.1.1 hp1.2).2
    have h2 := (hf p2 hp2.1.1 hp2.2).2
    rw [← heq] at h2
    have h3 : 2 ^ (j + 1) * p1 = 2 ^ (j + 1) * p2 := h1.symm.trans h2
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h3
