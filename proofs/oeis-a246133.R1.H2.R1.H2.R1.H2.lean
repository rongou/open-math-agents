import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1

/-!
# Zhao's supercongruence for central binomial coefficients modulo p^5

Step oeis-a246133.R1.H2.R1.H2.R1.H2.

For any prime `p ≥ 7` and `m : ℕ`:
`C(2pm, pm) ≡ C(2m, m) * (1 + 2 * m^3 * p * H_{p-1})` modulo `p^5`,
where `H_{p-1} = ∑_{k=1}^{p-1} k⁻¹` in `ZMod (p^5)`.
-/

namespace OMA.ZhaoModP5

open Finset

/-- First-order product expansion when `ε ^ 2 = 0`. -/
lemma ο {R ι : Type*} [CommRing R] (ε : R) (h : ε ^ 2 = 0)
    (s : Finset ι) (b : ι → R) :
    ∏ k ∈ s, (1 + ε * b k) = 1 + ε * ∑ k ∈ s, b k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (b a * ∑ k ∈ s, b k) * h

/-- Second-order product expansion when `ε ^ 3 = 0`, scaled by `2`. -/
lemma ν {R ι : Type*} [CommRing R] (ε : R) (h : ε ^ 3 = 0)
    (s : Finset ι) (b : ι → R) :
    2 * ∏ k ∈ s, (1 - ε * b k) =
      2 - 2 * ε * ∑ k ∈ s, b k + ε ^ 2 * ((∑ k ∈ s, b k) ^ 2 - ∑ k ∈ s, (b k) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have e : 2 * ((1 - ε * b a) * ∏ k ∈ s, (1 - ε * b k)) =
        (1 - ε * b a) * (2 * ∏ k ∈ s, (1 - ε * b k)) := by ring
    rw [e, ih]
    linear_combination -(b a * ((∑ k ∈ s, b k) ^ 2 - ∑ k ∈ s, b k ^ 2)) * h

lemma α (p : ℕ) (hp : p.Prime) (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹ = 1 := by
  have hk_lt : k < p ^ 5 := lt_of_lt_of_le hkp (Nat.le_self_pow (by norm_num) p)
  have hval : (k : ZMod (p ^ 5)).val = k := ZMod.val_natCast_of_lt hk_lt
  have hcop : Nat.Coprime k (p ^ 5) :=
    Nat.Coprime.pow_right 5 ((Nat.coprime_of_lt_prime (by omega) hkp hp).symm)
  have h := ZMod.mul_inv_eq_gcd (k : ZMod (p ^ 5))
  rw [hval, hcop] at h
  simpa using h

lemma θ (p : ℕ) (hp : p.Prime) (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) :
    ((p - k : ℕ) : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ = 1 :=
  α p hp (p - k) (by omega) (by omega)

lemma ξ (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5))
    (hx : ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 5)) ^ 4 * x = 0 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  have hx' : ((x.val : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast] at h1
    exact h1.trans hx
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx'
  have hxval : x = ((p * q : ℕ) : ZMod (p ^ 5)) := by
    rw [← hq]
    exact (ZMod.natCast_zmod_val x).symm
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    have := ZMod.natCast_self (p ^ 5)
    push_cast at this
    exact this
  rw [hxval]
  push_cast
  linear_combination (q : ZMod (p ^ 5)) * hp5

/-- Sums of `k^(-e)` for `0 < e < p - 1` vanish modulo `p`, so `p^4` kills them in `ZMod (p^5)`. -/
lemma β (p : ℕ) (hp : p.Prime) (e : ℕ) (he0 : 0 < e) (he : e < p - 1) :
    (p : ZMod (p ^ 5)) ^ 4 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ e = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ξ p hp _ ?_
  rw [map_sum]
  have hterm : ∀ k ∈ Ico 1 p,
      ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p) (((k : ZMod (p ^ 5))⁻¹) ^ e) =
        (k : ZMod p) ^ (p - 1 - e) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.1 hk
    have hinv := congrArg (ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p))
      (α p hp k hk1 hkp)
    rw [map_mul, map_natCast, map_one] at hinv
    have hk0 : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hkp
    have hferm : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hk0
    have hke : (k : ZMod p) ^ e ≠ 0 := pow_ne_zero e hk0
    rw [map_pow]
    apply mul_left_cancel₀ hke
    have h1 : (k : ZMod p) ^ e *
        (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) ((k : ZMod (p ^ 5))⁻¹)) ^ e = 1 := by
      rw [← mul_pow, hinv, one_pow]
    have h2 : (k : ZMod p) ^ e * (k : ZMod p) ^ (p - 1 - e) = 1 := by
      rw [← pow_add, show e + (p - 1 - e) = p - 1 by omega, hferm]
    exact h1.trans h2.symm
  rw [Finset.sum_congr rfl hterm]
  have hdvd := OMA.R_oeis_a246133_R1.dvd_sum_pow p hp (p - 1 - e) (by omega) (by omega)
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  push_cast at hz
  exact hz

/-- Pairing `k` with `p - k` expands `2 * H_1` in terms of `H_2, …, H_5` in `ZMod (p^5)`. -/
lemma ρ (p : ℕ) (hp : p.Prime) :
    2 * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹ =
      - (p : ZMod (p ^ 5)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2
      - (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3
      - (p : ZMod (p ^ 5)) ^ 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4
      - (p : ZMod (p ^ 5)) ^ 4 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 5 := by
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    have := ZMod.natCast_self (p ^ 5)
    push_cast at this
    exact this
  have href : ∑ k ∈ Ico 1 p, ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
      ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹ := by
    have hp1 : 1 ≤ p := hp.one_le
    simpa [hp1] using Finset.sum_Ico_reflect (fun k => (k : ZMod (p ^ 5))⁻¹) 1 (m := p) (n := p) (Nat.le_succ p)
  have h2 : 2 * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹ =
      ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) := by
    rw [Finset.sum_add_distrib, href, two_mul]
  have hterm : ∀ k ∈ Ico 1 p,
      (k : ZMod (p ^ 5))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
      - (p : ZMod (p ^ 5)) * (((k : ZMod (p ^ 5))⁻¹) ^ 2 +
        (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 3 +
        (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 +
        (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 5 +
        (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 6) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.1 hk
    have hu := α p hp k hk1 hkp
    have hv := θ p hp k hk1 hkp
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set u : ZMod (p ^ 5) := (k : ZMod (p ^ 5))
    set v : ZMod (p ^ 5) := ((p - k : ℕ) : ZMod (p ^ 5))
    have hv_eq : v = P - u := by
      dsimp [v, P, u]
      rw [Nat.cast_sub hkp.le]
    have hmul : (u⁻¹ + v⁻¹) * (u * v) =
        (- P * (u⁻¹ ^ 2 + P * u⁻¹ ^ 3 + P ^ 2 * u⁻¹ ^ 4 + P ^ 3 * u⁻¹ ^ 5 + P ^ 4 * u⁻¹ ^ 6)) *
          (u * v) := by
      have lhs_eq : (u⁻¹ + v⁻¹) * (u * v) = P := by
        calc (u⁻¹ + v⁻¹) * (u * v)
            = (u * u⁻¹) * v + u * (v * v⁻¹) := by ring
          _ = v + u := by rw [hu, hv, one_mul, mul_one]
          _ = P := by rw [hv_eq]; ring
      have rhs_eq : (- P * (u⁻¹ ^ 2 + P * u⁻¹ ^ 3 + P ^ 2 * u⁻¹ ^ 4 + P ^ 3 * u⁻¹ ^ 5 + P ^ 4 * u⁻¹ ^ 6)) *
            (u * v) = P := by
        rw [hv_eq]
        calc (- P * (u⁻¹ ^ 2 + P * u⁻¹ ^ 3 + P ^ 2 * u⁻¹ ^ 4 + P ^ 3 * u⁻¹ ^ 5 + P ^ 4 * u⁻¹ ^ 6)) *
              (u * (P - u))
            = P * (u * u⁻¹) * (u * u⁻¹ - P * u⁻¹) *
                (1 + P * u⁻¹ + P ^ 2 * u⁻¹ ^ 2 + P ^ 3 * u⁻¹ ^ 3 + P ^ 4 * u⁻¹ ^ 4) := by ring
          _ = P * 1 * (1 - P * u⁻¹) *
                (1 + P * u⁻¹ + P ^ 2 * u⁻¹ ^ 2 + P ^ 3 * u⁻¹ ^ 3 + P ^ 4 * u⁻¹ ^ 4) := by rw [hu]
          _ = P * (1 - P ^ 5 * u⁻¹ ^ 5) := by ring
          _ = P := by rw [hp5]; ring
      exact lhs_eq.trans rhs_eq.symm
    calc u⁻¹ + v⁻¹
        = (u⁻¹ + v⁻¹) * ((u * u⁻¹) * (v * v⁻¹)) := by rw [hu, hv, one_mul, mul_one]
      _ = ((u⁻¹ + v⁻¹) * (u * v)) * (u⁻¹ * v⁻¹) := by ring
      _ = ((- P * (u⁻¹ ^ 2 + P * u⁻¹ ^ 3 + P ^ 2 * u⁻¹ ^ 4 + P ^ 3 * u⁻¹ ^ 5 + P ^ 4 * u⁻¹ ^ 6)) *
            (u * v)) * (u⁻¹ * v⁻¹) := by rw [hmul]
      _ = (- P * (u⁻¹ ^ 2 + P * u⁻¹ ^ 3 + P ^ 2 * u⁻¹ ^ 4 + P ^ 3 * u⁻¹ ^ 5 + P ^ 4 * u⁻¹ ^ 6)) *
            ((u * u⁻¹) * (v * v⁻¹)) := by ring
      _ = - P * (u⁻¹ ^ 2 + P * u⁻¹ ^ 3 + P ^ 2 * u⁻¹ ^ 4 + P ^ 3 * u⁻¹ ^ 5 + P ^ 4 * u⁻¹ ^ 6) := by
          rw [hu, hv, one_mul, mul_one]
  rw [h2, Finset.sum_congr rfl hterm]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdrop : (p : ZMod (p ^ 5)) ^ 5 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 6 = 0 := by
    rw [hp5, zero_mul]
  linear_combination -hdrop

/-- Since `p ∣ H_2` (`p^2 ∣ H_1`), `(p * H_1)^2 = 0` in `ZMod (p^5)`. -/
lemma δ (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((p : ZMod (p ^ 5)) * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹) ^ 2 = 0 := by
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    have := ZMod.natCast_self (p ^ 5)
    push_cast at this
    exact this
  have h2H := ρ p hp
  have hp4H2 := β p hp 2 (by norm_num) (by omega)
  set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
  set H1 := ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹
  set H2 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2
  set H3 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3
  set H4 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4
  set H5 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 5
  have hP2H : P * (2 * H1) = - P ^ 2 * H2 - P ^ 3 * H3 - P ^ 4 * H4 := by
    rw [h2H]
    linear_combination (-H5) * hp5
  have h4sq : (4 : ZMod (p ^ 5)) * (P * H1) ^ 2 = 0 := by
    have e : (4 : ZMod (p ^ 5)) * (P * H1) ^ 2 = (P * (2 * H1)) ^ 2 := by ring
    rw [e, hP2H]
    linear_combination H2 * hp4H2 +
      (2 * H2 * H3 + P * H3 ^ 2 + 2 * P * H2 * H4 + 2 * P ^ 2 * H3 * H4 + P ^ 3 * H4 ^ 2) * hp5
  have h4inv : (4 : ZMod (p ^ 5)) * (4 : ZMod (p ^ 5))⁻¹ = 1 := by
    simpa using α p hp 4 (by norm_num) (by omega)
  calc (P * H1) ^ 2
      = ((4 : ZMod (p ^ 5)) * (4 : ZMod (p ^ 5))⁻¹) * (P * H1) ^ 2 := by rw [h4inv, one_mul]
    _ = (4 : ZMod (p ^ 5))⁻¹ * ((4 : ZMod (p ^ 5)) * (P * H1) ^ 2) := by ring
    _ = 0 := by rw [h4sq, mul_zero]

lemma η (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5))
    (hx : ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right 5 ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hx ?_)).symm
  have h1 := congrArg (ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p))
    (ZMod.natCast_zmod_val x)
  rw [map_natCast] at h1
  rw [← h1, ZMod.natCast_eq_zero_iff]
  exact h

/-- Block product `∏_{r=1}^{p-1} (p*s + r)` modulo `p^5`. -/
lemma ψ (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (s : ℕ) :
    ∏ r ∈ Ico 1 p, ((p * s + r : ℕ) : ZMod (p ^ 5)) =
      (∏ r ∈ Ico 1 p, (r : ZMod (p ^ 5))) *
        (1 + (s : ZMod (p ^ 5)) * ((s : ZMod (p ^ 5)) + 1) * (p : ZMod (p ^ 5)) *
          ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    have := ZMod.natCast_self (p ^ 5)
    push_cast at this
    exact this
  set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
  set S : ZMod (p ^ 5) := (s : ZMod (p ^ 5))
  set H1 := ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹
  set H2 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2
  set H3 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3
  set H4 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4
  set H5 := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 5
  set B := ∏ r ∈ Ico 1 p, ((p * s + r : ℕ) : ZMod (p ^ 5))
  set B0 := ∏ r ∈ Ico 1 p, (r : ZMod (p ^ 5))
  set ε : ZMod (p ^ 5) := S * (S + 1) * P ^ 2
  let b : ℕ → ZMod (p ^ 5) := fun r =>
    (r : ZMod (p ^ 5))⁻¹ ^ 2 + P * (r : ZMod (p ^ 5))⁻¹ ^ 3 + P ^ 2 * (r : ZMod (p ^ 5))⁻¹ ^ 4
  have hB_ref : ∏ r ∈ Ico 1 p, ((p * s + (p - r) : ℕ) : ZMod (p ^ 5)) = B := by
    have hp1 : 1 ≤ p := hp.one_le
    simpa [hp1, B] using
      Finset.prod_Ico_reflect (fun r => ((p * s + r : ℕ) : ZMod (p ^ 5))) 1 (m := p) (n := p) (Nat.le_succ p)
  have hB0_ref : ∏ r ∈ Ico 1 p, ((p - r : ℕ) : ZMod (p ^ 5)) = B0 := by
    have hp1 : 1 ≤ p := hp.one_le
    simpa [hp1, B0] using
      Finset.prod_Ico_reflect (fun r => (r : ZMod (p ^ 5))) 1 (m := p) (n := p) (Nat.le_succ p)
  have hterm : ∀ r ∈ Ico 1 p,
      ((p * s + r : ℕ) : ZMod (p ^ 5)) * ((p * s + (p - r) : ℕ) : ZMod (p ^ 5)) =
        (r : ZMod (p ^ 5)) * ((p - r : ℕ) : ZMod (p ^ 5)) * (1 - ε * b r) := by
    intro r hr
    obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.1 hr
    have hu := α p hp r hr1 hrp
    set u : ZMod (p ^ 5) := (r : ZMod (p ^ 5))
    push_cast [Nat.cast_sub hrp.le]
    have h1 : u * (P - u) * (u⁻¹ ^ 2 + P * u⁻¹ ^ 3 + P ^ 2 * u⁻¹ ^ 4) =
        -(u * u⁻¹) * (u * u⁻¹ - P * u⁻¹) * (1 + P * u⁻¹ + P ^ 2 * u⁻¹ ^ 2) := by ring
    rw [hu] at h1
    have h2 : -(1 : ZMod (p ^ 5)) * (1 - P * u⁻¹) * (1 + P * u⁻¹ + P ^ 2 * u⁻¹ ^ 2) =
        P ^ 3 * u⁻¹ ^ 3 - 1 := by ring
    rw [h2] at h1
    dsimp [ε, b]
    linear_combination (S * (S + 1) * P ^ 2) * h1 + (S * (S + 1) * u⁻¹ ^ 3) * hp5
  have hsq_prod : B ^ 2 = B0 ^ 2 * ∏ r ∈ Ico 1 p, (1 - ε * b r) := by
    have e1 : B ^ 2 = ∏ r ∈ Ico 1 p,
        (((p * s + r : ℕ) : ZMod (p ^ 5)) * ((p * s + (p - r) : ℕ) : ZMod (p ^ 5))) := by
      rw [Finset.prod_mul_distrib, hB_ref, sq]
    rw [e1, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hB0_ref]
    ring
  have hε3 : ε ^ 3 = 0 := by
    dsimp [ε]
    linear_combination (S ^ 3 * (S + 1) ^ 3 * P) * hp5
  have h2prod := ν ε hε3 (Ico 1 p) b
  have hsum_b : ∑ r ∈ Ico 1 p, b r = H2 + P * H3 + P ^ 2 * H4 := by
    dsimp [b]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hp4H2 := β p hp 2 (by norm_num) (by omega)
  have hp4H4 := β p hp 4 (by norm_num) (by omega)
  have heps_sq1 : ε ^ 2 * (∑ r ∈ Ico 1 p, b r) ^ 2 = 0 := by
    rw [hsum_b]
    dsimp [ε]
    linear_combination (S ^ 2 * (S + 1) ^ 2 * H2) * hp4H2 +
      (S ^ 2 * (S + 1) ^ 2 * (2 * H2 * H3 + P * H3 ^ 2 + 2 * P * H2 * H4 +
        2 * P ^ 2 * H3 * H4 + P ^ 3 * H4 ^ 2)) * hp5
  have heps_sq2 : ε ^ 2 * ∑ r ∈ Ico 1 p, (b r) ^ 2 = 0 := by
    have hterm_sq : ∀ r ∈ Ico 1 p, P ^ 4 * (b r) ^ 2 = P ^ 4 * ((r : ZMod (p ^ 5))⁻¹) ^ 4 := by
      intro r _
      dsimp [b]
      linear_combination (2 * ((r : ZMod (p ^ 5))⁻¹) ^ 5 + P * ((r : ZMod (p ^ 5))⁻¹) ^ 6 +
        2 * P * ((r : ZMod (p ^ 5))⁻¹) ^ 6 + 2 * P ^ 2 * ((r : ZMod (p ^ 5))⁻¹) ^ 7 +
        P ^ 3 * ((r : ZMod (p ^ 5))⁻¹) ^ 8) * hp5
    calc ε ^ 2 * ∑ r ∈ Ico 1 p, (b r) ^ 2
        = S ^ 2 * (S + 1) ^ 2 * ∑ r ∈ Ico 1 p, P ^ 4 * (b r) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            dsimp [ε]
            ring
      _ = S ^ 2 * (S + 1) ^ 2 * (P ^ 4 * H4) := by
            rw [Finset.sum_congr rfl hterm_sq, ← Finset.mul_sum]
      _ = 0 := by rw [hp4H4, mul_zero]
  have h2H := ρ p hp
  have h2prod' : 2 * ∏ r ∈ Ico 1 p, (1 - ε * b r) = 2 * (1 + 2 * S * (S + 1) * P * H1) := by
    rw [h2prod, mul_sub, heps_sq1, heps_sq2, sub_zero, add_zero, hsum_b]
    have hP2H : 2 * P * H1 = - P ^ 2 * H2 - P ^ 3 * H3 - P ^ 4 * H4 := by
      have e : 2 * P * H1 = P * (2 * H1) := by ring
      rw [e, h2H]
      linear_combination (-H5) * hp5
    dsimp [ε]
    linear_combination -(2 * S * (S + 1)) * hP2H
  have h2inv : (2 : ZMod (p ^ 5)) * (2 : ZMod (p ^ 5))⁻¹ = 1 := by
    simpa using α p hp 2 (by norm_num) (by omega)
  have hprod_eq : ∏ r ∈ Ico 1 p, (1 - ε * b r) = 1 + 2 * S * (S + 1) * P * H1 := by
    calc ∏ r ∈ Ico 1 p, (1 - ε * b r)
        = (2 * (2 : ZMod (p ^ 5))⁻¹) * ∏ r ∈ Ico 1 p, (1 - ε * b r) := by rw [h2inv, one_mul]
      _ = (2 : ZMod (p ^ 5))⁻¹ * (2 * ∏ r ∈ Ico 1 p, (1 - ε * b r)) := by ring
      _ = (2 : ZMod (p ^ 5))⁻¹ * (2 * (1 + 2 * S * (S + 1) * P * H1)) := by rw [h2prod']
      _ = (2 * (2 : ZMod (p ^ 5))⁻¹) * (1 + 2 * S * (S + 1) * P * H1) := by ring
      _ = 1 + 2 * S * (S + 1) * P * H1 := by rw [h2inv, one_mul]
  have hPH1_sq := δ p hp hp7
  have hsq_eq : B ^ 2 = (B0 * (1 + S * (S + 1) * P * H1)) ^ 2 := by
    rw [hsq_prod, hprod_eq]
    linear_combination (-B0 ^ 2 * S ^ 2 * (S + 1) ^ 2) * hPH1_sq
  have hcast_ne : ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p)
      (B + B0 * (1 + S * (S + 1) * P * H1)) ≠ 0 := by
    set φ := ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p)
    have hφB : φ B = ∏ r ∈ Ico 1 p, (r : ZMod p) := by
      dsimp [B]
      rw [map_prod]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [map_natCast]
      push_cast
      have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
      rw [hp0, zero_mul, zero_add]
    have hφB0 : φ B0 = ∏ r ∈ Ico 1 p, (r : ZMod p) := by
      dsimp [B0]
      rw [map_prod]
      refine Finset.prod_congr rfl (fun r _ => by rw [map_natCast])
    have hφP : φ P = 0 := by
      dsimp [P]
      rw [map_natCast]
      exact ZMod.natCast_self p
    have hφsum : φ (B + B0 * (1 + S * (S + 1) * P * H1)) =
        2 * ∏ r ∈ Ico 1 p, (r : ZMod p) := by
      simp only [map_add, map_mul, map_one, hφB, hφB0, hφP, mul_zero, zero_mul, add_zero, mul_one,
        two_mul]
    rw [hφsum]
    refine mul_ne_zero ?_ ?_
    · intro h2
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at h2'
      have := Nat.le_of_dvd (by norm_num) h2'
      omega
    · rw [Finset.prod_ne_zero_iff]
      intro r hr
      obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.1 hr
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hrp
  have hunit := η p hp _ hcast_ne
  have hdiff : B - B0 * (1 + S * (S + 1) * P * H1) = 0 := by
    refine hunit.mul_left_cancel ?_
    rw [mul_zero]
    linear_combination hsq_eq
  exact sub_eq_zero.1 hdiff

lemma γ (p m : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ k ∈ (range (p * m)).filter (fun k => ¬ p ∣ k), f k =
      ∏ j ∈ range m, ∏ r ∈ Ico 1 p, f (p * j + r) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [OMA.R_oeis_a246133_R1_H2_R1.prod_filter_step q m f, ih, Finset.prod_range_succ]
    congr 1
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring_nf

lemma υ (m : ℕ) :
    (∑ j ∈ range m, 2 * j) + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

lemma τ (m : ℕ) :
    ∑ j ∈ range m, ((m + j) * (m + j + 1)) = (∑ j ∈ range m, j * (j + 1)) + 2 * m ^ 3 := by
  have hterm : ∀ j ∈ range m, (m + j) * (m + j + 1) = j * (j + 1) + (m ^ 2 + m + m * (2 * j)) := by
    intro j _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  have h2 := υ m
  zify at h2 ⊢
  linear_combination m * h2

lemma κ (p m a : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (∏ j ∈ range m, ∏ r ∈ Ico 1 p, ((p * (a + j) + r : ℕ) : ZMod (p ^ 5))) =
      (∏ r ∈ Ico 1 p, (r : ZMod (p ^ 5))) ^ m *
        (1 + (p : ZMod (p ^ 5)) * (∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹) *
          ∑ j ∈ range m, ((a : ZMod (p ^ 5)) + (j : ZMod (p ^ 5))) *
            ((a : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + 1)) := by
  have hPH1_sq := δ p hp hp7
  have hstep : ∀ j ∈ range m,
      ∏ r ∈ Ico 1 p, ((p * (a + j) + r : ℕ) : ZMod (p ^ 5)) =
        (∏ r ∈ Ico 1 p, (r : ZMod (p ^ 5))) *
          (1 + ((p : ZMod (p ^ 5)) * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹) *
            (((a : ZMod (p ^ 5)) + (j : ZMod (p ^ 5))) *
              ((a : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + 1))) := by
    intro j _
    rw [ψ p hp hp7 (a + j)]
    push_cast
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ο _ hPH1_sq]

/-- Zhao's supercongruence modulo `p^5` for `p ≥ 7`. -/
theorem Γ (p m : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (Nat.centralBinom (p * m) : ZMod (p ^ 5)) =
      (Nat.centralBinom m : ZMod (p ^ 5)) *
        (1 + 2 * (m : ZMod (p ^ 5)) ^ 3 * (p : ZMod (p ^ 5)) *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hid := OMA.R_oeis_a246133_R1_H2_R1.cb_mul_prod q m
  rw [← hq] at hid
  rw [γ p m hp.pos (fun k => k),
    γ p m hp.pos (fun k => p * m + k)] at hid
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) hid
  simp only [Nat.cast_mul, Nat.cast_prod] at hcast
  set B0 : ZMod (p ^ 5) := ∏ r ∈ Ico 1 p, (r : ZMod (p ^ 5))
  set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
  set H1 : ZMod (p ^ 5) := ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹
  have hPH1_sq : (P * H1) ^ 2 = 0 := δ p hp hp7
  have hLHS_prod :
      (∏ j ∈ range m, ∏ r ∈ Ico 1 p, ((p * j + r : ℕ) : ZMod (p ^ 5))) =
        B0 ^ m * (1 + P * H1 * ∑ j ∈ range m, (j : ZMod (p ^ 5)) * ((j : ZMod (p ^ 5)) + 1)) := by
    have h0 : (∏ j ∈ range m, ∏ r ∈ Ico 1 p, ((p * j + r : ℕ) : ZMod (p ^ 5))) =
        ∏ j ∈ range m, ∏ r ∈ Ico 1 p, ((p * (0 + j) + r : ℕ) : ZMod (p ^ 5)) := by
      simp only [zero_add]
    rw [h0, κ p m 0 hp hp7]
    simp only [Nat.cast_zero, zero_add]
    rfl
  have hRHS_prod :
      (∏ j ∈ range m, ∏ r ∈ Ico 1 p, ((p * m + (p * j + r) : ℕ) : ZMod (p ^ 5))) =
        B0 ^ m * (1 + P * H1 *
          ∑ j ∈ range m, ((m : ZMod (p ^ 5)) + (j : ZMod (p ^ 5))) *
            ((m : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + 1)) := by
    have hm : (∏ j ∈ range m, ∏ r ∈ Ico 1 p, ((p * m + (p * j + r) : ℕ) : ZMod (p ^ 5))) =
        ∏ j ∈ range m, ∏ r ∈ Ico 1 p, ((p * (m + j) + r : ℕ) : ZMod (p ^ 5)) := by
      refine Finset.prod_congr rfl (fun j _ => Finset.prod_congr rfl (fun r _ => ?_))
      rw [show p * m + (p * j + r) = p * (m + j) + r by ring]
    rw [hm, κ p m m hp hp7]
  rw [hLHS_prod, hRHS_prod] at hcast
  have hB0_unit : IsUnit (B0 ^ m) := by
    refine IsUnit.pow m (η p hp B0 ?_)
    change ZMod.castHom (show p ∣ p ^ 5 from dvd_pow_self p (by norm_num)) (ZMod p)
      (∏ r ∈ Ico 1 p, (r : ZMod (p ^ 5))) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro r hr
    obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.1 hr
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hrp
  have hcancel :
      (Nat.centralBinom (p * m) : ZMod (p ^ 5)) *
          (1 + P * H1 * ∑ j ∈ range m, (j : ZMod (p ^ 5)) * ((j : ZMod (p ^ 5)) + 1)) =
        (Nat.centralBinom m : ZMod (p ^ 5)) *
          (1 + P * H1 * ∑ j ∈ range m, ((m : ZMod (p ^ 5)) + (j : ZMod (p ^ 5))) *
            ((m : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + 1)) := by
    refine hB0_unit.mul_left_cancel ?_
    linear_combination hcast
  have hsum_id :
      ∑ j ∈ range m, ((m : ZMod (p ^ 5)) + (j : ZMod (p ^ 5))) *
          ((m : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + 1) =
        (∑ j ∈ range m, (j : ZMod (p ^ 5)) * ((j : ZMod (p ^ 5)) + 1)) +
          2 * (m : ZMod (p ^ 5)) ^ 3 := by
    have hnat := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) (τ m)
    push_cast at hnat
    exact hnat
  rw [hsum_id] at hcancel
  set S0 : ZMod (p ^ 5) := ∑ j ∈ range m, (j : ZMod (p ^ 5)) * ((j : ZMod (p ^ 5)) + 1)
  linear_combination (1 - P * H1 * S0) * hcancel +
    ((Nat.centralBinom (p * m) : ZMod (p ^ 5)) * S0 ^ 2 -
      (Nat.centralBinom m : ZMod (p ^ 5)) * S0 * (S0 + 2 * (m : ZMod (p ^ 5)) ^ 3)) * hPH1_sq

end OMA.ZhaoModP5

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1.H2 := by
  intro p m hp hp7
  exact OMA.ZhaoModP5.Γ p m hp hp7
