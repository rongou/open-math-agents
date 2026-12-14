import OMAReductions.R_oeis_a329478_R1_H2_R1_H2_R1

-- Step oeis-a329478.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction oeis-a329478.R1.H2.R1.H2.R1 (Satz E + choice of the conjugate),
-- bundled from b12/satzE, b12/lok, b12/br, h4/HA (comments stripped). Credit: @MK-Henry
section
namespace OMA.B12e
theorem b12e_q {O : Type*} [CommRing O] (c x y : O) (h : c ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {c}) x = Ideal.Quotient.mk (Ideal.span {c}) y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact h
theorem b12e_dq {O : Type*} [CommRing O] (c x y : O)
    (h : Ideal.Quotient.mk (Ideal.span {c}) x = Ideal.Quotient.mk (Ideal.span {c}) y) :
    c ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  exact h
theorem b12e_dvd_cancel {O : Type*} [CommRing O] (c v x : O) (hv : IsUnit v) (h : c ∣ v * x) :
    c ∣ x := by
  obtain ⟨w, hw⟩ := hv.exists_left_inv
  obtain ⟨d, hd⟩ := h
  exact ⟨w * d, by linear_combination w * hd - x * hw⟩
theorem b12e_unit_nat {O : Type*} [CommRing O] (p : ℕ)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (q : ℕ) (hq : Nat.Coprime p q) : IsUnit (q : O) := by
  rcases hloc (q : O) with h | ⟨c, hc⟩
  · exact h
  · exfalso
    apply hnu
    have h1 := Nat.gcd_eq_gcd_ab p q
    rw [Nat.Coprime.gcd_eq_one hq] at h1
    have h2 := congrArg (Int.cast : ℤ → O) h1
    push_cast at h2
    refine isUnit_of_dvd_one ⟨(Nat.gcdA p q : O) + c * (Nat.gcdB p q : O), ?_⟩
    linear_combination h2 + (Nat.gcdB p q : O) * hc
theorem b12e_case5 (m0 n0 : ℤ) (p : ℕ) (h : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p) :
    ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → p % 5 = 1) ∧
    ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → p % 5 = 4) ∧
    ((m0 - 2 * n0) % 5 = 0 → p % 5 = 0) := by
  obtain ⟨a, r, hjr, hr0, hr5, hmod⟩ : ∃ a r : ℤ, m0 - 2 * n0 = r + 5 * a ∧ 0 ≤ r ∧ r < 5 ∧
      (m0 - 2 * n0) % 5 = r :=
    ⟨(m0 - 2 * n0) / 5, (m0 - 2 * n0) % 5, by omega, by omega, by omega, rfl⟩
  have hp' : (p : ℤ) = r ^ 2 + 5 * (5 * a ^ 2 + 2 * a * r + m0 * n0) := by
    rw [← h]
    linear_combination (m0 - 2 * n0 + r + 5 * a) * hjr
  obtain ⟨W, hW⟩ : ∃ W : ℤ, (p : ℤ) = r ^ 2 + 5 * W := ⟨_, hp'⟩
  rw [hmod]
  clear hp' hjr hmod h
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;> interval_cases r <;>
    (norm_num at hW; omega)
theorem b12e_evalA {O : Type*} [CommRing O] (c : O) (n : ℕ) (A : Polynomial O)
    (hdeg : A.natDegree ≤ n + 1) (hA : ∀ i, 0 < i → i < n + 1 → c ∣ A.coeff i) (x : O) :
    c ∣ A.eval x - (A.coeff 0 + A.coeff (n + 1) * x ^ (n + 1)) := by
  rw [Polynomial.eval_eq_sum_range' (n := n + 1 + 1) (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ']
  obtain ⟨d, hd⟩ : c ∣ ∑ i ∈ Finset.range n, A.coeff (i + 1) * x ^ (i + 1) :=
    Finset.dvd_sum fun i hi => Dvd.dvd.mul_right
      (hA (i + 1) (by omega) (by rw [Finset.mem_range] at hi; omega)) _
  exact ⟨d, by linear_combination hd⟩
theorem b12e_evalB {O : Type*} [CommRing O] (c : O) (B : Polynomial O)
    (hB : ∀ i, 0 < i → c ∣ B.coeff i) (x : O) : c ∣ B.eval x - B.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
  obtain ⟨d, hd⟩ : c ∣ ∑ i ∈ Finset.range B.natDegree, B.coeff (i + 1) * x ^ (i + 1) :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (hB (i + 1) (by omega)) _
  exact ⟨d, by linear_combination hd⟩
theorem b12e_rescale_C {R : Type*} [CommRing R] (a r : R) :
    PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]
theorem b12e_zunit {O : Type*} [CommRing O] (k t10 z : O)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (ht10 : 10 * t10 = 1)
    (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4
      + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7)) :
    IsUnit z := by
  have h8 : z * (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2 + 6 * k + 31)
      = 8 := by
    linear_combination
      (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2 + 6 * k + 31) * hz
      + t10 ^ 3 * (-625 * k ^ 6 + 2875 * k ^ 5 - 1000 * k ^ 4 + 28750 * k ^ 3 - 25000 * k ^ 2
        - 6625 * k + 19125) * hk
      + 8 * (100 * t10 ^ 2 + 10 * t10 + 1) * ht10
  have h2 : IsUnit (2 : O) := IsUnit.of_mul_eq_one (5 * t10) (by linear_combination ht10)
  have h8u : IsUnit (8 : O) := by
    have h := h2.pow 3
    norm_num at h
    exact h
  rw [← h8] at h8u
  exact isUnit_of_mul_isUnit_left h8u
theorem b12e_algK {B : Type*} [CommRing B] (P g H a b lb F Th zp1 T : B) (hP : P ^ 2 = 0)
    (hab : IsUnit (a ^ 2 * b ^ 2)) (h5 : IsUnit (5 : B))
    (hL1 : g ^ 2 * a = b * lb ^ 2) (hL2 : H ^ 2 * b ^ 2 * T = a ^ 2 * lb ^ 2)
    (hB1 : 5 * g = 5 * F - 2 * P * Th) (hB2 : 5 * (zp1 * H) = 5 * F - P * Th) :
    (F ^ 6 - 2 * P * F ^ 5 * Th) * T = zp1 ^ 2 * lb ^ 6 := by
  have k1 : g ^ 4 * H ^ 2 * T = lb ^ 6 := by
    have e : (a ^ 2 * b ^ 2) * (g ^ 4 * H ^ 2 * T) = (a ^ 2 * b ^ 2) * lb ^ 6 := by
      linear_combination (g ^ 2 * a + b * lb ^ 2) * H ^ 2 * b ^ 2 * T * hL1 + b ^ 2 * lb ^ 4 * hL2
    exact hab.mul_right_inj.mp e
  have e3 : (5 * g) ^ 4 * (5 * (zp1 * H)) ^ 2 = (5 * F - 2 * P * Th) ^ 4 * (5 * F - P * Th) ^ 2 := by
    rw [hB1, hB2]
  have k2 : (5 : B) ^ 6 * ((F ^ 6 - 2 * P * F ^ 5 * Th) * T) = (5 : B) ^ 6 * (zp1 ^ 2 * lb ^ 6) := by
    linear_combination (-T) * e3 + 5 ^ 6 * zp1 ^ 2 * k1
      - T * (25625 * F ^ 4 * Th ^ 2 - 11000 * F ^ 3 * P * Th ^ 3 + 2600 * F ^ 2 * P ^ 2 * Th ^ 4
        - 320 * F * P ^ 3 * Th ^ 5 + 16 * P ^ 4 * Th ^ 6) * hP
  exact (h5.pow 6).mul_right_inj.mp k2
theorem b12e_algE {B : Type*} [CommRing B] (P F Th Z zp s e lb : B) (hP : P ^ 2 = 0)
    (hzp : IsUnit zp) (hK : (F ^ 6 - 2 * P * F ^ 5 * Th) * Z = zp ^ 2 * lb ^ 6)
    (hM : F * (zp - s) + P * zp * Th = 0) (hd : zp - s = P * e) :
    F ^ 6 * Z = lb ^ 6 * s ^ 2 := by
  have h : zp ^ 2 * (F ^ 6 * Z) = zp ^ 2 * (lb ^ 6 * s ^ 2) := by
    linear_combination zp * (zp - 2 * (zp - s)) * hK + 2 * F ^ 5 * Z * (zp - 2 * (zp - s)) * hM
      + (4 * F ^ 6 * Z - lb ^ 6 * zp ^ 2) * (zp - s + P * e) * hd
      + (4 * F ^ 6 * Z - lb ^ 6 * zp ^ 2) * e ^ 2 * hP
  exact (hzp.pow 2).mul_right_inj.mp h
theorem b12e_algP {B : Type*} [CommRing B] (F a b lb z zp s c : B) (ha : IsUnit a)
    (hL1 : F ^ 2 * a = b * lb ^ 2) (hev : a * zp = c * z * b) (hc : c ^ 2 = 1) (hs : s = zp) :
    F ^ 2 * z = c * lb ^ 2 * s := by
  have h : a * (F ^ 2 * z) = a * (c * lb ^ 2 * s) := by
    rw [hs]
    linear_combination z * hL1 - c * lb ^ 2 * hev - z * b * lb ^ 2 * hc
  exact ha.mul_right_inj.mp h
theorem b12e_algF {B : Type*} [CommRing B] (P x y w : B) (hP : P ^ 2 = 0)
    (hy : IsUnit (3 * y ^ 2)) (h6 : x ^ 3 = y ^ 3) (h1 : x - y = P * w) : x = y := by
  have hx : x = y + P * w := by linear_combination h1
  subst hx
  have h : (3 * y ^ 2) * (P * w) = 0 := by
    linear_combination h6 - (3 * y * w ^ 2 + P * w ^ 3) * hP
  have h' : P * w = 0 := hy.mul_right_eq_zero.mp h
  linear_combination h'
theorem b12e_finK {O : Type*} [CommRing O] (p : ℕ) (g H a b lb F Th zp1 T : O)
    (ha : IsUnit a) (hb : IsUnit b) (h5 : IsUnit (5 : O))
    (hL1 : (p : O) ^ 2 ∣ g ^ 2 * a - b * lb ^ 2)
    (hL2 : (p : O) ^ 2 ∣ H ^ 2 * b ^ 2 * T - a ^ 2 * lb ^ 2)
    (hB1 : (p : O) ^ 2 ∣ 5 * g - (5 * F - 2 * p * Th))
    (hB2 : (p : O) ^ 2 ∣ 5 * (zp1 * H) - (5 * F - p * Th)) :
    (p : O) ^ 2 ∣ (F ^ 6 - 2 * p * F ^ 5 * Th) * T - zp1 ^ 2 * lb ^ 6 := by
  apply b12e_dq
  have e1 := b12e_q _ _ _ hL1
  have e2 := b12e_q _ _ _ hL2
  have e3 := b12e_q _ _ _ hB1
  have e4 := b12e_q _ _ _ hB2
  have hP : (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) (p : O)) ^ 2 = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  have hab : IsUnit ((Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) a) ^ 2 *
      (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) b) ^ 2) := by
    have h := ((ha.pow 2).mul (hb.pow 2)).map (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}))
    simpa only [map_mul, map_pow] using h
  have h5' : IsUnit (5 : O ⧸ Ideal.span {(p : O) ^ 2}) := by
    have h := h5.map (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}))
    rwa [map_ofNat] at h
  simp only [map_mul, map_pow, map_sub, map_ofNat] at e1 e2 e3 e4 ⊢
  exact b12e_algK _ _ _ _ _ _ _ _ _ _ hP hab h5' e1 e2 e3 e4
theorem b12e_finE {O : Type*} [CommRing O] (p : ℕ)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (F Th Z zp s lb : O) (hzp : IsUnit zp) (hlb : IsUnit lb)
    (hK : (p : O) ^ 2 ∣ (F ^ 6 - 2 * p * F ^ 5 * Th) * Z - zp ^ 2 * lb ^ 6)
    (hM : (p : O) ^ 2 ∣ F * (zp - s) + p * zp * Th) :
    (p : O) ∣ zp - s ∧ (p : O) ^ 2 ∣ F ^ 6 * Z - lb ^ 6 * s ^ 2 := by
  have hpp : (p : O) ∣ (p : O) ^ 2 := dvd_pow_self _ two_ne_zero
  have hFu : IsUnit F := by
    rcases hloc F with h | ⟨c, hc⟩
    · exact h
    · exfalso
      apply hnu
      have h1 : (p : O) ∣ (F ^ 6 - 2 * p * F ^ 5 * Th) * Z :=
        ⟨((p : O) ^ 5 * c ^ 6 - 2 * (p : O) ^ 5 * c ^ 5 * Th) * Z, by rw [hc]; ring⟩
      have h2 : (p : O) ∣ zp ^ 2 * lb ^ 6 := by
        obtain ⟨d, hd⟩ := dvd_sub h1 (hpp.trans hK)
        exact ⟨d, by linear_combination hd⟩
      exact isUnit_of_dvd_unit h2 ((hzp.pow 2).mul (hlb.pow 6))
  obtain ⟨Fi, hFi⟩ := hFu.exists_left_inv
  have hd : (p : O) ∣ zp - s := by
    have h1 : (p : O) ∣ F * (zp - s) := by
      obtain ⟨d, hd⟩ := dvd_sub (hpp.trans hM)
        (dvd_mul_of_dvd_left (dvd_mul_right (p : O) zp) Th)
      exact ⟨d, by linear_combination hd⟩
    have e : zp - s = Fi * (F * (zp - s)) := by linear_combination -(zp - s) * hFi
    rw [e]
    exact Dvd.dvd.mul_left h1 Fi
  refine ⟨hd, ?_⟩
  obtain ⟨e, he⟩ := hd
  apply b12e_dq
  have hK' := b12e_q _ _ _ hK
  have hM' := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hM
  have he' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2})) he
  have hP : (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) (p : O)) ^ 2 = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  have hzp' : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) zp) := hzp.map _
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat] at hK' hM' he' ⊢
  exact b12e_algE _ _ _ _ _ _ _ _ hP hzp' hK' hM' he'
theorem b12e_finP {O : Type*} [CommRing O] (p : ℕ) (g F a b lb z zp s c : O) (ha : IsUnit a)
    (hg : (p : O) ∣ g - F) (hL1 : (p : O) ^ 2 ∣ g ^ 2 * a - b * lb ^ 2)
    (hev : (p : O) ∣ a * zp - c * z * b) (hc : c ^ 2 = 1) (hs : (p : O) ∣ zp - s) :
    (p : O) ∣ F ^ 2 * z - c * lb ^ 2 * s := by
  apply b12e_dq
  have e0 := b12e_q _ _ _ hg
  have e1 := b12e_q _ _ _ ((dvd_pow_self (p : O) two_ne_zero).trans hL1)
  have e2 := b12e_q _ _ _ hev
  have e3 := b12e_q _ _ _ hs
  have e4 := congrArg (Ideal.Quotient.mk (Ideal.span {(p : O)})) hc
  have hau : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : O)}) a) := ha.map _
  simp only [map_mul, map_pow, map_sub, map_one] at e0 e1 e2 e3 e4 ⊢
  rw [e0] at e1
  exact b12e_algP _ _ _ _ _ _ _ _ hau e1 e2 e4 e3.symm
theorem b12e_finF {O : Type*} [CommRing O] (p : ℕ) (x y : O) (h3 : IsUnit (3 : O))
    (hy : IsUnit y) (h6 : (p : O) ^ 2 ∣ x ^ 3 - y ^ 3) (h1 : (p : O) ∣ x - y) :
    (p : O) ^ 2 ∣ x - y := by
  obtain ⟨w, hw⟩ := h1
  apply b12e_dq
  have e6 := b12e_q _ _ _ h6
  have e1 := congrArg (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2})) hw
  have hP : (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) (p : O)) ^ 2 = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  have hu : IsUnit (3 * (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) y) ^ 2) := by
    have h := (h3.mul (hy.pow 2)).map (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}))
    simpa only [map_mul, map_pow, map_ofNat] using h
  simp only [map_mul, map_pow, map_sub] at e6 e1
  exact b12e_algF _ _ _ _ hP hu e6 e1
end OMA.B12e
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
lemma b12lok_comp_dvd {R : Type*} [CommRing R] {P Θ : Polynomial R} {n : ℕ}
    (hP : Polynomial.X ^ n ∣ P) (hΘ : Polynomial.X ∣ Θ) : Polynomial.X ^ n ∣ P.comp Θ := by
  obtain ⟨Q, rfl⟩ := hP
  rw [Polynomial.mul_comp, Polynomial.X_pow_comp]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hΘ n) _
theorem b12lok_compcoeff {R : Type*} [CommRing R] (P Θ : Polynomial R) (hΘ : Θ.coeff 0 = 0)
    (n : ℕ) : (P.comp Θ).coeff n = ∑ k ∈ range (n + 1), P.coeff k * (Θ ^ k).coeff n := by
  have hX : Polynomial.X ∣ Θ := Polynomial.X_dvd_iff.mpr hΘ
  have hvan : ∀ k, n < k → (Θ ^ k).coeff n = 0 := by
    intro k hk
    exact (Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX k)) n hk
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul]
  have hs : P.support ⊆ range (P.natDegree + n + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
    omega
  rw [Finset.sum_subset hs (fun k _ hk => by
    rw [Polynomial.mem_support_iff, not_not] at hk; rw [hk, zero_mul])]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun k _ hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [hvan k (by omega), mul_zero]
lemma b12lok_natUnit {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  rcases hloc (n : O) with h | h
  · exact h
  · exfalso
    have hc : Nat.Coprime n p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hn)
    have hb := Nat.gcd_eq_gcd_ab n p
    rw [Nat.Coprime.gcd_eq_one hc] at hb
    have h1 : (1 : O) = (n : O) * ((Nat.gcdA n p : ℤ) : O) + (p : O) * ((Nat.gcdB n p : ℤ) : O) := by
      have := congrArg (Int.cast : ℤ → O) hb
      push_cast at this
      exact this
    apply hnu
    have h2 : (p : O) ∣ 1 := by
      rw [h1]; exact dvd_add (Dvd.dvd.mul_right h _) (dvd_mul_right _ _)
    exact isUnit_of_dvd_one h2
lemma b12lok_oddUnit {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) (d : ℕ) (hd0 : 0 < d)
    (hd : d < 2 * p) (hne : d ≠ p) : IsUnit (d : O) := by
  refine b12lok_natUnit p hloc hnu d ?_
  rintro ⟨c, rfl⟩
  rcases c with _ | _ | c
  · simp at hd0
  · simp at hne
  · nlinarith
lemma b12lok_inv {O : Type*} [CommRing O] (U : Polynomial O) (u : O) (hu : u * U.coeff 0 = 1)
    (N : ℕ) : ∃ V : Polynomial O, Polynomial.X ^ (N + 1) ∣ U * V - 1 := by
  obtain ⟨d, hd⟩ : ∃ d : Polynomial O,
      d = -(Polynomial.C u * (U - Polynomial.C (U.coeff 0))) := ⟨_, rfl⟩
  have hd0 : d.coeff 0 = 0 := by
    rw [hd, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_zero, sub_self, mul_zero, neg_zero]
  have hXd : Polynomial.X ∣ d := Polynomial.X_dvd_iff.mpr hd0
  have hU' : Polynomial.C u * Polynomial.C (U.coeff 0) = (1 : Polynomial O) := by
    rw [← Polynomial.C_mul, hu, Polynomial.C_1]
  have hUd : U * Polynomial.C u = 1 - d := by
    rw [hd]; linear_combination hU'
  refine ⟨Polynomial.C u * ∑ k ∈ range (N + 1), d ^ k, ?_⟩
  have hg := geom_sum_mul d (N + 1)
  have e : U * (Polynomial.C u * ∑ k ∈ range (N + 1), d ^ k) - 1 = -(d ^ (N + 1)) := by
    linear_combination (∑ k ∈ range (N + 1), d ^ k) * hUd + (-1 : Polynomial O) * hg
  rw [e]
  exact (dvd_neg).mpr (pow_dvd_pow_of_dvd hXd _)
lemma b12lok_pow0 {O : Type*} [CommRing O] (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0) (k : ℕ) :
    (Θ ^ (k + 1)).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, hΘ0, zero_pow (Nat.succ_ne_zero k)]
lemma b12lok_powstep {O : Type*} [CommRing O] (p : ℕ) (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (n : ℕ) (P : O)
    (hk : ∀ i, i < p → P ∣ (Θ ^ (n + 1)).coeff i) (i : ℕ) (hi : i ≤ p) :
    P * (p : O) ∣ (Θ ^ (n + 1 + 1)).coeff i := by
  rw [pow_succ, Polynomial.coeff_mul]
  refine Finset.dvd_sum (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, hΘ0, mul_zero]; exact dvd_zero _
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, b12lok_pow0 Θ hΘ0 n, zero_mul]; exact dvd_zero _
  exact mul_dvd_mul (hk _ (by omega)) (hΘi _ h2 (by omega))
theorem b12lok_powcoeff {O : Type*} [CommRing O] (p : ℕ) (Θ : Polynomial O)
    (hΘ0 : Θ.coeff 0 = 0) (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (k : ℕ)
    (hk : 2 ≤ k) : (p : O) ^ k ∣ (Θ ^ k).coeff p := by
  have hall : ∀ n, ∀ i, i < p → (p : O) ^ (n + 1) ∣ (Θ ^ (n + 1)).coeff i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [zero_add, pow_one, pow_one]
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, hΘ0]; exact dvd_zero _
      · exact hΘi i h hi
    | succ n ih =>
      intro i hi
      rw [pow_succ (p : O)]
      exact b12lok_powstep p Θ hΘ0 hΘi n _ ih i hi.le
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 1 := ⟨k - 2, by omega⟩
  rw [pow_succ (p : O)]
  exact b12lok_powstep p Θ hΘ0 hΘi n _ (hall n) p le_rfl
lemma b12lok_trunc {O : Type*} [CommRing O] (Φ : PowerSeries O) (F : Polynomial O) (c : O)
    (N : ℕ) (h : Φ ^ 2 * (F : PowerSeries O) = PowerSeries.C c) :
    Polynomial.X ^ (N + 1) ∣ (∑ j ∈ range (N + 1),
      Polynomial.C (PowerSeries.coeff j Φ) * Polynomial.X ^ j) ^ 2 * F - Polynomial.C c := by
  obtain ⟨T, hT⟩ : ∃ T : Polynomial O, T = ∑ j ∈ range (N + 1),
      Polynomial.C (PowerSeries.coeff j Φ) * Polynomial.X ^ j := ⟨_, rfl⟩
  rw [← hT]
  have hd : (PowerSeries.X : PowerSeries O) ^ (N + 1) ∣ (T : PowerSeries O) - Φ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, hT, b12lok_sumX_coeff, if_pos hm, sub_self]
  obtain ⟨E, hE⟩ := hd
  have hT' : (T : PowerSeries O) = Φ + PowerSeries.X ^ (N + 1) * E := by
    rw [← hE]; ring
  have key : ((T ^ 2 * F - Polynomial.C c : Polynomial O) : PowerSeries O) =
      PowerSeries.X ^ (N + 1) * (E * (2 * Φ + PowerSeries.X ^ (N + 1) * E) *
        (F : PowerSeries O)) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, hT']
    linear_combination h
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [← Polynomial.coeff_coe, key]
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) m hm
lemma b12lok_dvd_deriv {R : Type*} [CommRing R] (n : ℕ) (E : Polynomial R)
    (hE : Polynomial.X ^ (n + 1) ∣ E) : Polynomial.X ^ n ∣ Polynomial.derivative E := by
  obtain ⟨G, rfl⟩ := hE
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
  exact ⟨Polynomial.C ((n + 1 : ℕ) : R) * G + Polynomial.X * Polynomial.derivative G, by ring⟩
lemma b12lok_quot_key {R : Type*} [CommRing R] (L P dP Q dQ Y dY E dE c f0 f1 f2 f3 f4 : R)
    (hP : P = Q * Y - E) (hdP : dP = dQ * Y + Q * dY - dE)
    (h : L * (dP * Q - P * dQ) ^ 2 =
      c * (f0 * Q ^ 4 + f1 * P * Q ^ 3 + f2 * P ^ 2 * Q ^ 2 + f3 * P ^ 3 * Q + f4 * P ^ 4)) :
    Q ^ 4 * (L * dY ^ 2 - c * (f0 + f1 * Y + f2 * Y ^ 2 + f3 * Y ^ 3 + f4 * Y ^ 4)) =
      L * (Q * dE - dQ * E) * (2 * Q ^ 2 * dY - (Q * dE - dQ * E)) -
        c * E * (f1 * Q ^ 3 + f2 * Q ^ 2 * (2 * P + E) +
          f3 * Q * (3 * P ^ 2 + 3 * P * E + E ^ 2) +
          f4 * (4 * P ^ 3 + 6 * P ^ 2 * E + 4 * P * E ^ 2 + E ^ 3)) := by
  subst hP hdP
  linear_combination h
theorem b12lok_quot {O : Type*} [CommRing O] [IsDomain O] (n k : ℕ) (hk : k ≤ 1)
    (c f0 f1 f2 f3 f4 : O) (L P Q Y : Polynomial O) (hQ0 : Q.coeff 0 ≠ 0)
    (hY : Polynomial.X ^ (n + 1) ∣ Q * Y - P) (hL : Polynomial.X ^ k ∣ L)
    (h : L * (Polynomial.derivative P * Q - P * Polynomial.derivative Q) ^ 2 =
      Polynomial.C c * (Polynomial.C f0 * Q ^ 4 + Polynomial.C f1 * P * Q ^ 3 +
        Polynomial.C f2 * P ^ 2 * Q ^ 2 + Polynomial.C f3 * P ^ 3 * Q +
        Polynomial.C f4 * P ^ 4)) :
    Polynomial.X ^ (n + k) ∣ L * (Polynomial.derivative Y) ^ 2 -
      Polynomial.C c * (Polynomial.C f0 + Polynomial.C f1 * Y + Polynomial.C f2 * Y ^ 2 +
        Polynomial.C f3 * Y ^ 3 + Polynomial.C f4 * Y ^ 4) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = Q * Y - P := ⟨_, rfl⟩
  rw [← hEdef] at hY
  have hP : P = Q * Y - E := by rw [hEdef]; ring
  have hdP : Polynomial.derivative P = Polynomial.derivative Q * Y +
      Q * Polynomial.derivative Y - Polynomial.derivative E := by
    rw [hEdef, Polynomial.derivative_sub, Polynomial.derivative_mul]; ring
  have key := b12lok_quot_key L P (Polynomial.derivative P) Q (Polynomial.derivative Q) Y
    (Polynomial.derivative Y) E (Polynomial.derivative E) (Polynomial.C c) (Polynomial.C f0)
    (Polynomial.C f1) (Polynomial.C f2) (Polynomial.C f3) (Polynomial.C f4) hP hdP h
  have hT : Polynomial.X ^ n ∣ Q * Polynomial.derivative E - Polynomial.derivative Q * E :=
    dvd_sub (Dvd.dvd.mul_left (b12lok_dvd_deriv n E hY) _)
      (Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hY) _)
  have h1 : Polynomial.X ^ (n + k) ∣
      L * (Q * Polynomial.derivative E - Polynomial.derivative Q * E) := by
    rw [pow_add, mul_comm L]; exact mul_dvd_mul hT hL
  have h2 : Polynomial.X ^ (n + k) ∣ Polynomial.C c * E :=
    Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans hY) _
  have hall : Polynomial.X ^ (n + k) ∣ Q ^ 4 * (L * (Polynomial.derivative Y) ^ 2 -
      Polynomial.C c * (Polynomial.C f0 + Polynomial.C f1 * Y + Polynomial.C f2 * Y ^ 2 +
        Polynomial.C f3 * Y ^ 3 + Polynomial.C f4 * Y ^ 4)) := by
    rw [key]
    exact dvd_sub (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_right h2 _)
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left (n + k) ?_ hall
  intro hX
  exact hQ0 (Polynomial.X_dvd_iff.mp (Polynomial.prime_X.dvd_of_dvd_pow hX))
lemma b12lok_integ {K : Type*} [Field K] [CharZero K] (n : ℕ) (D : Polynomial K)
    (h0 : D.coeff 0 = 0) (h : Polynomial.X ^ n ∣ Polynomial.derivative D) :
    Polynomial.X ^ (n + 1) ∣ D := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  rcases d with _ | d
  · exact h0
  · have h1 := h d (by omega)
    rw [Polynomial.coeff_derivative] at h1
    have h2 : ((d : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    exact (mul_eq_zero.mp h1).resolve_right h2
lemma b12lok_term1 {O K : Type*} [CommRing O] [Field K] (ι : O →+* K) (x : O) (n : ℕ)
    (hn : IsUnit (n : O)) : ∃ y : O, ι x / (n : K) = ι y := by
  obtain ⟨u, hu⟩ := hn
  refine ⟨x * ↑u⁻¹, ?_⟩
  have h1 : (n : K) * ι (↑u⁻¹ : O) = 1 := by
    rw [← map_natCast ι, ← hu, ← map_mul, Units.mul_inv, map_one]
  have hn0 : (n : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rw [div_eq_iff hn0, map_mul]
  linear_combination (-(ι x)) * h1
lemma b12lok_sumint {O K : Type*} [CommRing O] [Field K] (ι : O →+* K) (s : Finset ℕ)
    (t : ℕ → K) (h : ∀ j ∈ s, ∃ y : O, t j = ι y) : ∃ y : O, ∑ j ∈ s, t j = ι y := by
  refine Finset.sum_induction t (fun x => ∃ y : O, x = ι y) ?_ ⟨0, (map_zero ι).symm⟩ h
  rintro a b ⟨y1, rfl⟩ ⟨y2, rfl⟩
  exact ⟨y1 + y2, (map_add ι y1 y2).symm⟩
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_refl_eval {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) (hQ : Q.natDegree ≤ p)
    (x : K) (hx : x ≠ 0) :
    (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j).eval x =
      x ^ p * Q.eval x⁻¹ := by
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (n := p + 1) (by omega),
    Finset.mul_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_range_reflect (fun j => Q.coeff (p - j) * x ^ j) (p + 1)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [show p + 1 - 1 - j = p - j by omega, show p - (p - j) = j by omega,
    pow_sub₀ x hx (by omega : j ≤ p), inv_pow]
  ring
lemma b12lok_refl_XD_coeff {K : Type*} [Field K] (Q : Polynomial K) (m : ℕ) :
    (Polynomial.X * Polynomial.derivative Q).coeff m = Q.coeff m * m := by
  rcases m with _ | m
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring
lemma b12lok_refl_deriv {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) :
    Polynomial.X * Polynomial.derivative
        (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j) =
      Polynomial.C (p : K) *
          (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j) -
        ∑ j ∈ range (p + 1), Polynomial.C ((Polynomial.X * Polynomial.derivative Q).coeff (p - j)) *
          Polynomial.X ^ j := by
  ext m
  simp only [b12lok_refl_XD_coeff, b12lok_sumX_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  split_ifs with hm
  · rw [Nat.cast_sub (by omega)]
    ring
  · simp
lemma b12lok_refl_deval {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) (hQ : Q.natDegree ≤ p)
    (x : K) (hx : x ≠ 0) :
    x * (Polynomial.derivative
        (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j)).eval x =
      x ^ p * ((p : K) * Q.eval x⁻¹ - x⁻¹ * (Polynomial.derivative Q).eval x⁻¹) := by
  have hXD : (Polynomial.X * Polynomial.derivative Q).natDegree ≤ p := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [b12lok_refl_XD_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have e := congrArg (Polynomial.eval x) (b12lok_refl_deriv p Q)
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, b12lok_refl_eval p Q hQ x hx,
    b12lok_refl_eval p _ hXD x hx, Polynomial.eval_mul, Polynomial.eval_X] at e
  rw [e]
  ring
theorem b12lok_reflK {K : Type*} [Field K] [CharZero K] (p : ℕ)
    (c e0 e1 e2 e3 f0 f1 f2 f3 f4 : K) (A B : Polynomial K)
    (hA : A.natDegree ≤ p) (hB : B.natDegree ≤ p)
    (h : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
        (Polynomial.C e3 * Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X ^ 2 +
          Polynomial.C e1 * Polynomial.X + Polynomial.C e0) =
      Polynomial.C c * (Polynomial.C f0 * B ^ 4 + Polynomial.C f1 * A * B ^ 3 +
        Polynomial.C f2 * A ^ 2 * B ^ 2 + Polynomial.C f3 * A ^ 3 * B + Polynomial.C f4 * A ^ 4))
    (At Bt : Polynomial K)
    (hAt : At = ∑ j ∈ range (p + 1), Polynomial.C (A.coeff (p - j)) * Polynomial.X ^ j)
    (hBt : Bt = ∑ j ∈ range (p + 1), Polynomial.C (B.coeff (p - j)) * Polynomial.X ^ j) :
    Polynomial.X * (Polynomial.C e3 + Polynomial.C e2 * Polynomial.X +
        Polynomial.C e1 * Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X ^ 3) *
        (Polynomial.derivative At * Bt - At * Polynomial.derivative Bt) ^ 2 =
      Polynomial.C c * (Polynomial.C f0 * Bt ^ 4 + Polynomial.C f1 * At * Bt ^ 3 +
        Polynomial.C f2 * At ^ 2 * Bt ^ 2 + Polynomial.C f3 * At ^ 3 * Bt +
        Polynomial.C f4 * At ^ 4) := by
  have : Infinite K := CharZero.infinite K
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : Set.Infinite ({0}ᶜ : Set K) := (Set.finite_singleton (0 : K)).infinite_compl
  refine hinf.mono (fun x hx => ?_)
  have hx0 : x ≠ 0 := hx
  show _ = _
  have eA := b12lok_refl_eval p A hA x hx0
  have eB := b12lok_refl_eval p B hB x hx0
  have dA := b12lok_refl_deval p A hA x hx0
  have dB := b12lok_refl_deval p B hB x hx0
  rw [← hAt] at eA dA
  rw [← hBt] at eB dB
  have hh := congrArg (Polynomial.eval x⁻¹) h
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hh ⊢
  generalize x⁻¹ = y at eA eB dA dB hh hxy
  generalize x ^ p = P at eA eB dA dB
  generalize (Polynomial.derivative At).eval x = u at dA ⊢
  generalize (Polynomial.derivative Bt).eval x = v at dB ⊢
  generalize At.eval x = Ax at eA ⊢
  generalize Bt.eval x = Bx at eB ⊢
  generalize A.eval y = α at eA dA hh
  generalize B.eval y = β at eB dB hh
  generalize (Polynomial.derivative A).eval y = α' at dA hh
  generalize (Polynomial.derivative B).eval y = β' at dB hh
  subst eA eB
  have hD : u * (P * β) - P * α * v = -(P ^ 2 * y ^ 2 * (α' * β - α * β')) := by
    apply mul_left_cancel₀ hx0
    linear_combination (P * β) * dA - (P * α) * dB + P ^ 2 * y * (α' * β - α * β') * hxy
  rw [hD]
  linear_combination P ^ 4 * hh + P ^ 4 * (α' * β - α * β') ^ 2 *
    (e3 * y ^ 3 + e2 * y ^ 2 * (x * y + 1) + e1 * y * (x ^ 2 * y ^ 2 + x * y + 1) +
      e0 * (x ^ 3 * y ^ 3 + x ^ 2 * y ^ 2 + x * y + 1)) * hxy
theorem b12lok_refl {O : Type*} [CommRing O] [IsDomain O] [CharZero O] (p : ℕ)
    (c e0 e1 e2 e3 f0 f1 f2 f3 f4 : O) (A B : Polynomial O)
    (hA : A.natDegree ≤ p) (hB : B.natDegree ≤ p)
    (h : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
        (Polynomial.C e3 * Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X ^ 2 +
          Polynomial.C e1 * Polynomial.X + Polynomial.C e0) =
      Polynomial.C c * (Polynomial.C f0 * B ^ 4 + Polynomial.C f1 * A * B ^ 3 +
        Polynomial.C f2 * A ^ 2 * B ^ 2 + Polynomial.C f3 * A ^ 3 * B + Polynomial.C f4 * A ^ 4))
    (At Bt : Polynomial O)
    (hAt : At = ∑ j ∈ range (p + 1), Polynomial.C (A.coeff (p - j)) * Polynomial.X ^ j)
    (hBt : Bt = ∑ j ∈ range (p + 1), Polynomial.C (B.coeff (p - j)) * Polynomial.X ^ j) :
    Polynomial.X * (Polynomial.C e3 + Polynomial.C e2 * Polynomial.X +
        Polynomial.C e1 * Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X ^ 3) *
        (Polynomial.derivative At * Bt - At * Polynomial.derivative Bt) ^ 2 =
      Polynomial.C c * (Polynomial.C f0 * Bt ^ 4 + Polynomial.C f1 * At * Bt ^ 3 +
        Polynomial.C f2 * At ^ 2 * Bt ^ 2 + Polynomial.C f3 * At ^ 3 * Bt +
        Polynomial.C f4 * At ^ 4) := by
  obtain ⟨ι, hι⟩ : ∃ ι : O →+* FractionRing O, ι = algebraMap O (FractionRing O) := ⟨_, rfl⟩
  have hinj : Function.Injective ι := by rw [hι]; exact IsFractionRing.injective O _
  apply Polynomial.map_injective ι hinj
  have hm := congrArg (Polynomial.map ι) h
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, ← Polynomial.derivative_map] at hm ⊢
  refine b12lok_reflK p (ι c) (ι e0) (ι e1) (ι e2) (ι e3) (ι f0) (ι f1) (ι f2) (ι f3) (ι f4)
    (A.map ι) (B.map ι) (Polynomial.natDegree_map_le.trans hA)
    (Polynomial.natDegree_map_le.trans hB) hm (At.map ι) (Bt.map ι) ?_ ?_
  · rw [hAt, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_map]
  · rw [hBt, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_map]
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
theorem b12lok_Mcoeff {K : Type*} [Field K] (N : ℕ) (g : ℕ → K) (Λ : Polynomial K)
    (hΛ : Λ = ∑ j ∈ range (N + 1), Polynomial.C (g j / (2 * (j : K) + 1)) * Polynomial.X ^ j)
    (k : ℕ) (hk : k ≤ N + 1) :
    (Polynomial.X * Λ ^ 2).coeff k = ∑ j ∈ range k,
      g j * g (k - 1 - j) / ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) := by
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, pow_two, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    dsimp only
    rw [hΛ, b12lok_sumX_coeff, b12lok_sumX_coeff, if_pos (by omega), if_pos (by omega),
      show k + 1 - 1 - j = k - j by omega, div_mul_div_comm]
theorem b12lok_lem1 {K : Type*} [Field K] [CharZero K] (N : ℕ) (g : ℕ → K) (F Λ G : Polynomial K)
    (hΛ : Λ = ∑ j ∈ range (N + 1), Polynomial.C (g j / (2 * (j : K) + 1)) * Polynomial.X ^ j)
    (hG : G = ∑ j ∈ range (N + 1), Polynomial.C (g j) * Polynomial.X ^ j)
    (hGF : Polynomial.X ^ (N + 1) ∣ G ^ 2 * F - 1) :
    Polynomial.X ^ (N + 2) ∣ Polynomial.X * F * (Polynomial.derivative (Polynomial.X * Λ ^ 2)) ^ 2 -
      Polynomial.X * Λ ^ 2 := by
  have key : Λ + Polynomial.C 2 * (Polynomial.X * Polynomial.derivative Λ) = G := by
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hG, b12lok_sumX_coeff]
    rcases n with _ | k
    · rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, hΛ, b12lok_sumX_coeff]
      simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hΛ]
      simp only [b12lok_sumX_coeff]
      split_ifs with h1
      · have hne : ((2 * (k + 1) + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hne ⊢
        field_simp
        ring
      · simp
  have hM' : Polynomial.derivative (Polynomial.X * Λ ^ 2) = Λ * G := by
    rw [← key, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sq]
    ring
  rw [hM']
  have e : Polynomial.X * F * (Λ * G) ^ 2 - Polynomial.X * Λ ^ 2 =
      (Polynomial.X * Λ ^ 2) * (G ^ 2 * F - 1) := by ring
  rw [e, show N + 2 = 1 + (N + 1) by omega, pow_add, pow_one]
  exact mul_dvd_mul (dvd_mul_right Polynomial.X _) hGF
lemma b12lok_low_split {K : Type*} [Field K] (n : ℕ) (Θ : Polynomial K) (hΘ0 : Θ.coeff 0 = 0)
    (hne : ¬ Polynomial.X ^ (n + 1) ∣ Θ) :
    ∃ s : ℕ, ∃ T : Polynomial K, s + 1 ≤ n ∧ Θ = Polynomial.X ^ (s + 1) * T ∧
      T.coeff 0 ≠ 0 ∧ T.coeff 0 = Θ.coeff (s + 1) := by
  rw [Polynomial.X_pow_dvd_iff] at hne
  push Not at hne
  obtain ⟨d, hd, hdne⟩ := hne
  have hex : ∃ r, Θ.coeff r ≠ 0 := ⟨d, hdne⟩
  classical
  set r := Nat.find hex with hr
  have hrne : Θ.coeff r ≠ 0 := Nat.find_spec hex
  have hrd : r ≤ d := Nat.find_min' hex hdne
  have hlt : ∀ i < r, Θ.coeff i = 0 := by
    intro i hi
    by_contra hc
    exact Nat.find_min hex hi hc
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hrne
    exact hrne hΘ0
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hdvd : Polynomial.X ^ r ∣ Θ := (Polynomial.X_pow_dvd_iff).2 hlt
  obtain ⟨T, hT⟩ := hdvd
  have hT0 : T.coeff 0 = Θ.coeff r := by
    rw [hT, ← Polynomial.coeff_X_pow_mul T r 0, zero_add]
  refine ⟨s, T, by omega, ?_, ?_, ?_⟩
  · rw [hT, hs]
  · rw [hT0]; exact hrne
  · rw [hT0, hs]
lemma b12lok_low_deriv {K : Type*} [Field K] (s : ℕ) (T : Polynomial K) :
    Polynomial.derivative (Polynomial.X ^ (s + 1) * T) =
      Polynomial.X ^ s * (Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T) := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
  ring
lemma b12lok_low_coeff {K : Type*} [Field K] (k : ℕ) (A : Polynomial K) :
    (Polynomial.X ^ k * A).coeff k = A.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_X_pow_mul A k 0, zero_add]
theorem b12lok_low {K : Type*} [Field K] [CharZero K] (n : ℕ) (c : K) (hc : c ≠ 0)
    (F H Θ : Polynomial K) (hF : F.coeff 0 = 1) (hH : H.coeff 0 = 1) (hΘ0 : Θ.coeff 0 = 0)
    (hne : ¬ Polynomial.X ^ (n + 1) ∣ Θ)
    (h : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C c * Θ * H) :
    Θ.coeff 1 = c := by
  obtain ⟨s, T, hsn, hT, hT0, hT0'⟩ := b12lok_low_split n Θ hΘ0 hne
  have hF' : F.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hF]
  have hH' : H.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hH]
  have hT' : T.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hT0
  set U := Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T with hU
  have hd : Polynomial.derivative Θ = Polynomial.X ^ s * U := by
    rw [hT, b12lok_low_deriv]
  have hc0 := (Polynomial.X_pow_dvd_iff.1 h) (s + 1) (by omega)
  have hsplit : Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 - Polynomial.C c * Θ * H =
      Polynomial.X ^ (s + 1) * (Polynomial.X ^ s * (F * U ^ 2) - Polynomial.C c * T * H) := by
    rw [hd, hT]; ring
  rw [hsplit, b12lok_low_coeff] at hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, hF', hH', hU, Polynomial.eval_add] at hc0
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, zero_mul, add_zero, mul_one] at hc0
    have : T.eval 0 * (T.eval 0 - c) = 0 := by linear_combination hc0
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hT'
    · rw [← hT0', Polynomial.coeff_zero_eq_eval_zero]; linear_combination h1
  · have : (0 : K) ^ s = 0 := zero_pow (by omega)
    rw [this] at hc0
    simp only [zero_mul, zero_sub, mul_one, neg_eq_zero, mul_eq_zero] at hc0
    rcases hc0 with h1 | h1
    · exact absurd h1 hc
    · exact absurd h1 hT'
theorem b12lok_uniq {K : Type*} [Field K] [CharZero K] (n : ℕ) (F P Q : Polynomial K)
    (hF : F.coeff 0 = 1) (hP0 : P.coeff 0 = 0) (hP1 : P.coeff 1 = 1) (hQ0 : Q.coeff 0 = 0)
    (hQ1 : Q.coeff 1 = 1)
    (hP : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P)
    (hQ : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) :
    Polynomial.X ^ (n + 1) ∣ P - Q := by
  by_contra hne
  have hD0 : (P - Q).coeff 0 = 0 := by rw [Polynomial.coeff_sub, hP0, hQ0, sub_self]
  obtain ⟨s, T, hsn, hT, hT0, -⟩ := b12lok_low_split n (P - Q) hD0 hne
  have hF' : F.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hF]
  have hT' : T.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hT0
  have hP' : (Polynomial.derivative P).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hP1]; simp
  have hQ' : (Polynomial.derivative Q).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hQ1]; simp
  set U := Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T with hU
  have hd : Polynomial.derivative P - Polynomial.derivative Q = Polynomial.X ^ s * U := by
    rw [← Polynomial.derivative_sub, hT, b12lok_low_deriv]
  have hsub := dvd_sub hP hQ
  have hc0 := (Polynomial.X_pow_dvd_iff.1 hsub) (s + 1) (by omega)
  have hsplit : Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P -
      (Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) =
      Polynomial.X ^ (s + 1) *
        (F * U * (Polynomial.derivative P + Polynomial.derivative Q) - T) := by
    have e1 : Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P -
        (Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) =
        Polynomial.X * F * (Polynomial.derivative P - Polynomial.derivative Q) *
          (Polynomial.derivative P + Polynomial.derivative Q) - (P - Q) := by ring
    rw [e1, hd, hT]; ring
  rw [hsplit, b12lok_low_coeff] at hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, hF', hU, hP', hQ', zero_mul, add_zero, one_mul] at hc0
  have h2 : ((2 * s + 1 : ℕ) : K) * T.eval 0 = 0 := by
    push_cast; linear_combination hc0
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (2 * s)))
  · exact hT' h3
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_cast (K : Type*) [Field K] (j : ℕ) : (2 * (j : K) + 1) = ((2 * j + 1 : ℕ) : K) := by
  push_cast; ring
lemma b12lok_sumint2 {O K : Type*} [CommRing O] [Field K] (ι : O →+* K) (c : O) (s : Finset ℕ)
    (t : ℕ → K) (h : ∀ j ∈ s, ∃ y : O, t j = ι (c * y)) : ∃ y : O, ∑ j ∈ s, t j = ι (c * y) := by
  refine Finset.sum_induction t (fun x => ∃ y : O, x = ι (c * y)) ?_
    ⟨0, by rw [mul_zero, map_zero]⟩ h
  rintro a b ⟨y1, rfl⟩ ⟨y2, rfl⟩
  exact ⟨y1 + y2, by rw [mul_add, map_add]⟩
theorem b12lok_mu {O K : Type*} [CommRing O] [Field K] [CharZero K] (ι : O →+* K)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) (g : ℕ → O) :
    (∀ k, k ≤ m → ∃ y : O, ∑ j ∈ range k, ι (g j) * ι (g (k - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) = ι y) ∧
    (∀ k, k < p → ∃ y : O, (p : K) * ∑ j ∈ range k, ι (g j) * ι (g (k - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) = ι y) ∧
    (∃ y : O, (p : K) ^ 2 * ∑ j ∈ range p, ι (g j) * ι (g (p - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((p - 1 - j : ℕ) : K) + 1)) = ι (g m ^ 2 + (p : O) ^ 2 * y)) := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hU : ∀ j, 2 * j + 1 < 2 * p → 2 * j + 1 ≠ p → IsUnit ((2 * j + 1 : ℕ) : O) :=
    fun j h1 h2 => b12lok_oddUnit p hloc hnu _ (by omega) h1 h2
  have hT1 : ∀ (x : O) (j : ℕ), 2 * j + 1 < 2 * p → 2 * j + 1 ≠ p →
      ∃ y : O, ι x / (2 * (j : K) + 1) = ι y := by
    intro x j h1 h2
    rw [b12lok_cast K j]; exact b12lok_term1 ι x _ (hU j h1 h2)
  have hT2 : ∀ (x : O) (j j' : ℕ), 2 * j + 1 < 2 * p → 2 * j + 1 ≠ p → 2 * j' + 1 < 2 * p →
      2 * j' + 1 ≠ p → ∃ y : O, ι x / ((2 * (j : K) + 1) * (2 * (j' : K) + 1)) = ι y := by
    intro x j j' h1 h2 h3 h4
    obtain ⟨y1, hy1⟩ := hT1 x j h1 h2
    obtain ⟨y2, hy2⟩ := hT1 y1 j' h3 h4
    exact ⟨y2, by rw [← div_div, hy1, hy2]⟩
  have hpm : 2 * (m : K) + 1 = (p : K) := by rw [b12lok_cast K m, ← hm]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    refine b12lok_sumint ι _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    beta_reduce
    rw [← map_mul]
    exact hT2 _ j (k - 1 - j) (by omega) (by omega) (by omega) (by omega)
  · intro k hk
    rw [Finset.mul_sum]
    refine b12lok_sumint ι _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    beta_reduce
    rw [← map_mul]
    by_cases h1 : 2 * j + 1 = p
    · have e1 : 2 * (j : K) + 1 = (p : K) := by rw [b12lok_cast K j, h1]
      rw [e1, ← mul_div_assoc, mul_div_mul_left _ _ hpK]
      exact hT1 _ (k - 1 - j) (by omega) (by omega)
    · by_cases h2 : 2 * (k - 1 - j) + 1 = p
      · have e2 : 2 * ((k - 1 - j : ℕ) : K) + 1 = (p : K) := by
          rw [b12lok_cast K (k - 1 - j), h2]
        rw [e2, mul_comm (2 * (j : K) + 1), ← mul_div_assoc, mul_div_mul_left _ _ hpK]
        exact hT1 _ j (by omega) h1
      · rw [← mul_div_assoc, ← map_natCast ι p, ← map_mul]
        exact hT2 _ j (k - 1 - j) (by omega) h1 (by omega) h2
  · have hmem : m ∈ range p := by rw [Finset.mem_range]; omega
    obtain ⟨y, hy⟩ := b12lok_sumint ι ((range p).erase m) (fun j => ι (g j) * ι (g (p - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((p - 1 - j : ℕ) : K) + 1))) (fun j hj => by
      rw [Finset.mem_erase, Finset.mem_range] at hj
      beta_reduce
      rw [← map_mul]
      exact hT2 _ j (p - 1 - j) (by omega) (by omega) (by omega) (by omega))
    beta_reduce at hy
    refine ⟨y, ?_⟩
    rw [← Finset.add_sum_erase _ _ hmem, hy, show p - 1 - m = m by omega, hpm]
    rw [map_add, map_mul, map_pow, map_pow, map_natCast]
    field_simp
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
theorem b12lok_L1K {O K : Type*} [CommRing O] [IsDomain O] [Field K] [CharZero K]
    (ι : O →+* K) (hinj : Function.Injective ι)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (F : Polynomial O) (hF0 : F.coeff 0 = 1) (G : PowerSeries O)
    (hG0 : PowerSeries.constantCoeff G = 1) (hG : G ^ 2 * (F : PowerSeries O) = 1)
    (la lb : O) (hll : la * lb = p)
    (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (hne : ¬ Polynomial.X ^ (p + 1) ∣ Θ)
    (hD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C (la ^ 2) * Θ * F.comp Θ) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff m G) ^ 2 - Θ.coeff p * lb ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → O, g = fun j => PowerSeries.coeff j G := ⟨_, rfl⟩
  have hg0 : g 0 = 1 := by
    rw [hg]; show PowerSeries.coeff 0 G = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
  have hGt := b12lok_trunc G F 1 p (by rw [map_one]; exact hG)
  obtain ⟨Fk, hFk⟩ : ∃ Fk : Polynomial K, Fk = F.map ι := ⟨_, rfl⟩
  obtain ⟨Gk, hGk⟩ : ∃ Gk : Polynomial K,
      Gk = ∑ j ∈ range (p + 1), Polynomial.C (ι (g j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hGF : Polynomial.X ^ (p + 1) ∣ Gk ^ 2 * Fk - 1 := by
    rw [hGk, hFk, hg]
    convert Polynomial.map_dvd ι hGt using 1
    · simp only [Polynomial.map_pow, Polynomial.map_X]
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
        Polynomial.map_C, Polynomial.map_X, map_one, Polynomial.C_1, Polynomial.map_one]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Polynomial K, Λ = ∑ j ∈ range (p + 1),
      Polynomial.C (ι (g j) / (2 * (j : K) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Polynomial K, M = Polynomial.X * Λ ^ 2 := ⟨_, rfl⟩
  have hL1 : Polynomial.X ^ (p + 1) ∣ Polynomial.X * Fk * (Polynomial.derivative M) ^ 2 - M := by
    have h1 := b12lok_lem1 p (fun j => ι (g j)) Fk Λ Gk hΛ hGk hGF
    rw [← hM] at h1
    exact (pow_dvd_pow Polynomial.X (by omega : p + 1 ≤ p + 2)).trans h1
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → K, μ = fun k => ∑ j ∈ range k, ι (g j) * ι (g (k - 1 - j)) /
      ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) := ⟨_, rfl⟩
  have hMc : ∀ k, k ≤ p + 1 → M.coeff k = μ k := by
    intro k hk; rw [hM, hμ]; exact b12lok_Mcoeff p (fun j => ι (g j)) Λ hΛ k hk
  obtain ⟨hmu1, hmu2, hmu3⟩ := b12lok_mu ι p hp5 m hm hloc hnu g
  have hμ0 : μ 0 = 0 := by rw [hμ]; simp
  have hμ1 : μ 1 = 1 := by rw [hμ]; simp [hg0]
  have hM0 : M.coeff 0 = 0 := by rw [hMc 0 (by omega), hμ0]
  have hM1 : M.coeff 1 = 1 := by rw [hMc 1 (by omega), hμ1]
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlk : ι la * ι lb = (p : K) := by rw [← map_mul, hll, map_natCast]
  have hla0 : ι la ≠ 0 := by
    intro h; rw [h, zero_mul] at hlk; exact hpne hlk.symm
  have hπ20 : ι la ^ 2 ≠ 0 := pow_ne_zero 2 hla0
  have hF0k : Fk.coeff 0 = 1 := by rw [hFk, Polynomial.coeff_map, hF0, map_one]
  obtain ⟨Θk, hΘk⟩ : ∃ Θk : Polynomial K, Θk = Θ.map ι := ⟨_, rfl⟩
  have hΘk0 : Θk.coeff 0 = 0 := by rw [hΘk, Polynomial.coeff_map, hΘ0, map_zero]
  have hnek : ¬ Polynomial.X ^ (p + 1) ∣ Θk := by
    intro h; apply hne
    rw [Polynomial.X_pow_dvd_iff] at h ⊢
    intro d hd
    have h1 := h d hd
    rw [hΘk, Polynomial.coeff_map] at h1
    exact hinj (by rw [h1, map_zero])
  obtain ⟨H, hH⟩ : ∃ H : Polynomial K, H = Fk.comp Θk := ⟨_, rfl⟩
  have hDk : Polynomial.X ^ (p + 1) ∣ Polynomial.X * Fk * (Polynomial.derivative Θk) ^ 2 -
      Polynomial.C (ι la ^ 2) * Θk * H := by
    rw [hH, hFk, hΘk]
    convert Polynomial.map_dvd ι hD using 1
    · simp only [Polynomial.map_pow, Polynomial.map_X]
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_comp, Polynomial.derivative_map, map_pow]
  have hXΘ : Polynomial.X ∣ Θk := Polynomial.X_dvd_iff.mpr hΘk0
  have hH0 : H.coeff 0 = 1 := by
    rw [hH, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero Θk, hΘk0, ← Polynomial.coeff_zero_eq_eval_zero, hF0k]
  have hθ1 : Θk.coeff 1 = ι la ^ 2 :=
    b12lok_low p (ι la ^ 2) hπ20 Fk H Θk hF0k hH0 hΘk0 hnek hDk
  have hL1c : Polynomial.X ^ (p + 1) ∣
      Θk * H * ((Polynomial.derivative M).comp Θk) ^ 2 - M.comp Θk := by
    have h1 := b12lok_comp_dvd hL1 hXΘ
    have e : (Polynomial.X * Fk * (Polynomial.derivative M) ^ 2 - M).comp Θk =
        Θk * H * ((Polynomial.derivative M).comp Θk) ^ 2 - M.comp Θk := by
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      rw [hH]
    rwa [e] at h1
  obtain ⟨Kp, hK⟩ : ∃ Kp : Polynomial K, Kp = Polynomial.C ((ι la ^ 2)⁻¹) * M.comp Θk :=
    ⟨_, rfl⟩
  have hcc : Polynomial.C ((ι la ^ 2)⁻¹) * Polynomial.C (ι la ^ 2) = (1 : Polynomial K) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hπ20, Polynomial.C_1]
  have hKD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * Fk * (Polynomial.derivative Kp) ^ 2 - Kp := by
    obtain ⟨R1, hR1⟩ := hDk
    obtain ⟨R2, hR2⟩ := hL1c
    refine ⟨Polynomial.C ((ι la ^ 2)⁻¹) * R2 +
      Polynomial.C ((ι la ^ 2)⁻¹) ^ 2 * ((Polynomial.derivative M).comp Θk) ^ 2 * R1, ?_⟩
    rw [hK, Polynomial.derivative_C_mul, Polynomial.derivative_comp]
    linear_combination Polynomial.C ((ι la ^ 2)⁻¹) ^ 2 *
        ((Polynomial.derivative M).comp Θk) ^ 2 * hR1 +
      Polynomial.C ((ι la ^ 2)⁻¹) * hR2 +
      Polynomial.C ((ι la ^ 2)⁻¹) * Θk * H * ((Polynomial.derivative M).comp Θk) ^ 2 * hcc
  have hK0 : Kp.coeff 0 = 0 := by
    rw [hK, Polynomial.coeff_C_mul, b12lok_compcoeff M Θk hΘk0 0]; simp [hM0]
  have hK1 : Kp.coeff 1 = 1 := by
    rw [hK, Polynomial.coeff_C_mul, b12lok_compcoeff M Θk hΘk0 1, Finset.sum_range_succ,
      Finset.sum_range_one, hM0, hM1, pow_one, hθ1, zero_mul, zero_add, one_mul]
    exact inv_mul_cancel₀ hπ20
  have huniq := b12lok_uniq p Fk Kp M hF0k hK0 hK1 hM0 hM1 hKD hL1
  have hcompp : (M.comp Θk).coeff p = ι la ^ 2 * μ p := by
    have h2 := (Polynomial.X_pow_dvd_iff.mp huniq) p (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero, hK, Polynomial.coeff_C_mul, hMc p (by omega)] at h2
    rw [← h2, ← mul_assoc, mul_inv_cancel₀ hπ20, one_mul]
  have hsum : ∑ k ∈ range (p + 1), μ k * ι ((Θ ^ k).coeff p) = ι la ^ 2 * μ p := by
    rw [← hcompp, b12lok_compcoeff M Θk hΘk0 p]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [hMc k (by omega), hΘk, ← Polynomial.map_pow, Polynomial.coeff_map]
  have e : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
  simp only [hμ0, hμ1, zero_mul, add_zero, one_mul, zero_add, pow_one] at hsum
  obtain ⟨Z, hZ⟩ := b12lok_sumint2 ι ((p : O) ^ 2) (range (p - 1))
    (fun i => μ (i + 1 + 1) * ι ((Θ ^ (i + 1 + 1)).coeff p)) (fun i hi => by
      rw [Finset.mem_range] at hi
      beta_reduce
      obtain ⟨w, hw⟩ := b12lok_powcoeff p Θ hΘ0 hΘi (i + 1 + 1) (by omega)
      rw [hw]
      rcases le_or_gt (i + 1 + 1) m with h | h
      · obtain ⟨y, hy⟩ := hmu1 (i + 1 + 1) h
        have hy' : μ (i + 1 + 1) = ι y := by rw [hμ]; exact hy
        rw [hy', ← map_mul]
        exact ⟨y * (p : O) ^ i * w, by congr 1; ring⟩
      · rcases lt_or_eq_of_le (show i + 1 + 1 ≤ p by omega) with h' | h'
        · obtain ⟨y, hy⟩ := hmu2 (i + 1 + 1) h'
          have hy' : (p : K) * μ (i + 1 + 1) = ι y := by rw [hμ]; exact hy
          obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          subst hj
          have e1 : μ (j + 1 + 1 + 1) * ι ((p : O) ^ (j + 1 + 1 + 1) * w) =
              ((p : K) * μ (j + 1 + 1 + 1)) * ι ((p : O) ^ (j + 2) * w) := by
            rw [show (p : O) ^ (j + 1 + 1 + 1) * w = (p : O) * ((p : O) ^ (j + 2) * w) by ring,
              map_mul, map_natCast]
            ring
          rw [e1, hy', ← map_mul]
          exact ⟨y * (p : O) ^ j * w, by congr 1; ring⟩
        · obtain ⟨Y, hY⟩ := hmu3
          have hY' : (p : K) ^ 2 * μ p = ι (g m ^ 2 + (p : O) ^ 2 * Y) := by rw [hμ]; exact hY
          rw [h']
          obtain ⟨j, hj⟩ : ∃ j, p = j + 4 := ⟨p - 4, by omega⟩
          have e1 : μ p * ι ((p : O) ^ p * w) =
              ((p : K) ^ 2 * μ p) * ι ((p : O) ^ (j + 2) * w) := by
            rw [show (p : O) ^ p * w = (p : O) ^ 2 * ((p : O) ^ (j + 2) * w) by
                rw [← mul_assoc, ← pow_add, show 2 + (j + 2) = p by omega],
              map_mul, map_pow, map_natCast]
            ring
          rw [e1, hY', ← map_mul]
          exact ⟨(g m ^ 2 + (p : O) ^ 2 * Y) * (p : O) ^ j * w, by congr 1; ring⟩)
  beta_reduce at hZ
  rw [hZ] at hsum
  obtain ⟨Y, hY⟩ := hmu3
  have hY' : (p : K) ^ 2 * μ p = ι (g m ^ 2 + (p : O) ^ 2 * Y) := by rw [hμ]; exact hY
  have hO : lb ^ 2 * Θ.coeff p + lb ^ 2 * ((p : O) ^ 2 * Z) = g m ^ 2 + (p : O) ^ 2 * Y := by
    apply hinj
    simp only [map_add, map_mul, map_pow, map_natCast] at hsum hY' ⊢
    linear_combination (ι lb) ^ 2 * hsum + hY' + μ p * (ι la * ι lb + (p : K)) * hlk
  have hgm : g m = PowerSeries.coeff m G := by rw [hg]
  rw [hgm] at hO
  exact ⟨lb ^ 2 * Z - Y, by linear_combination -hO⟩
theorem b12lok_L1 {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (F : Polynomial O) (hF0 : F.coeff 0 = 1) (G : PowerSeries O)
    (hG0 : PowerSeries.constantCoeff G = 1) (hG : G ^ 2 * (F : PowerSeries O) = 1)
    (la lb : O) (hll : la * lb = p)
    (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (hne : ¬ Polynomial.X ^ (p + 1) ∣ Θ)
    (hD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C (la ^ 2) * Θ * F.comp Θ) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff m G) ^ 2 - Θ.coeff p * lb ^ 2 :=
  b12lok_L1K (algebraMap O (FractionRing O)) (IsFractionRing.injective O (FractionRing O))
    p hp5 m hm hloc hnu F hF0 G hG0 hG la lb hll Θ hΘ0 hΘi hne hD
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_mulcoeff {R : Type*} [CommRing R] (P Q : Polynomial R) (i : ℕ) :
    (P * Q).coeff i = P.coeff 0 * Q.coeff i +
      ∑ a ∈ range i, P.coeff (a + 1) * Q.coeff (i - (a + 1)) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b),
    Finset.sum_range_succ', Nat.sub_zero, add_comm]
theorem b12lok_L1app {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (b2 b4 b6 i4 : O) (hi4 : 4 * i4 = 1) (q : Polynomial O)
    (hq : q = 4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
      Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6)
    (F : Polynomial O) (hF : F = 1 + Polynomial.C (i4 * b2) * Polynomial.X +
      Polynomial.C (2 * i4 * b4) * Polynomial.X ^ 2 + Polynomial.C (i4 * b6) * Polynomial.X ^ 3)
    (G : PowerSeries O) (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (F : PowerSeries O) = 1)
    (la lb : O) (hll : la * lb = p) (hlb : IsUnit lb)
    (A B : Polynomial O) (hAdeg : A.natDegree ≤ p) (hAp : IsUnit (A.coeff p))
    (hAi : ∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i)
    (hBdeg : B.natDegree ≤ p - 1) (hB0 : IsUnit (B.coeff 0))
    (hBi : ∀ i, 0 < i → (p : O) ∣ B.coeff i)
    (hDGL : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 * q =
      Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2 * A ^ 2 * B ^ 2 +
        Polynomial.C (2 * b4) * A * B ^ 3 + Polynomial.C b6 * B ^ 4)) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff m G) ^ 2 * A.coeff p - B.coeff 0 * lb ^ 2 := by
  have h4 : (Polynomial.C (4 : O)) = 4 := map_ofNat Polynomial.C 4
  have hBp : B.coeff p = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨At, hAt⟩ : ∃ At : Polynomial O, At = ∑ j ∈ range (p + 1),
      Polynomial.C (A.coeff (p - j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ Bt : Polynomial O, Bt = ∑ j ∈ range (p + 1),
      Polynomial.C (B.coeff (p - j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hAtc : ∀ j, j ≤ p → At.coeff j = A.coeff (p - j) := by
    intro j hj; rw [hAt, b12lok_sumX_coeff, if_pos (by omega)]
  have hBtc : ∀ j, j ≤ p → Bt.coeff j = B.coeff (p - j) := by
    intro j hj; rw [hBt, b12lok_sumX_coeff, if_pos (by omega)]
  have hrefl := b12lok_refl p (la ^ 2) b6 (2 * b4) b2 4 b6 (2 * b4) b2 4 0 A B hAdeg
    (hBdeg.trans (Nat.sub_le p 1)) (by
      rw [hq] at hDGL
      rw [h4, Polynomial.C_0]
      linear_combination hDGL) At Bt hAt hBt
  obtain ⟨u, hu⟩ : ∃ u : O, u * A.coeff p = 1 := by
    obtain ⟨v, hv⟩ := hAp; exact ⟨↑v⁻¹, by rw [← hv, Units.inv_mul]⟩
  have hAt0 : At.coeff 0 = A.coeff p := by rw [hAtc 0 (by omega), Nat.sub_zero]
  obtain ⟨V, hV⟩ := b12lok_inv At u (by rw [hAt0]; exact hu) p
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Polynomial O, Θ = Bt * V := ⟨_, rfl⟩
  have hdiv : Polynomial.X ^ (p + 1) ∣ At * Θ - Bt := by
    rw [hΘ, show At * (Bt * V) - Bt = Bt * (At * V - 1) by ring]
    exact Dvd.dvd.mul_left hV Bt
  have hcoef : ∀ i, i ≤ p → (At * Θ).coeff i = Bt.coeff i := by
    intro i hi
    have h1 := (Polynomial.X_pow_dvd_iff.mp hdiv) i (by omega)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h1
  have hApu : A.coeff p ≠ 0 := hAp.ne_zero
  have hΘ0 : Θ.coeff 0 = 0 := by
    have h := hcoef 0 (by omega)
    rw [Polynomial.mul_coeff_zero, hAt0, hBtc 0 (by omega), Nat.sub_zero, hBp] at h
    exact (mul_eq_zero.mp h).resolve_left hApu
  have hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i := by
    intro i hi1 hi2
    have h := hcoef i (by omega)
    rw [b12lok_mulcoeff, hAt0, hBtc i (by omega)] at h
    have hs : (p : O) ∣ ∑ a ∈ range i, At.coeff (a + 1) * Θ.coeff (i - (a + 1)) := by
      refine Finset.dvd_sum (fun a ha => ?_)
      rw [Finset.mem_range] at ha
      rw [hAtc (a + 1) (by omega)]
      exact Dvd.dvd.mul_right (hAi _ (by omega) (by omega)) _
    have h2 : (p : O) ∣ A.coeff p * Θ.coeff i := by
      have e : A.coeff p * Θ.coeff i = B.coeff (p - i) -
          ∑ a ∈ range i, At.coeff (a + 1) * Θ.coeff (i - (a + 1)) := by rw [← h]; ring
      rw [e]; exact dvd_sub (hBi _ (by omega)) hs
    have e2 : Θ.coeff i = u * (A.coeff p * Θ.coeff i) := by rw [← mul_assoc, hu, one_mul]
    rw [e2]; exact Dvd.dvd.mul_left h2 u
  have hΘp : (p : O) ^ 2 ∣ A.coeff p * Θ.coeff p - B.coeff 0 := by
    have h := hcoef p le_rfl
    rw [b12lok_mulcoeff, hAt0, hBtc p le_rfl, Nat.sub_self] at h
    have hs : (p : O) ^ 2 ∣ ∑ a ∈ range p, At.coeff (a + 1) * Θ.coeff (p - (a + 1)) := by
      refine Finset.dvd_sum (fun a ha => ?_)
      rw [Finset.mem_range] at ha
      rcases lt_or_eq_of_le (show a + 1 ≤ p by omega) with h1 | h1
      · rw [pow_two]
        refine mul_dvd_mul ?_ (hΘi _ (by omega) (by omega))
        rw [hAtc (a + 1) (by omega)]; exact hAi _ (by omega) (by omega)
      · rw [h1, Nat.sub_self, hΘ0, mul_zero]; exact dvd_zero _
    have e : A.coeff p * Θ.coeff p - B.coeff 0 =
        -(∑ a ∈ range p, At.coeff (a + 1) * Θ.coeff (p - (a + 1))) := by rw [← h]; ring
    rw [e]; exact (dvd_neg).mpr hs
  have hne : ¬ Polynomial.X ^ (p + 1) ∣ Θ := by
    intro hX
    have h0 := (Polynomial.X_pow_dvd_iff.mp hX) p (by omega)
    rw [h0, mul_zero, zero_sub] at hΘp
    apply hnu
    have h1 : (p : O) ∣ B.coeff 0 :=
      (dvd_neg).mp ((dvd_pow_self (p : O) two_ne_zero).trans hΘp)
    exact isUnit_of_dvd_unit h1 hB0
  have hq1 := b12lok_quot p 1 le_rfl (la ^ 2) 0 4 b2 (2 * b4) b6
    (Polynomial.X * (Polynomial.C 4 + Polynomial.C b2 * Polynomial.X +
      Polynomial.C (2 * b4) * Polynomial.X ^ 2 + Polynomial.C b6 * Polynomial.X ^ 3))
    Bt At Θ (by rw [hAt0]; exact hApu) hdiv (by rw [pow_one]; exact dvd_mul_right _ _)
    (by linear_combination hrefl)
  have hD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C (la ^ 2) * Θ * F.comp Θ := by
    have hC4 : Polynomial.C i4 * Polynomial.C 4 = (1 : Polynomial O) := by
      rw [← Polynomial.C_mul, mul_comm, hi4, Polynomial.C_1]
    have e : Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C (la ^ 2) * Θ * F.comp Θ = Polynomial.C i4 *
        (Polynomial.X * (Polynomial.C 4 + Polynomial.C b2 * Polynomial.X +
          Polynomial.C (2 * b4) * Polynomial.X ^ 2 + Polynomial.C b6 * Polynomial.X ^ 3) *
          (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C (la ^ 2) * (Polynomial.C 0 + Polynomial.C 4 * Θ + Polynomial.C b2 * Θ ^ 2 +
          Polynomial.C (2 * b4) * Θ ^ 3 + Polynomial.C b6 * Θ ^ 4)) := by
      rw [hF]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.one_comp, Polynomial.pow_comp]
      simp only [Polynomial.C_mul, Polynomial.C_0]
      linear_combination (-(Polynomial.X * (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C (la ^ 2) * Θ)) * hC4
    rw [e]; exact Dvd.dvd.mul_left hq1 _
  have hF0 : F.coeff 0 = 1 := by rw [hF]; simp
  have hL := b12lok_L1 p hp5 m hm hloc hnu F hF0 G hG0 hG la lb hll Θ hΘ0 hΘi hne hD
  have e : (PowerSeries.coeff m G) ^ 2 * A.coeff p - B.coeff 0 * lb ^ 2 =
      A.coeff p * ((PowerSeries.coeff m G) ^ 2 - Θ.coeff p * lb ^ 2) +
        lb ^ 2 * (A.coeff p * Θ.coeff p - B.coeff 0) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hL _) (Dvd.dvd.mul_left hΘp _)
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_sqrtinv {O : Type*} [CommRing O] (Q : Polynomial O) (hQ0 : Q.coeff 0 = 1)
    (v : O) (hv : 2 * v = 1) (N : ℕ) :
    ∃ Φ : Polynomial O, Φ.coeff 0 = 1 ∧ Polynomial.X ^ (N + 1) ∣ Φ ^ 2 * Q - 1 := by
  induction N with
  | zero =>
    refine ⟨1, Polynomial.coeff_one_zero, ?_⟩
    rw [zero_add, pow_one, one_pow, one_mul, Polynomial.X_dvd_iff, Polynomial.coeff_sub, hQ0,
      Polynomial.coeff_one_zero, sub_self]
  | succ N ih =>
    obtain ⟨Φ, h0, T, hT⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c : O, c = v * T.coeff 0 := ⟨_, rfl⟩
    refine ⟨Φ - Polynomial.C c * Polynomial.X ^ (N + 1), ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega),
        mul_zero, sub_zero, h0]
    · have hc2 : Polynomial.C (2 * c) = 2 * Polynomial.C c := by
        rw [Polynomial.C_mul, map_ofNat Polynomial.C 2]
      have e : (Φ - Polynomial.C c * Polynomial.X ^ (N + 1)) ^ 2 * Q - 1 =
          Polynomial.X ^ (N + 1) * (T - Polynomial.C (2 * c) * (Φ * Q) +
            Polynomial.C c ^ 2 * Polynomial.X ^ (N + 1) * Q) := by
        linear_combination hT + Polynomial.X ^ (N + 1) * Φ * Q * hc2
      have hW : Polynomial.X ∣ T - Polynomial.C (2 * c) * (Φ * Q) +
          Polynomial.C c ^ 2 * Polynomial.X ^ (N + 1) * Q := by
        rw [Polynomial.X_dvd_iff]
        subst hc
        simp [Polynomial.mul_coeff_zero, h0, hQ0]
        linear_combination (-(T.coeff 0)) * hv
      rw [e, pow_succ]
      exact mul_dvd_mul_left _ hW
lemma b12lok_antider {K : Type*} [Field K] [CharZero K] (N : ℕ) (d : ℕ → K) (P : Polynomial K)
    (hP : ∀ j, j < N + 1 → P.coeff j = d j) :
    Polynomial.X ^ (N + 1) ∣ Polynomial.derivative (Polynomial.X * ∑ j ∈ range (N + 1),
      Polynomial.C (d j / ((j : K) + 1)) * Polynomial.X ^ j) - P := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_X_mul,
    b12lok_sumX_coeff, if_pos hk, hP k hk]
  have h1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [div_mul_cancel₀ _ h1, sub_self]
theorem b12lok_L2K {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [Field K] [CharZero K]
    (ι : O →+* K) (hinj : Function.Injective ι)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (q : Polynomial O) (q0 : O) (hq0 : q.coeff 0 = q0) (hq0u : IsUnit q0)
    (H : PowerSeries O) (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : H ^ 2 * (q : PowerSeries O) = PowerSeries.C q0)
    (la lb : O) (hll : la * lb = p)
    (r0 : O) (hr0 : IsUnit (q.eval r0))
    (R : Polynomial O) (hR0 : R.coeff 0 = r0) (hRi : ∀ i, 0 < i → i < p → (p : O) ∣ R.coeff i)
    (hD : Polynomial.X ^ p ∣ (Polynomial.derivative R) ^ 2 * q -
      Polynomial.C (la ^ 2) * q.comp R) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff (p - 1) H) ^ 2 * q.eval r0 -
      q0 * (R.coeff p) ^ 2 * lb ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, p = N + 1 := ⟨p - 1, by omega⟩
  have hpN : p - 1 = N := by omega
  rw [hpN]
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpO : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → O, cc = fun j => PowerSeries.coeff j H := ⟨_, rfl⟩
  have hcc0 : cc 0 = 1 := by
    rw [hcc]; show PowerSeries.coeff 0 H = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hH0]
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Polynomial O,
      Ht = ∑ j ∈ range (N + 1), Polynomial.C (cc j) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hHq : Polynomial.X ^ p ∣ Ht ^ 2 * q - Polynomial.C q0 := by
    rw [hN, hHt, hcc]; exact b12lok_trunc H q q0 N hH
  have hHt0 : Ht.coeff 0 = 1 := by rw [hHt, b12lok_sumX_coeff, if_pos (by omega), hcc0]
  obtain ⟨w, hw⟩ : ∃ w : O, q.eval r0 * w = 1 := by
    obtain ⟨v, hv⟩ := hr0; exact ⟨↑v⁻¹, by rw [← hv, Units.mul_inv]⟩
  obtain ⟨v2, hv2⟩ : ∃ v : O, 2 * v = 1 := by
    have h2 := b12lok_natUnit p hloc hnu 2 (by
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    obtain ⟨v, hv⟩ := h2
    exact ⟨↑v⁻¹, by rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, ← hv, Units.mul_inv]⟩
  obtain ⟨Qs, hQs⟩ : ∃ Qs : Polynomial O,
      Qs = Polynomial.C w * q.comp (Polynomial.X + Polynomial.C r0) := ⟨_, rfl⟩
  have hQs0 : Qs.coeff 0 = 1 := by
    rw [hQs, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [mul_comm, hw]
  obtain ⟨Φ, hΦ0, hΦ⟩ := b12lok_sqrtinv Qs hQs0 v2 hv2 N
  rw [← hN] at hΦ
  obtain ⟨S, hS⟩ : ∃ S : Polynomial O, S = R - Polynomial.C r0 := ⟨_, rfl⟩
  have hS0 : S.coeff 0 = 0 := by
    rw [hS, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hR0, sub_self]
  have hXS : Polynomial.X ∣ S := Polynomial.X_dvd_iff.mpr hS0
  have hSi : ∀ i, 0 < i → S.coeff i = R.coeff i := by
    intro i hi; rw [hS, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero]
  have hSi' : ∀ i, 0 < i → i < p → (p : O) ∣ S.coeff i := by
    intro i h1 h2; rw [hSi i h1]; exact hRi i h1 h2
  have hΦS : Polynomial.X ^ p ∣ (Φ.comp S) ^ 2 * (Polynomial.C w * q.comp R) - 1 := by
    have h1 := b12lok_comp_dvd hΦ hXS
    have e : (Φ ^ 2 * Qs - 1).comp S = (Φ.comp S) ^ 2 * (Polynomial.C w * q.comp R) - 1 := by
      rw [hQs, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.one_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, hS, sub_add_cancel]
    rwa [e] at h1
  obtain ⟨f, hf⟩ : ∃ f : Polynomial O, f = Polynomial.derivative R * Φ.comp S := ⟨_, rfl⟩
  have hwC : Polynomial.C (q.eval r0) * Polynomial.C w = (1 : Polynomial O) := by
    rw [← Polynomial.C_mul, hw, Polynomial.C_1]
  have hq0ne : q.coeff 0 ≠ 0 := by rw [hq0]; exact hq0u.ne_zero
  have hf2 : Polynomial.X ^ p ∣ f ^ 2 * Polynomial.C q0 -
      Polynomial.C (la ^ 2 * q.eval r0) * Ht ^ 2 := by
    have hall : Polynomial.X ^ p ∣ q * (f ^ 2 * Polynomial.C q0 -
        Polynomial.C (la ^ 2 * q.eval r0) * Ht ^ 2) := by
      have e : q * (f ^ 2 * Polynomial.C q0 - Polynomial.C (la ^ 2 * q.eval r0) * Ht ^ 2) =
          Polynomial.C q0 * (Φ.comp S) ^ 2 * ((Polynomial.derivative R) ^ 2 * q -
            Polynomial.C (la ^ 2) * q.comp R) +
          Polynomial.C (la ^ 2 * q0 * q.eval r0) *
            ((Φ.comp S) ^ 2 * (Polynomial.C w * q.comp R) - 1) -
          Polynomial.C (la ^ 2 * q.eval r0) * (Ht ^ 2 * q - Polynomial.C q0) := by
        rw [hf]
        simp only [Polynomial.C_mul]
        linear_combination (-(Polynomial.C q0 * Polynomial.C (la ^ 2) * (Φ.comp S) ^ 2 *
          q.comp R)) * hwC
      rw [e]
      exact dvd_sub (dvd_add (Dvd.dvd.mul_left hD _) (Dvd.dvd.mul_left hΦS _))
        (Dvd.dvd.mul_left hHq _)
    refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left p ?_ hall
    intro hX; exact hq0ne (Polynomial.X_dvd_iff.mp hX)
  obtain ⟨a, ha⟩ : ∃ a : O, a = R.coeff 1 := ⟨_, rfl⟩
  have hf0 : f.coeff 0 = a := by
    rw [hf, Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero (Φ.comp S),
      Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero S, hS0,
      ← Polynomial.coeff_zero_eq_eval_zero, hΦ0, Polynomial.coeff_derivative, ha]
    simp
  have hc2 : a ^ 2 * q0 = la ^ 2 * q.eval r0 := by
    have h1 := (Polynomial.X_pow_dvd_iff.mp hf2) 0 (by omega)
    simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, sq,
      hf0, hHt0] at h1
    linear_combination h1
  have hla0 : la ≠ 0 := by intro h; rw [h, zero_mul] at hll; exact hpO hll.symm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at hc2
    have h1 : la ^ 2 * q.eval r0 = 0 := by rw [← hc2]; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hla0 (pow_eq_zero_iff (by norm_num) |>.mp h2)
    · exact hr0.ne_zero h2
  have hfa : Polynomial.X ^ p ∣ f - Polynomial.C a * Ht := by
    have h1 : Polynomial.X ^ p ∣ (f - Polynomial.C a * Ht) * (f + Polynomial.C a * Ht) := by
      obtain ⟨z, hz⟩ := hq0u
      have hzz : Polynomial.C (↑z⁻¹ : O) * Polynomial.C q0 = (1 : Polynomial O) := by
        rw [← Polynomial.C_mul, ← hz, Units.inv_mul, Polynomial.C_1]
      have e : (f - Polynomial.C a * Ht) * (f + Polynomial.C a * Ht) =
          Polynomial.C (↑z⁻¹ : O) * (f ^ 2 * Polynomial.C q0 -
            Polynomial.C (la ^ 2 * q.eval r0) * Ht ^ 2) := by
        rw [← hc2]
        simp only [Polynomial.C_mul, Polynomial.C_pow]
        linear_combination (-(f ^ 2 - Polynomial.C a ^ 2 * Ht ^ 2)) * hzz
      rw [e]; exact Dvd.dvd.mul_left hf2 _
    refine Polynomial.prime_X.pow_dvd_of_dvd_mul_right p ?_ h1
    intro hX
    have h2 := Polynomial.X_dvd_iff.mp hX
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hf0, hHt0, mul_one] at h2
    have h3 : (2 : O) * a = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact two_ne_zero h4
    · exact ha0 h4
  obtain ⟨l2, hl2⟩ : ∃ l2 : Polynomial K, l2 = Polynomial.X * ∑ j ∈ range (N + 1),
      Polynomial.C (ι (Φ.coeff j) / ((j : K) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l1 : Polynomial K, l1 = Polynomial.X * ∑ j ∈ range (N + 1),
      Polynomial.C (ι (cc j) / ((j : K) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hA2 : Polynomial.X ^ p ∣ Polynomial.derivative l2 - Φ.map ι := by
    rw [hl2, hN]
    exact b12lok_antider N (fun j => ι (Φ.coeff j)) (Φ.map ι)
      (fun j _ => Polynomial.coeff_map _ _)
  have hA1 : Polynomial.X ^ p ∣ Polynomial.derivative l1 - Ht.map ι := by
    rw [hl1, hN]
    exact b12lok_antider N (fun j => ι (cc j)) (Ht.map ι)
      (fun j hj => by rw [Polynomial.coeff_map, hHt, b12lok_sumX_coeff, if_pos hj])
  obtain ⟨Sk, hSk⟩ : ∃ Sk : Polynomial K, Sk = S.map ι := ⟨_, rfl⟩
  have hSk0 : Sk.coeff 0 = 0 := by rw [hSk, Polynomial.coeff_map, hS0, map_zero]
  have hXSk : Polynomial.X ∣ Sk := Polynomial.X_dvd_iff.mpr hSk0
  have hdSk : Polynomial.derivative Sk = (Polynomial.derivative R).map ι := by
    rw [hSk, hS, Polynomial.derivative_map, Polynomial.derivative_sub, Polynomial.derivative_C,
      sub_zero]
  have hfK : Polynomial.X ^ p ∣ (f - Polynomial.C a * Ht).map ι := by
    have h1 := Polynomial.map_dvd ι hfa
    rwa [Polynomial.map_pow, Polynomial.map_X] at h1
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Polynomial K, Dp = l2.comp Sk - Polynomial.C (ι a) * l1 := ⟨_, rfl⟩
  have hDd : Polynomial.X ^ p ∣ Polynomial.derivative Dp := by
    have e : Polynomial.derivative Dp =
        (Polynomial.derivative l2 - Φ.map ι).comp Sk * Polynomial.derivative Sk -
          Polynomial.C (ι a) * (Polynomial.derivative l1 - Ht.map ι) +
          (f - Polynomial.C a * Ht).map ι := by
      rw [hDp, hf]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_comp,
        Polynomial.derivative_C_mul, Polynomial.sub_comp, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_comp]
      rw [← hSk, ← hdSk]
      ring
    rw [e]
    exact dvd_add (dvd_sub (Dvd.dvd.mul_right (b12lok_comp_dvd hA2 hXSk) _)
      (Dvd.dvd.mul_left hA1 _)) hfK
  have hDp0 : Dp.coeff 0 = 0 := by
    rw [hDp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, b12lok_compcoeff l2 Sk hSk0 0, hl1, hl2]
    simp
  have hDp1 := (Polynomial.X_pow_dvd_iff.mp (b12lok_integ p Dp hDp0 hDd)) p (by omega)
  rw [hDp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_zero] at hDp1
  have hl1p : l1.coeff p = ι (cc N) / (p : K) := by
    rw [hl1, hN, Polynomial.coeff_X_mul, b12lok_sumX_coeff, if_pos (by omega)]
    push_cast; ring
  have hl2c : ∀ k, k < N + 1 → l2.coeff (k + 1) = ι (Φ.coeff k) / ((k : K) + 1) := by
    intro k hk; rw [hl2, Polynomial.coeff_X_mul, b12lok_sumX_coeff, if_pos hk]
  have hl20 : l2.coeff 0 = 0 := by rw [hl2, Polynomial.coeff_X_mul_zero]
  have hl21 : l2.coeff 1 = 1 := by
    have h1 := hl2c 0 (by omega)
    simp only [hΦ0, map_one, Nat.cast_zero, zero_add, div_one] at h1
    exact h1
  have hSkp : ∀ k, (Sk ^ k).coeff p = ι ((S ^ k).coeff p) := by
    intro k; rw [hSk, ← Polynomial.map_pow, Polynomial.coeff_map]
  rw [b12lok_compcoeff l2 Sk hSk0 p, hl1p] at hDp1
  simp only [hSkp] at hDp1
  have e : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ'] at hDp1
  simp only [hl20, hl21, zero_add, zero_mul, add_zero, one_mul, pow_one] at hDp1
  obtain ⟨Z, hZ⟩ := b12lok_sumint2 ι ((p : O) ^ 2) (range (p - 1))
    (fun i => l2.coeff (i + 1 + 1) * ι ((S ^ (i + 1 + 1)).coeff p)) (fun i hi => by
      rw [Finset.mem_range] at hi
      beta_reduce
      obtain ⟨w, hw⟩ := b12lok_powcoeff p S hS0 hSi' (i + 1 + 1) (by omega)
      rw [hw, hl2c (i + 1) (by omega)]
      rcases lt_or_eq_of_le (show i + 1 + 1 ≤ p by omega) with h | h
      · have hu : IsUnit ((i + 1 + 1 : ℕ) : O) := b12lok_natUnit p hloc hnu _ (by
          intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
        obtain ⟨y, hy⟩ := b12lok_term1 ι (Φ.coeff (i + 1)) _ hu
        have e1 : ((i + 1 : ℕ) : K) + 1 = ((i + 1 + 1 : ℕ) : K) := by push_cast; ring
        rw [e1, hy, ← map_mul]
        exact ⟨y * (p : O) ^ i * w, by congr 1; ring⟩
      · have e1 : ((i + 1 : ℕ) : K) + 1 = (p : K) := by rw [← h]; push_cast; ring
        obtain ⟨j, hj⟩ : ∃ j, p = j + 3 := ⟨p - 3, by omega⟩
        have e2 : ι (Φ.coeff (i + 1)) / (((i + 1 : ℕ) : K) + 1) * ι ((p : O) ^ (i + 1 + 1) * w) =
            ι (Φ.coeff (i + 1)) * ι ((p : O) ^ (i + 1) * w) := by
          rw [e1, show (p : O) ^ (i + 1 + 1) * w = (p : O) * ((p : O) ^ (i + 1) * w) by ring,
            map_mul ι (p : O), map_natCast, ← mul_assoc, div_mul_cancel₀ _ hpK]
        rw [e2, ← map_mul]
        exact ⟨Φ.coeff (i + 1) * (p : O) ^ j * w, by
          congr 1; rw [show i + 1 = j + 2 by omega]; ring⟩)
  beta_reduce at hZ
  rw [hZ] at hDp1
  have hSp : S.coeff p = R.coeff p := hSi p (by omega)
  rw [hSp] at hDp1
  have hdiv : (p : K) * (ι a * (ι (cc N) / (p : K))) = ι a * ι (cc N) := by field_simp
  have hO : (p : O) * (R.coeff p + (p : O) ^ 2 * Z) = a * cc N := by
    apply hinj
    have h1 : (p : K) * (ι ((p : O) ^ 2 * Z) + ι (R.coeff p)) = ι a * ι (cc N) := by
      linear_combination (p : K) * hDp1 + hdiv
    simp only [map_mul, map_add, map_pow, map_natCast] at h1 ⊢
    linear_combination h1
  have hccN : cc N = PowerSeries.coeff N H := by rw [hcc]
  rw [hccN] at hO
  have h1 : (p : O) ^ 2 * ((PowerSeries.coeff N H) ^ 2 * q.eval r0 -
      q0 * (R.coeff p) ^ 2 * lb ^ 2) = (p : O) ^ 2 * (lb ^ 2 * q0 * Z *
        (2 * R.coeff p + (p : O) ^ 2 * Z) * (p : O) ^ 2) := by
    linear_combination (-(lb ^ 2 * (PowerSeries.coeff N H) ^ 2)) * hc2 +
      (-((PowerSeries.coeff N H) ^ 2 * q.eval r0 * ((p : O) + la * lb))) * hll +
      (-(lb ^ 2 * q0 * (a * PowerSeries.coeff N H + (p : O) * (R.coeff p + (p : O) ^ 2 * Z)))) * hO
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 hpO) h1
  rw [h2]
  exact Dvd.intro_left _ rfl
theorem b12lok_L2 {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (q : Polynomial O) (q0 : O) (hq0 : q.coeff 0 = q0) (hq0u : IsUnit q0)
    (H : PowerSeries O) (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : H ^ 2 * (q : PowerSeries O) = PowerSeries.C q0)
    (la lb : O) (hll : la * lb = p)
    (r0 : O) (hr0 : IsUnit (q.eval r0))
    (R : Polynomial O) (hR0 : R.coeff 0 = r0) (hRi : ∀ i, 0 < i → i < p → (p : O) ∣ R.coeff i)
    (hD : Polynomial.X ^ p ∣ (Polynomial.derivative R) ^ 2 * q -
      Polynomial.C (la ^ 2) * q.comp R) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff (p - 1) H) ^ 2 * q.eval r0 -
      q0 * (R.coeff p) ^ 2 * lb ^ 2 :=
  b12lok_L2K (algebraMap O (FractionRing O)) (IsFractionRing.injective O (FractionRing O))
    p hp5 hloc hnu q q0 hq0 hq0u H hH0 hH la lb hll r0 hr0 R hR0 hRi hD
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
theorem b12lok_L2app {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (b2 b4 b6 : O) (q : Polynomial O)
    (hq : q = 4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
      Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6)
    (t0 : O) (ht0 : IsUnit t0) (hb6 : b6 = t0 ^ 2)
    (H : PowerSeries O) (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : H ^ 2 * (q : PowerSeries O) = PowerSeries.C b6)
    (la lb : O) (hll : la * lb = p) (hlb : IsUnit lb)
    (A B : Polynomial O) (hAdeg : A.natDegree ≤ p) (hAp : IsUnit (A.coeff p))
    (hAi : ∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i)
    (hBdeg : B.natDegree ≤ p - 1) (hB0 : IsUnit (B.coeff 0))
    (hBi : ∀ i, 0 < i → (p : O) ∣ B.coeff i)
    (hDGL : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 * q =
      Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2 * A ^ 2 * B ^ 2 +
        Polynomial.C (2 * b4) * A * B ^ 3 + Polynomial.C b6 * B ^ 4))
    (qh : O) (hqh : qh = 4 * A.coeff 0 ^ 3 + b2 * A.coeff 0 ^ 2 * B.coeff 0 +
      2 * b4 * A.coeff 0 * B.coeff 0 ^ 2 + b6 * B.coeff 0 ^ 3) (hqhu : IsUnit qh) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff (p - 1) H) ^ 2 * qh -
      b6 * (A.coeff p) ^ 2 * B.coeff 0 * lb ^ 2 := by
  have h4 : (Polynomial.C (4 : O)) = 4 := map_ofNat Polynomial.C 4
  have hBp : B.coeff p = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨u, hu⟩ : ∃ u : O, u * B.coeff 0 = 1 := by
    obtain ⟨v, hv⟩ := hB0; exact ⟨↑v⁻¹, by rw [← hv, Units.inv_mul]⟩
  obtain ⟨V, hV⟩ := b12lok_inv B u hu p
  obtain ⟨R, hR⟩ : ∃ R : Polynomial O, R = A * V := ⟨_, rfl⟩
  have hdiv : Polynomial.X ^ (p + 1) ∣ B * R - A := by
    rw [hR, show B * (A * V) - A = A * (B * V - 1) by ring]
    exact Dvd.dvd.mul_left hV A
  have hcoef : ∀ i, i ≤ p → (B * R).coeff i = A.coeff i := by
    intro i hi
    have h1 := (Polynomial.X_pow_dvd_iff.mp hdiv) i (by omega)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h1
  have hR0 : R.coeff 0 = u * A.coeff 0 := by
    have h := hcoef 0 (by omega)
    rw [Polynomial.mul_coeff_zero] at h
    rw [← h, ← mul_assoc, hu, one_mul]
  have hRi : ∀ i, 0 < i → i < p → (p : O) ∣ R.coeff i := by
    intro i hi1 hi2
    have h := hcoef i (by omega)
    rw [b12lok_mulcoeff] at h
    have hs : (p : O) ∣ ∑ a ∈ range i, B.coeff (a + 1) * R.coeff (i - (a + 1)) :=
      Finset.dvd_sum (fun a _ => Dvd.dvd.mul_right (hBi _ (by omega)) _)
    have h2 : (p : O) ∣ B.coeff 0 * R.coeff i := by
      have e : B.coeff 0 * R.coeff i = A.coeff i -
          ∑ a ∈ range i, B.coeff (a + 1) * R.coeff (i - (a + 1)) := by rw [← h]; ring
      rw [e]; exact dvd_sub (hAi _ hi1 hi2) hs
    have e2 : R.coeff i = u * (B.coeff 0 * R.coeff i) := by rw [← mul_assoc, hu, one_mul]
    rw [e2]; exact Dvd.dvd.mul_left h2 u
  have hRp : (p : O) ^ 2 ∣ B.coeff 0 * R.coeff p - A.coeff p := by
    have h := hcoef p le_rfl
    rw [b12lok_mulcoeff] at h
    have hs : (p : O) ^ 2 ∣ ∑ a ∈ range p, B.coeff (a + 1) * R.coeff (p - (a + 1)) := by
      refine Finset.dvd_sum (fun a ha => ?_)
      rw [Finset.mem_range] at ha
      rcases lt_or_eq_of_le (show a + 1 ≤ p by omega) with h1 | h1
      · rw [pow_two]
        exact mul_dvd_mul (hBi _ (by omega)) (hRi _ (by omega) (by omega))
      · rw [h1, hBp, zero_mul]; exact dvd_zero _
    have e : B.coeff 0 * R.coeff p - A.coeff p =
        -(∑ a ∈ range p, B.coeff (a + 1) * R.coeff (p - (a + 1))) := by rw [← h]; ring
    rw [e]; exact (dvd_neg).mpr hs
  have hq1 := b12lok_quot p 0 (by norm_num) (la ^ 2) b6 (2 * b4) b2 4 0 q A B R hB0.ne_zero
    hdiv (by rw [pow_zero]; exact one_dvd _) (by
      rw [h4, Polynomial.C_0]
      linear_combination hDGL)
  have hD : Polynomial.X ^ p ∣ (Polynomial.derivative R) ^ 2 * q -
      Polynomial.C (la ^ 2) * q.comp R := by
    have e : (Polynomial.derivative R) ^ 2 * q - Polynomial.C (la ^ 2) * q.comp R =
        q * (Polynomial.derivative R) ^ 2 - Polynomial.C (la ^ 2) * (Polynomial.C b6 +
          Polynomial.C (2 * b4) * R + Polynomial.C b2 * R ^ 2 + Polynomial.C 4 * R ^ 3 +
          Polynomial.C 0 * R ^ 4) := by
      rw [hq, ← h4]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_0]
      ring
    rw [e]; exact hq1
  have hev : q.eval (u * A.coeff 0) = 4 * (u * A.coeff 0) ^ 3 + b2 * (u * A.coeff 0) ^ 2 +
      2 * b4 * (u * A.coeff 0) + b6 := by
    rw [hq, ← h4]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    try ring
  have hqr : qh = B.coeff 0 ^ 3 * q.eval (u * A.coeff 0) := by
    rw [hev, hqh]
    linear_combination (-(4 * A.coeff 0 ^ 3 * (1 + u * B.coeff 0 + (u * B.coeff 0) ^ 2) +
      b2 * A.coeff 0 ^ 2 * B.coeff 0 * (1 + u * B.coeff 0) + 2 * b4 * A.coeff 0 * B.coeff 0 ^ 2)) * hu
  have hr0u : IsUnit (q.eval (u * A.coeff 0)) := by
    rw [hqr] at hqhu; exact isUnit_of_mul_isUnit_right hqhu
  have hq0 : q.coeff 0 = b6 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hq, ← h4]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hb6u : IsUnit b6 := by rw [hb6]; exact ht0.pow 2
  have hL := b12lok_L2 p hp5 hloc hnu q b6 hq0 hb6u H hH0 hH la lb hll (u * A.coeff 0) hr0u R
    hR0 hRi hD
  have e : (PowerSeries.coeff (p - 1) H) ^ 2 * qh - b6 * (A.coeff p) ^ 2 * B.coeff 0 * lb ^ 2 =
      B.coeff 0 ^ 3 * ((PowerSeries.coeff (p - 1) H) ^ 2 * q.eval (u * A.coeff 0) -
        b6 * (R.coeff p) ^ 2 * lb ^ 2) +
      b6 * lb ^ 2 * B.coeff 0 * (B.coeff 0 * R.coeff p + A.coeff p) *
        (B.coeff 0 * R.coeff p - A.coeff p) := by
    rw [hqr]; ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hL _) (Dvd.dvd.mul_left hRp _)
end OMA.B12lok
end
section
open Polynomial
theorem b12br_unit {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (k : ℕ) (hk : ¬ p ∣ k) : ∃ w : B, (k : B) * w = 1 := by
  have hc : Nat.Coprime k (p ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hk))
  have h := Nat.gcd_eq_gcd_ab k (p ^ 2)
  rw [hc.gcd_eq_one] at h
  refine ⟨(Nat.gcdA k (p ^ 2) : B), ?_⟩
  have h' := congrArg (Int.cast : ℤ → B) h
  push_cast at h'
  linear_combination -h' - (Nat.gcdB k (p ^ 2) : B) * hpp
theorem b12br_unit_lt {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) (k : ℕ) (hk0 : 0 < k) (hkp : k < p) :
    ∃ w : B, (k : B) * w = 1 :=
  b12br_unit p hp hpp k (fun h => absurd (Nat.le_of_dvd hk0 h) (by omega))
theorem b12br_cancel_sq {B : Type*} [CommRing B] (k w x y : B) (hw : k * w = 1)
    (h : k ^ 2 * x = k ^ 2 * y) : x = y := by
  linear_combination w ^ 2 * h - (1 + k * w) * (x - y) * hw
theorem b12br_perturb {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) (u th a : ℕ → B) (κ : B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (ha1 : a 1 - 3 * a 0 = (p : B) * κ * (2 * a 1 - 11 * a 0))
    (ha : ∀ n : ℕ, n + 2 < p → ((n : B) + 2) ^ 2 * a (n + 2)
        - (11 * (n : B) ^ 2 + 33 * n + 25) * a (n + 1) - ((n : B) + 1) ^ 2 * a n
      = (p : B) * κ * (2 * ((n : B) + 2) * a (n + 2) - (22 * (n : B) + 33) * a (n + 1)
        - 2 * ((n : B) + 1) * a n)) :
    ∀ i : ℕ, i < p → a i = a 0 * (u i - (p : B) * κ * th i) := by
  have hp2 := hp.two_le
  have key : ∀ n : ℕ, n + 1 < p → a n = a 0 * (u n - (p : B) * κ * th n) ∧
      a (n + 1) = a 0 * (u (n + 1) - (p : B) * κ * th (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by rw [hu0, hth0]; ring, ?_⟩
      rw [hu1, hth1]
      linear_combination (1 + 2 * (p : B) * κ) * ha1 + (2 * κ ^ 2 * (2 * a 1 - 11 * a 0)) * hpp
    | succ n ih =>
      intro hn
      obtain ⟨h0, h1⟩ := ih (by omega)
      refine ⟨h1, ?_⟩
      show a (n + 2) = a 0 * (u (n + 2) - (p : B) * κ * th (n + 2))
      have hA := ha n (by omega)
      have hR := hrel n (by omega)
      have hU := hur n
      obtain ⟨w, hw⟩ := b12br_unit_lt p hp hpp (n + 2) (by omega) (by omega)
      push_cast at hw
      have t1 : ((n : B) + 2) ^ 2 * ((p : B) * a (n + 2))
          = ((n : B) + 2) ^ 2 * ((p : B) * a 0 * u (n + 2)) := by
        linear_combination (p : B) * hA + (p : B) * (11 * (n : B) ^ 2 + 33 * n + 25) * h1
          + (p : B) * ((n : B) + 1) ^ 2 * h0 - (p : B) * a 0 * hU
          - κ * (a 0 * ((n : B) + 1) ^ 2 * th n
            + a 0 * (11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1)
            + 2 * ((n : B) + 1) * a n + (22 * (n : B) + 33) * a (n + 1)
            - 2 * ((n : B) + 2) * a (n + 2)) * hpp
      have s1 := b12br_cancel_sq _ w _ _ hw t1
      have t2 : ((n : B) + 2) ^ 2 * a (n + 2)
          = ((n : B) + 2) ^ 2 * (a 0 * (u (n + 2) - (p : B) * κ * th (n + 2))) := by
        linear_combination hA + (11 * (n : B) ^ 2 + 33 * n + 25) * h1 + ((n : B) + 1) ^ 2 * h0
          - a 0 * hU + κ * a 0 * hR + 2 * ((n : B) + 2) * κ * s1
          - (p : B) * κ * (22 * (n : B) + 33) * h1 - (p : B) * κ * 2 * ((n : B) + 1) * h0
          + a 0 * κ ^ 2 * (2 * ((n : B) + 1) * th n + (22 * (n : B) + 33) * th (n + 1)) * hpp
      exact b12br_cancel_sq _ w _ _ hw t2
  intro i hi
  rcases i with _ | i
  · exact (key 0 (by omega)).1
  · exact (key i (by omega)).2
theorem b12br_coeff_theta {B : Type*} [CommRing B] (f : B[X]) (k : ℕ) :
    coeff (X * derivative f) k = (k : B) * coeff f k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring
theorem b12br_coeffL_add_two {B : Type*} [CommRing B] (f : B[X]) (i : ℕ) :
    coeff ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative f))
      - (11 * X + 2 * X ^ 2) * (X * derivative f) - (3 * X + X ^ 2) * f) (i + 2)
      = ((i : B) + 2) ^ 2 * coeff f (i + 2) - (11 * (i : B) ^ 2 + 33 * i + 25) * coeff f (i + 1)
        - ((i : B) + 1) ^ 2 * coeff f i := by
  have h2 : ∀ j : ℕ, coeff (X * derivative (X * derivative f)) j = (j : B) * ((j : B) * coeff f j) := by
    intro j; rw [b12br_coeff_theta, b12br_coeff_theta]
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative (X * derivative f) = T2 at h2 ⊢
  generalize X * derivative f = T1 at h1 ⊢
  have e : (1 - 11 * X - X ^ 2) * T2 - (11 * X + 2 * X ^ 2) * T1
      - (3 * X + X ^ 2) * f = T2 - 11 * (X * T2) - X * (X * T2) - 11 * (X * T1)
        - 2 * (X * (X * T1)) - 3 * (X * f) - X * (X * f) := by ring
  have hX2 : ∀ q : B[X], coeff (X * q) (i + 2) = coeff q (i + 1) := fun q => coeff_X_mul q (i + 1)
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX2, coeff_X_mul, h1, h2]
  push_cast
  ring
theorem b12br_coeffL_one {B : Type*} [CommRing B] (f : B[X]) :
    coeff ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative f))
      - (11 * X + 2 * X ^ 2) * (X * derivative f) - (3 * X + X ^ 2) * f) 1
      = coeff f 1 - 3 * coeff f 0 := by
  have h2 : ∀ j : ℕ, coeff (X * derivative (X * derivative f)) j = (j : B) * ((j : B) * coeff f j) := by
    intro j; rw [b12br_coeff_theta, b12br_coeff_theta]
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative (X * derivative f) = T2 at h2 ⊢
  generalize X * derivative f = T1 at h1 ⊢
  have e : (1 - 11 * X - X ^ 2) * T2 - (11 * X + 2 * X ^ 2) * T1
      - (3 * X + X ^ 2) * f = T2 - 11 * (X * T2) - X * (X * T2) - 11 * (X * T1)
        - 2 * (X * (X * T1)) - 3 * (X * f) - X * (X * f) := by ring
  have hX1 : ∀ q : B[X], coeff (X * q) 1 = coeff q 0 := fun q => coeff_X_mul q 0
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX1, coeff_X_mul_zero, h1, h2]
  push_cast
  ring
theorem b12br_coeffL'_add_two {B : Type*} [CommRing B] (f : B[X]) (i : ℕ) :
    coeff (2 * (1 - 11 * X - X ^ 2) * (X * derivative f) - (11 * X + 2 * X ^ 2) * f) (i + 2)
      = 2 * ((i : B) + 2) * coeff f (i + 2) - (22 * (i : B) + 33) * coeff f (i + 1)
        - 2 * ((i : B) + 1) * coeff f i := by
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative f = T1 at h1 ⊢
  have e : 2 * (1 - 11 * X - X ^ 2) * T1 - (11 * X + 2 * X ^ 2) * f
      = 2 * T1 - 22 * (X * T1) - 2 * (X * (X * T1)) - 11 * (X * f) - 2 * (X * (X * f)) := by ring
  have hX2 : ∀ q : B[X], coeff (X * q) (i + 2) = coeff q (i + 1) := fun q => coeff_X_mul q (i + 1)
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX2, coeff_X_mul, h1]
  push_cast
  ring
theorem b12br_coeffL'_one {B : Type*} [CommRing B] (f : B[X]) :
    coeff (2 * (1 - 11 * X - X ^ 2) * (X * derivative f) - (11 * X + 2 * X ^ 2) * f) 1
      = 2 * coeff f 1 - 11 * coeff f 0 := by
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative f = T1 at h1 ⊢
  have e : 2 * (1 - 11 * X - X ^ 2) * T1 - (11 * X + 2 * X ^ 2) * f
      = 2 * T1 - 22 * (X * T1) - 2 * (X * (X * T1)) - 11 * (X * f) - 2 * (X * (X * f)) := by ring
  have hX1 : ∀ q : B[X], coeff (X * q) 1 = coeff q 0 := fun q => coeff_X_mul q 0
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX1, coeff_X_mul_zero, h1]
  push_cast
  ring
end
section
theorem b12br_cert1 {S : Type*} [CommRing S] (s x g gx gxx gs gss gsx : S)
    (cxx cx c0 csx cs css kss ks k0 : S)
    (h_cxx : cxx = -20*x^2 - 220*x + 20)
    (h_cx : cx = -24*x^2 - 44*x - 16)
    (h_c0 : c0 = 0)
    (h_csx : csx = 32*x^2 + 352*x - 32)
    (h_cs : cs = 48*x^2 + 64*x)
    (h_css : css = 16*x^2 - 112*x)
    (h_kss : kss = 16*x^2 - 12*x)
    (h_ks : ks = 48*x^2 - 36*x)
    (h_k0 : k0 = 36*x^2 - 27*x)
    (hQ : g ^ 2 * (s^3*x^2 + 2*s^2*x^2 + 2*s^2*x + s*x^2 + 6*s*x + s + 4) = 4)
    (r1 : 8 * gx = -(2*s^3*x^2 + 4*s^2*x^2 + 2*s^2*x + 2*s*x^2 + 6*s*x) * g ^ 3)
    (r2 : 8 * gs = -(3*s^3*x^2 + 4*s^2*x^2 + 4*s^2*x + s*x^2 + 6*s*x + s) * g ^ 3)
    (r3 : 8 * gxx = -((4*s^3*x^2 + 8*s^2*x^2 + 2*s^2*x + 4*s*x^2 + 6*s*x) * g ^ 3 + (2*s^3*x^2 + 4*s^2*x^2 + 2*s^2*x + 2*s*x^2 + 6*s*x) * (3 * g ^ 2 * gx)))
    (r4 : 8 * gss = -((9*s^3*x^2 + 8*s^2*x^2 + 8*s^2*x + s*x^2 + 6*s*x + s) * g ^ 3 + (3*s^3*x^2 + 4*s^2*x^2 + 4*s^2*x + s*x^2 + 6*s*x + s) * (3 * g ^ 2 * gs)))
    (r5 : 8 * gsx = -((6*s^3*x^2 + 8*s^2*x^2 + 4*s^2*x + 2*s*x^2 + 6*s*x) * g ^ 3 + (2*s^3*x^2 + 4*s^2*x^2 + 2*s^2*x + 2*s*x^2 + 6*s*x) * (3 * g ^ 2 * gs))) :
    16 * (cxx * gxx + cx * gx + c0 * g + csx * gsx + cs * gs + css * gss + s * (kss * gss + ks * gs + k0 * g)) = 0 := by
  subst h_cxx h_cx h_c0 h_csx h_cs h_css h_kss h_ks h_k0
  linear_combination (30*g^2*s^3*x^4 + 330*g^2*s^3*x^3 - 30*g^2*s^3*x^2 + 60*g^2*s^2*x^4 + 690*g^2*s^2*x^3 + 270*g^2*s^2*x^2 - 30*g^2*s^2*x + 30*g^2*s*x^4 + 420*g^2*s*x^3 + 960*g^2*s*x^2 - 90*g^2*s*x - 48*x^2 - 88*x - 32) * r1
    + (-36*g^2*s^4*x^4 + 27*g^2*s^4*x^3 - 132*g^2*s^3*x^4 - 288*g^2*s^3*x^3 + 84*g^2*s^3*x^2 - 156*g^2*s^2*x^4 - 879*g^2*s^2*x^3 - 54*g^2*s^2*x^2 + 57*g^2*s^2*x - 60*g^2*s*x^4 - 660*g^2*s*x^3 - 1044*g^2*s*x^2 + 228*g^2*s*x + 96*s*x^2 - 72*s*x + 96*x^2 + 128*x) * r2
    + (-40*x^2 - 440*x + 40) * r3
    + (32*s*x^2 - 24*s*x + 32*x^2 - 224*x) * r4
    + (64*x^2 + 704*x - 64) * r5
    + (108*g^3*s^4*x^4 - 81*g^3*s^4*x^3 + 264*g^3*s^3*x^4 + 186*g^3*s^3*x^3 - 138*g^3*s^3*x^2 + 156*g^3*s^2*x^4 + 279*g^3*s^2*x^3 + 54*g^3*s^2*x^2 - 57*g^3*s^2*x - 144*g*s*x^2 + 108*g*s*x) * hQ
theorem b12br_cert2 {S : Type*} [CommRing S] (s x g gx gxx gs gss gsx : S)
    (css kxx kx k0 ksx ks kss : S)
    (h_css : css = 4*x - 3)
    (h_kxx : kxx = -5*x^2 - 55*x + 5)
    (h_kx : kx = -8*x^2 - 33*x - 2)
    (h_k0 : k0 = 4*x^2 + x - 3)
    (h_ksx : ksx = 2*x^2 + 22*x - 2)
    (h_ks : ks = 16*x^2 + 21*x - 6)
    (h_kss : kss = 7*x^2 + 5*x - 3)
    (hQ : g ^ 2 * (4*s^3*x + s^2*x^2 + 6*s^2*x + s^2 + 2*s*x + 2*s + 1) = 1)
    (r1 : 2 * gx = -(4*s^3*x + 2*s^2*x^2 + 6*s^2*x + 2*s*x) * g ^ 3)
    (r2 : 2 * gs = -(12*s^3*x + 2*s^2*x^2 + 12*s^2*x + 2*s^2 + 2*s*x + 2*s) * g ^ 3)
    (r3 : 2 * gxx = -((4*s^3*x + 4*s^2*x^2 + 6*s^2*x + 2*s*x) * g ^ 3 + (4*s^3*x + 2*s^2*x^2 + 6*s^2*x + 2*s*x) * (3 * g ^ 2 * gx)))
    (r4 : 2 * gss = -((36*s^3*x + 4*s^2*x^2 + 24*s^2*x + 4*s^2 + 2*s*x + 2*s) * g ^ 3 + (12*s^3*x + 2*s^2*x^2 + 12*s^2*x + 2*s^2 + 2*s*x + 2*s) * (3 * g ^ 2 * gs)))
    (r5 : 2 * gsx = -((12*s^3*x + 4*s^2*x^2 + 12*s^2*x + 2*s*x) * g ^ 3 + (4*s^3*x + 2*s^2*x^2 + 6*s^2*x + 2*s*x) * (3 * g ^ 2 * gs))) :
    2 * (css * gss + s * (kxx * gxx + kx * gx + k0 * g + ksx * gsx + ks * gs + kss * gss)) = 0 := by
  subst h_css h_kxx h_kx h_k0 h_ksx h_ks h_kss
  linear_combination (30*g^2*s^4*x^3 + 330*g^2*s^4*x^2 - 30*g^2*s^4*x + 15*g^2*s^3*x^4 + 210*g^2*s^3*x^3 + 480*g^2*s^3*x^2 - 45*g^2*s^3*x + 15*g^2*s^2*x^3 + 165*g^2*s^2*x^2 - 15*g^2*s^2*x - 8*s*x^2 - 33*s*x - 2*s) * r1
    + (-138*g^2*s^4*x^3 - 222*g^2*s^4*x^2 + 66*g^2*s^4*x - 27*g^2*s^3*x^4 - 225*g^2*s^3*x^3 - 366*g^2*s^3*x^2 + 111*g^2*s^3*x + 9*g^2*s^3 - 39*g^2*s^2*x^3 - 165*g^2*s^2*x^2 + 42*g^2*s^2*x + 18*g^2*s^2 - 12*g^2*s*x^2 - 3*g^2*s*x + 9*g^2*s + 16*s*x^2 + 21*s*x - 6*s) * r2
    + (-5*s*x^2 - 55*s*x + 5*s) * r3
    + (7*s*x^2 + 5*s*x - 3*s + 4*x - 3) * r4
    + (2*s*x^2 + 22*s*x - 2*s) * r5
    + (384*g^3*s^4*x^3 + 336*g^3*s^4*x^2 - 168*g^3*s^4*x + 24*g^3*s^3*x^4 + 120*g^3*s^3*x^3 + 282*g^3*s^3*x^2 - 162*g^3*s^3*x - 18*g^3*s^3 + 24*g^3*s^2*x^3 + 30*g^3*s^2*x^2 - 12*g^3*s^2*x - 18*g^3*s^2 - 8*g*s*x^2 - 2*g*s*x + 6*g*s) * hQ
end
section
theorem b12br_choose_pred_mod (p : ℕ) (hp : p.Prime) :
    ∀ k, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  have h2le := hp.two_le
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := Nat.choose_succ_succ' (p - 1) k
    rw [show p - 1 + 1 = p by omega] at h
    have hd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
    have h' := congrArg (Nat.cast : ℕ → ZMod p) h
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, Nat.cast_add, ih (by omega)] at h'
    rw [pow_succ]
    linear_combination -h'
theorem b12br_sum_inv_zero (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
  haveI := Fact.mk hp
  have h2le := hp.two_le
  have hrefl : ∑ j ∈ Finset.range (p - 1), (((p - 1 - 1 - j + 1 : ℕ) : ZMod p))⁻¹
      = ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ :=
    Finset.sum_range_reflect (fun i => (((i + 1 : ℕ) : ZMod p))⁻¹) (p - 1)
  have hneg : ∑ j ∈ Finset.range (p - 1), (((p - 1 - 1 - j + 1 : ℕ) : ZMod p))⁻¹
      = -∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hc : ((p - 1 - 1 - j + 1 : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have hs : (p - 1 - 1 - j + 1) + (j + 1) = p := by omega
      have h0 := congrArg (Nat.cast : ℕ → ZMod p) hs
      rw [Nat.cast_add (p - 1 - 1 - j + 1) (j + 1), ZMod.natCast_self] at h0
      linear_combination h0
    rw [hc, inv_neg]
  rw [hneg] at hrefl
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h3 : (2 : ZMod p) * ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
    linear_combination -hrefl
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h h2
  · exact h
theorem b12br_fact_double (m : ℕ) :
    (2 * m).factorial = 2 ^ m * m.factorial * ∏ j ∈ Finset.range m, (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, ih,
      Nat.factorial_succ, Finset.prod_range_succ]
    ring
theorem b12br_transfer (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
  rw [hc]
  push_cast at h0 ⊢
  linear_combination (c : ZMod (p ^ 2)) * h0
theorem b12br_central (p m : ℕ) (hp : p.Prime) (hpm : p = 2 * m + 1) :
    ((p : ℤ) ^ 2 ∣ (-1) ^ m * ((2 * m).factorial : ℤ) - 16 ^ m * ((m.factorial : ℤ)) ^ 2) := by
  haveI := Fact.mk hp
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2le := hp.two_le
  have hp2 : p ≠ 2 := by omega
  obtain ⟨e, he⟩ : ∃ e : ZMod (p ^ 2), e = (p : ZMod (p ^ 2)) := ⟨_, rfl⟩
  have hee : e ^ 2 = 0 := by
    rw [he, ← Nat.cast_pow, ZMod.natCast_self]
  have hinv : ∀ k : ℕ, ∃ w : ZMod (p ^ 2), 0 < k → k < p → (k : ZMod (p ^ 2)) * w = 1 := by
    intro k
    by_cases hk : 0 < k ∧ k < p
    · have hnd : ¬ p ∣ k := fun h => absurd (Nat.le_of_dvd hk.1 h) (by omega)
      have hc : Nat.Coprime k (p ^ 2) :=
        Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hnd))
      exact ⟨(k : ZMod (p ^ 2))⁻¹, fun _ _ => ZMod.coe_mul_inv_eq_one k hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose w hw using hinv
  have hφw : ∀ k : ℕ, 0 < k → k < p →
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (w k) = ((k : ℕ) : ZMod p)⁻¹ := by
    intro k hk0 hkp
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) (hw k hk0 hkp)
    rw [map_mul, map_natCast, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have huniq : ∀ k : ℕ, 0 < k → k < p → ∀ y : ZMod (p ^ 2), (k : ZMod (p ^ 2)) * y = 1 →
      y = w k := by
    intro k hk0 hkp y hy
    linear_combination w k * hy - y * hw k hk0 hkp
  have i2 := hw 2 (by norm_num) (by omega)
  push_cast at i2
  have hprod : ∀ j : ℕ, j ≤ m → ∏ i ∈ Finset.range j, (e - 2 * ((i : ZMod (p ^ 2)) + 1))
      = (-2) ^ j * (j.factorial : ZMod (p ^ 2))
        * (1 - e * w 2 * ∑ i ∈ Finset.range j, w (i + 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ, ih (by omega), Finset.sum_range_succ, Nat.factorial_succ]
      have hj1 := hw (j + 1) (by omega) (by omega)
      push_cast at hj1 ⊢
      linear_combination (-2) ^ j * (j.factorial : ZMod (p ^ 2))
          * (-(w 2 * ∑ i ∈ Finset.range j, w (i + 1))) * hee
        - (-2) ^ j * (j.factorial : ZMod (p ^ 2)) * e * i2
        - 2 * (-2) ^ j * (j.factorial : ZMod (p ^ 2)) * e * w 2 * hj1
  have hrefl : ∏ j ∈ Finset.range m, (2 * (((m - 1 - j : ℕ)) : ZMod (p ^ 2)) + 1)
      = ∏ j ∈ Finset.range m, (2 * ((j : ℕ) : ZMod (p ^ 2)) + 1) :=
    Finset.prod_range_reflect (fun j => (2 * ((j : ℕ) : ZMod (p ^ 2)) + 1)) m
  have hfact : ((2 * m).factorial : ZMod (p ^ 2)) = 2 ^ m * (m.factorial : ZMod (p ^ 2))
      * ((-2) ^ m * (m.factorial : ZMod (p ^ 2))
        * (1 - e * w 2 * ∑ i ∈ Finset.range m, w (i + 1))) := by
    rw [b12br_fact_double]
    push_cast
    rw [← hrefl, ← hprod m le_rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hs : (2 * (m - 1 - i) + 1) + 2 * (i + 1) = p := by omega
    have h0 := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hs
    push_cast at h0
    linear_combination h0 - he
  have hbin : (2 : ZMod (p ^ 2)) ^ (2 * m + 1)
      = 2 + e * ∑ i ∈ Finset.range (2 * m), (-1) ^ i * w (i + 1) := by
    have h := Nat.sum_range_choose (2 * m + 1)
    have h' := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h
    push_cast at h'
    rw [← h', Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self,
      Nat.choose_zero_right, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (2 * m), (((2 * m + 1).choose (i + 1) : ℕ) : ZMod (p ^ 2))
        = e * ((-1) ^ i * w (i + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (Nat.add_one_mul_choose_eq (2 * m) i)
      push_cast at hc
      have hW := hw (i + 1) (by omega) (by omega)
      push_cast at hW
      have ht : e * ((((2 * m).choose i : ℕ) : ZMod (p ^ 2)) - (-1) ^ i) = 0 := by
        rw [he]
        apply b12br_transfer p hp
        rw [map_sub, map_natCast, map_pow, map_neg, map_one]
        have := b12br_choose_pred_mod p hp i (by omega)
        rw [show p - 1 = 2 * m by omega] at this
        rw [this, sub_self]
      have hpe : ((2 : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) + 1) = e := by
        rw [he, hpm]; push_cast; ring
      rw [hpe] at hc
      linear_combination -(((2 * m + 1).choose (i + 1) : ℕ) : ZMod (p ^ 2)) * hW
        - w (i + 1) * hc + w (i + 1) * ht
    rw [Finset.sum_congr rfl hterm]
    push_cast
    ring
  have hpair : ∀ j : ℕ, j ≤ m → ∑ i ∈ Finset.range (2 * j), (-1) ^ i * w (i + 1)
      = ∑ i ∈ Finset.range (2 * j), w (i + 1) - ∑ i ∈ Finset.range j, w (i + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      have h2w : 2 * w (2 * j + 1 + 1) = w (j + 1) := by
        apply huniq (j + 1) (by omega) (by omega)
        have := hw (2 * j + 1 + 1) (by omega) (by omega)
        push_cast at this ⊢
        linear_combination this
      have e1 : ((-1 : ZMod (p ^ 2))) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      have e2 : ((-1 : ZMod (p ^ 2))) ^ (2 * j + 1) = -1 := by rw [pow_add, e1]; ring
      rw [e1, e2]
      linear_combination -h2w
  have hH2 : e * ∑ i ∈ Finset.range (2 * m), w (i + 1) = 0 := by
    rw [he]
    apply b12br_transfer p hp
    rw [map_sum]
    have hs := b12br_sum_inv_zero p hp hp2
    rw [show p - 1 = 2 * m by omega] at hs
    rw [← hs]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact hφw (i + 1) (by omega) (by omega)
  have hT : (4 : ZMod (p ^ 2)) ^ m = 1 - e * w 2 * ∑ i ∈ Finset.range m, w (i + 1) := by
    have h4 : (4 : ZMod (p ^ 2)) ^ m = 2 ^ (2 * m) := by
      rw [pow_mul]; norm_num
    rw [h4]
    have hb := hbin
    rw [hpair m le_rfl, pow_succ (2 : ZMod (p ^ 2)) (2 * m)] at hb
    linear_combination w 2 * hb + (1 - 2 ^ (2 * m)) * i2 + w 2 * hH2
  have hc : ((-1 : ZMod (p ^ 2))) ^ m * 2 ^ m * (-2) ^ m = 4 ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h16 : (16 : ZMod (p ^ 2)) ^ m = ((4 : ZMod (p ^ 2)) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hmain : ((-1 : ZMod (p ^ 2))) ^ m * ((2 * m).factorial : ZMod (p ^ 2))
      = 16 ^ m * ((m.factorial : ZMod (p ^ 2))) ^ 2 := by
    rw [hfact]
    linear_combination ((m.factorial : ZMod (p ^ 2))) ^ 2
      * ((1 - e * w 2 * ∑ i ∈ Finset.range m, w (i + 1)) * hc - 4 ^ m * hT - h16)
  have hz : (((-1) ^ m * ((2 * m).factorial : ℤ) - 16 ^ m * ((m.factorial : ℤ)) ^ 2 : ℤ)
      : ZMod (p ^ 2)) = 0 := by
    push_cast
    linear_combination hmain
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hz
  push_cast at this
  exact this
end
section
open Polynomial
theorem b12br_isUnit {S : Type*} [CommRing S] (a b : S) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩
theorem b12br_fd_zero {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) : D 0 = 0 := by
  have h := hA 0 0
  simp only [add_zero] at h
  linear_combination -h
theorem b12br_fd_one {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a) : D 1 = 0 := by
  have h := hM 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h
theorem b12br_fd_nat {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) (hM : ∀ a b, D (a * b) = a * D b + b * D a) :
    ∀ n : ℕ, D (n : S) = 0 := by
  intro n
  induction n with
  | zero => rw [Nat.cast_zero]; exact b12br_fd_zero D hA
  | succ n ih => rw [Nat.cast_succ, hA, ih, b12br_fd_one D hM, add_zero]
theorem b12br_fd_ofNat {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) (hM : ∀ a b, D (a * b) = a * D b + b * D a)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : S)) = 0 := by
  have h := b12br_fd_nat D hA hM (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h
theorem b12br_fd_neg {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) (a : S) : D (-a) = -D a := by
  have h := hA a (-a)
  rw [add_neg_cancel, b12br_fd_zero D hA] at h
  linear_combination -h
theorem b12br_fd_sub {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) (a b : S) : D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, hA, b12br_fd_neg D hA, ← sub_eq_add_neg]
theorem b12br_fd_sq {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a) (a : S) : D (a ^ 2) = 2 * a * D a := by
  rw [sq, hM]; ring
theorem b12br_fd_cube {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a) (a : S) : D (a ^ 3) = 3 * a ^ 2 * D a := by
  rw [pow_succ, hM, b12br_fd_sq D hM]; ring
theorem b12br_Dx_exists (B : Type*) [CommRing B] :
    ∃ D : PowerSeries B[X] → PowerSeries B[X], (∀ a b, D (a + b) = D a + D b) ∧
      (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ (f : PowerSeries B[X]) (n : ℕ),
        PowerSeries.coeff n (D f) = X * derivative (PowerSeries.coeff n f) := by
  refine ⟨fun f => PowerSeries.mk fun n => X * derivative (PowerSeries.coeff n f), ?_, ?_, ?_⟩
  · intro a b
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mk, map_add, mul_add]
  · intro a b
    refine PowerSeries.ext fun n => ?_
    rw [map_add, mul_comm b, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [PowerSeries.coeff_mk, derivative_mul]
    ring
  · intro f n
    exact PowerSeries.coeff_mk _ _
theorem b12br_Ds_exists (R : Type*) [CommRing R] :
    ∃ D : PowerSeries R → PowerSeries R, (∀ a b, D (a + b) = D a + D b) ∧
      (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ (f : PowerSeries R) (n : ℕ), PowerSeries.coeff n (D f) = (n : R) * PowerSeries.coeff n f := by
  refine ⟨fun f => PowerSeries.X * PowerSeries.derivative R f, ?_, ?_, ?_⟩
  · intro a b
    simp only [map_add, mul_add]
  · intro a b
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  · intro f n
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
theorem b12br_Dx_C {B : Type*} [CommRing B] (D : PowerSeries B[X] → PowerSeries B[X])
    (hD : ∀ (f : PowerSeries B[X]) (n : ℕ),
      PowerSeries.coeff n (D f) = X * derivative (PowerSeries.coeff n f)) (r : B[X]) :
    D (PowerSeries.C r) = PowerSeries.C (X * derivative r) := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp
theorem b12br_Dx_X {B : Type*} [CommRing B] (D : PowerSeries B[X] → PowerSeries B[X])
    (hD : ∀ (f : PowerSeries B[X]) (n : ℕ),
      PowerSeries.coeff n (D f) = X * derivative (PowerSeries.coeff n f)) :
    D PowerSeries.X = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp
theorem b12br_Ds_C {R : Type*} [CommRing R] (D : PowerSeries R → PowerSeries R)
    (hD : ∀ (f : PowerSeries R) (n : ℕ), PowerSeries.coeff n (D f) = (n : R) * PowerSeries.coeff n f)
    (r : R) : D (PowerSeries.C r) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_C, map_zero]
  split_ifs with h <;> simp [h]
theorem b12br_Ds_X {R : Type*} [CommRing R] (D : PowerSeries R → PowerSeries R)
    (hD : ∀ (f : PowerSeries R) (n : ℕ), PowerSeries.coeff n (D f) = (n : R) * PowerSeries.coeff n f) :
    D PowerSeries.X = PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]
theorem b12br_der_rule {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a)
    (g Q k : S) (hk : D k = 0) (hg : IsUnit g) (h : g ^ 2 * Q = k) :
    2 * Q * D g + D Q * g = 0 := by
  have h1 := congrArg D h
  rw [hM, b12br_fd_sq D hM, hk] at h1
  obtain ⟨v, hv⟩ := hg.exists_left_inv
  linear_combination v * h1 - (g * D Q + 2 * Q * D g) * hv
theorem b12br_der_rule3 {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a)
    (g Q k : S) (hk : D k = 0) (hg : IsUnit g) (h : g ^ 2 * Q = k) :
    2 * k * D g = -(D Q) * g ^ 3 := by
  have r := b12br_der_rule D hM g Q k hk hg h
  linear_combination g ^ 2 * r - 2 * D g * h
theorem b12br_der_apply {S : Type*} [CommRing S] (E : S → S)
    (hA : ∀ a b, E (a + b) = E a + E b) (hM : ∀ a b, E (a * b) = a * E b + b * E a)
    (c A A' g Dg : S) (hc : E c = 0) (hAA : E A = A')
    (h : c * Dg = -A * g ^ 3) : c * E Dg = -(A' * g ^ 3 + A * (3 * g ^ 2 * E g)) := by
  have h1 := congrArg E h
  rw [hM, hc, hM, b12br_fd_neg E hA, hAA, b12br_fd_cube E hM] at h1
  linear_combination h1
theorem b12br_sqrt_unique {A : Type*} [CommRing A] (h2 : IsUnit (2 : A)) (Q G H : PowerSeries A)
    (hG0 : PowerSeries.constantCoeff G = 1) (hH0 : PowerSeries.constantCoeff H = 1)
    (hG : G ^ 2 * Q = 1) (hH : H ^ 2 * Q = 1) : G = H := by
  have hQ : IsUnit Q := b12br_isUnit Q (G ^ 2) (by rw [mul_comm]; exact hG)
  have hS : IsUnit (G + H) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, hG0, hH0]
    norm_num
    exact h2
  have h0 : (G - H) * ((G + H) * Q) = 0 := by linear_combination hG - hH
  have h1 := ((hS.mul hQ).mul_left_eq_zero).mp h0
  linear_combination h1
theorem b12br_sqrt_exists {A : Type*} [CommRing A] (i4 : A) (h4 : 4 * i4 = 1) (Q : PowerSeries A)
    (hQ0 : PowerSeries.constantCoeff Q = 1) :
    ∃ G : PowerSeries A, PowerSeries.constantCoeff G = 1 ∧ G ^ 2 * Q = 1 := by
  obtain ⟨Cat, hCat⟩ : ∃ Cat : PowerSeries A, Cat ^ 2 * PowerSeries.X + 1 = Cat := by
    refine ⟨PowerSeries.map (Nat.castRingHom A) PowerSeries.catalanSeries, ?_⟩
    have h := congrArg (PowerSeries.map (Nat.castRingHom A))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] using h
  have hK0 : (1 - 2 * PowerSeries.X * Cat) ^ 2 = 1 - 4 * (PowerSeries.X : PowerSeries A) := by
    linear_combination (4 * PowerSeries.X) * hCat
  obtain ⟨a, ha⟩ : ∃ a : PowerSeries A, a = PowerSeries.C i4 * (1 - Q) := ⟨_, rfl⟩
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    rw [ha, map_mul, map_sub, map_one, hQ0, PowerSeries.constantCoeff_C]
    ring
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  have h4' : 4 * PowerSeries.C i4 = (1 : PowerSeries A) := by
    have h := congrArg (PowerSeries.C (R := A)) h4
    rw [map_mul, map_one, map_ofNat] at h
    exact h
  obtain ⟨K, hK⟩ : ∃ K : PowerSeries A,
      K = PowerSeries.substAlgHom hs (1 - 2 * PowerSeries.X * Cat) := ⟨_, rfl⟩
  have hKsq : K ^ 2 = Q := by
    rw [hK, ← map_pow, hK0, map_sub, map_one, map_mul, map_ofNat, PowerSeries.substAlgHom_X, ha]
    linear_combination -(1 - Q) * h4'
  have hK0c : PowerSeries.constantCoeff K = 1 := by
    rw [hK, map_sub, map_one, map_mul, map_mul, map_ofNat, PowerSeries.substAlgHom_X]
    have h0 : PowerSeries.constantCoeff
        (2 * a * (PowerSeries.substAlgHom hs Cat : PowerSeries A)) = 0 := by
      rw [map_mul, map_mul, ha0]; ring
    rw [map_sub, map_one, h0, sub_zero]
  have hKu : IsUnit K := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hK0c]
    exact isUnit_one
  obtain ⟨v, hv⟩ := hKu.exists_left_inv
  refine ⟨v, ?_, ?_⟩
  · have h := congrArg PowerSeries.constantCoeff hv
    rw [map_mul, hK0c, mul_one, map_one] at h
    exact h
  · rw [← hKsq]
    linear_combination (v * K + 1) * hv
theorem b12br_rec {B : Type*} [CommRing B] (k : B) (q1 q2 q3 : B[X]) (G : PowerSeries B[X])
    (hG : IsUnit G)
    (hQ : G ^ 2 * (PowerSeries.C (C k) + PowerSeries.C q1 * PowerSeries.X
      + PowerSeries.C q2 * PowerSeries.X ^ 2 + PowerSeries.C q3 * PowerSeries.X ^ 3)
      = PowerSeries.C (C k)) :
    C (2 * k) * PowerSeries.coeff 1 G + q1 * PowerSeries.coeff 0 G = 0 ∧
    C (4 * k) * PowerSeries.coeff 2 G + C 3 * (q1 * PowerSeries.coeff 1 G)
      + C 2 * (q2 * PowerSeries.coeff 0 G) = 0 ∧
    ∀ n : ℕ, C (2 * k * ((n : B) + 3)) * PowerSeries.coeff (n + 3) G
      + C (2 * (n : B) + 5) * (q1 * PowerSeries.coeff (n + 2) G)
      + C (2 * (n : B) + 4) * (q2 * PowerSeries.coeff (n + 1) G)
      + C (2 * (n : B) + 3) * (q3 * PowerSeries.coeff n G) = 0 := by
  obtain ⟨D, hDA, hDM, hD⟩ := b12br_Ds_exists B[X]
  have hDC := b12br_Ds_C D hD
  have hDX := b12br_Ds_X D hD
  have hr := b12br_der_rule D hDM G _ _ (hDC (C k)) hG hQ
  simp only [hDA, hDM, b12br_fd_sq D hDM, b12br_fd_cube D hDM, hDC, hDX] at hr
  have hH : PowerSeries.C (C (2 * k)) * D G + PowerSeries.X * (PowerSeries.C (2 * q1) * D G
      + PowerSeries.C q1 * G + PowerSeries.X * (PowerSeries.C (2 * q2) * D G
      + PowerSeries.C (2 * q2) * G + PowerSeries.X * (PowerSeries.C (2 * q3) * D G
      + PowerSeries.C (3 * q3) * G))) = 0 := by
    simp only [map_mul, map_ofNat]
    linear_combination hr
  have hX1 : ∀ φ : PowerSeries B[X], PowerSeries.coeff 1 (PowerSeries.X * φ)
      = PowerSeries.coeff 0 φ := fun φ => PowerSeries.coeff_succ_X_mul 0 φ
  have hX2 : ∀ φ : PowerSeries B[X], PowerSeries.coeff 2 (PowerSeries.X * φ)
      = PowerSeries.coeff 1 φ := fun φ => PowerSeries.coeff_succ_X_mul 1 φ
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (PowerSeries.coeff 1) hH
    simp only [map_add, PowerSeries.coeff_C_mul, hX1, PowerSeries.coeff_zero_X_mul, hD,
      map_zero] at h
    simp only [map_mul, map_ofNat] at h ⊢
    push_cast at h ⊢
    linear_combination h
  · have h := congrArg (PowerSeries.coeff 2) hH
    simp only [map_add, PowerSeries.coeff_C_mul, hX2, hX1, PowerSeries.coeff_zero_X_mul, hD,
      map_zero] at h
    simp only [map_mul, map_ofNat] at h ⊢
    push_cast at h ⊢
    linear_combination h
  · intro n
    have h := congrArg (PowerSeries.coeff (n + 1 + 1 + 1)) hH
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hD,
      map_zero] at h
    rw [show n + 3 = n + 1 + 1 + 1 from rfl, show n + 2 = n + 1 + 1 from rfl]
    simp only [map_mul, map_add, map_natCast, map_ofNat] at h ⊢
    push_cast at h ⊢
    linear_combination h
theorem b12br_degree {B : Type*} [CommRing B] (k : B) (g : ℕ → B[X]) (q1 q2 q3 : B[X]) (d N : ℕ)
    (hq1 : natDegree q1 ≤ d) (hq2 : natDegree q2 ≤ 2 * d) (hq3 : natDegree q3 ≤ 3 * d)
    (hg0 : natDegree (g 0) = 0)
    (hunit : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ w : B, 2 * k * (n : B) * w = 1)
    (h1 : C (2 * k) * g 1 + q1 * g 0 = 0)
    (h2 : C (4 * k) * g 2 + C 3 * (q1 * g 1) + C 2 * (q2 * g 0) = 0)
    (h3 : ∀ n : ℕ, C (2 * k * ((n : B) + 3)) * g (n + 3) + C (2 * (n : B) + 5) * (q1 * g (n + 2))
      + C (2 * (n : B) + 4) * (q2 * g (n + 1)) + C (2 * (n : B) + 3) * (q3 * g n) = 0) :
    ∀ n : ℕ, n ≤ N → natDegree (g n) ≤ d * n := by
  have hcan : ∀ (a w : B) (f h : B[X]), a * w = 1 → C a * f = h → natDegree f ≤ natDegree h := by
    intro a w f h haw hf
    have e : f = C w * h := by
      rw [← hf, ← mul_assoc, ← map_mul, mul_comm w a, haw, map_one, one_mul]
    rw [e]
    exact natDegree_C_mul_le w h
  have hCm : ∀ (a : B) (q f : B[X]) (D : ℕ), natDegree (q * f) ≤ D →
      natDegree (C a * (q * f)) ≤ D := fun a q f D h => (natDegree_C_mul_le a _).trans h
  have hmul : ∀ (q f : B[X]) (D1 D2 D : ℕ), natDegree q ≤ D1 → natDegree f ≤ D2 → D1 + D2 = D →
      natDegree (q * f) ≤ D := by
    intro q f D1 D2 D hq hf hD
    rw [← hD]
    exact natDegree_mul_le.trans (add_le_add hq hf)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · rw [hg0]; exact Nat.zero_le _
    · obtain ⟨w, hw⟩ := hunit 1 le_rfl hn
      have e : C (2 * k) * g 1 = -(q1 * g 0) := by linear_combination h1
      have hw' : 2 * k * w = 1 := by push_cast at hw; linear_combination hw
      refine (hcan _ w _ _ hw' e).trans ?_
      rw [natDegree_neg]
      exact hmul _ _ d 0 _ hq1 (by rw [hg0]) (by ring)
    · obtain ⟨w, hw⟩ := hunit 2 (by norm_num) hn
      have e : C (4 * k) * g 2 = -(C 3 * (q1 * g 1) + C 2 * (q2 * g 0)) := by
        linear_combination h2
      have hw' : 4 * k * w = 1 := by push_cast at hw; linear_combination hw
      refine (hcan _ w _ _ hw' e).trans ?_
      rw [natDegree_neg]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact hCm _ _ _ _ (hmul _ _ d (d * 1) _ hq1 (ih 1 (by omega) (by omega)) (by ring))
      · exact hCm _ _ _ _ (hmul _ _ (2 * d) (d * 0) _ hq2 (ih 0 (by omega) (by omega)) (by ring))
    · obtain ⟨w, hw⟩ := hunit (n + 3) (by omega) hn
      have e : C (2 * k * ((n : B) + 3)) * g (n + 3) = -(C (2 * (n : B) + 5) * (q1 * g (n + 2))
          + C (2 * (n : B) + 4) * (q2 * g (n + 1)) + C (2 * (n : B) + 3) * (q3 * g n)) := by
        linear_combination h3 n
      have hw' : 2 * k * ((n : B) + 3) * w = 1 := by push_cast at hw; linear_combination hw
      refine (hcan _ w _ _ hw' e).trans ?_
      rw [natDegree_neg]
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact hCm _ _ _ _
          (hmul _ _ d (d * (n + 2)) _ hq1 (ih (n + 2) (by omega) (by omega)) (by ring))
      · exact hCm _ _ _ _
          (hmul _ _ (2 * d) (d * (n + 1)) _ hq2 (ih (n + 1) (by omega) (by omega)) (by ring))
      · exact hCm _ _ _ _ (hmul _ _ (3 * d) (d * n) _ hq3 (ih n (by omega) (by omega)) (by ring))
end
section
open Polynomial
theorem b12br_perturb_c {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) (u th a : ℕ → B) (c d w : B) (hw : c * w = 1)
    (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (ha1 : c * (a 1 - 3 * a 0) = (p : B) * d * (2 * a 1 - 11 * a 0))
    (ha : ∀ n : ℕ, n + 2 < p → c * (((n : B) + 2) ^ 2 * a (n + 2)
        - (11 * (n : B) ^ 2 + 33 * n + 25) * a (n + 1) - ((n : B) + 1) ^ 2 * a n)
      = (p : B) * d * (2 * ((n : B) + 2) * a (n + 2) - (22 * (n : B) + 33) * a (n + 1)
        - 2 * ((n : B) + 1) * a n)) :
    ∀ i : ℕ, i < p → a i = a 0 * (u i - (p : B) * (d * w) * th i) := by
  apply b12br_perturb p hp hpp u th a (d * w) hu0 hu1 hur hth0 hth1 hrel
  · linear_combination w * ha1 - (a 1 - 3 * a 0) * hw
  · intro n hn
    linear_combination w * ha n hn - (((n : B) + 2) ^ 2 * a (n + 2)
        - (11 * (n : B) ^ 2 + 33 * n + 25) * a (n + 1) - ((n : B) + 1) ^ 2 * a n) * hw
theorem b12br_coeff_sum {B : Type*} [CommRing B] (p : ℕ) (v : ℕ → B) (i : ℕ) :
    coeff (∑ n ∈ Finset.range p, C (v n) * X ^ n) i = if i < p then v i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
theorem b12br_fact_unit {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) : ∀ j : ℕ, j < p → IsUnit ((j.factorial : ℕ) : B) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    obtain ⟨w, hw⟩ := b12br_unit_lt p hp hpp (j + 1) (by omega) hj
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (b12br_isUnit _ w hw).mul (ih (by omega))
theorem b12br_bridge1 {B : Type*} [CommRing B] (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpm : p = 2 * m + 1) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (i2 : B) (h2 : 2 * i2 = 1) (G : PowerSeries B[X])
    (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (1 + PowerSeries.C (C (i2 ^ 2) * (1 + 6 * X + X ^ 2)) * PowerSeries.X
      + PowerSeries.C (C i2 * (X * (1 + X))) * PowerSeries.X ^ 2
      + PowerSeries.C (C (i2 ^ 2) * X ^ 2) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff m G
      = 5 * ∑ n ∈ Finset.range p, C (u n) * X ^ n
        - 2 * (p : B[X]) * ∑ n ∈ Finset.range p, C (th n) * X ^ n := by
  have hp2 := hp.two_le
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : PowerSeries B[X], j = PowerSeries.C (C i2) := ⟨_, rfl⟩
  have hj2 : 2 * j = 1 := by
    have h := congrArg (fun b : B => PowerSeries.C (C b)) h2
    simp only [map_mul, map_ofNat, map_one] at h
    rw [hj]; exact h
  have hGu : IsUnit G := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hG0]; exact isUnit_one
  have hQ' : G ^ 2 * (PowerSeries.C (C 4) + PowerSeries.C (1 + 6 * X + X ^ 2) * PowerSeries.X
      + PowerSeries.C (2 * (X * (1 + X))) * PowerSeries.X ^ 2
      + PowerSeries.C (X ^ 2) * PowerSeries.X ^ 3) = PowerSeries.C (C 4) := by
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at hG ⊢
    rw [← hj] at hG
    linear_combination 4 * hG - G ^ 2 * ((1 + 6 * PowerSeries.C X + PowerSeries.C X ^ 2)
      * PowerSeries.X * (1 + 2 * j) + 2 * (PowerSeries.C X * (1 + PowerSeries.C X))
      * PowerSeries.X ^ 2 + PowerSeries.C X ^ 2 * PowerSeries.X ^ 3 * (1 + 2 * j)) * hj2
  obtain ⟨hr1, hr2, hr3⟩ := b12br_rec 4 _ _ _ G hGu hQ'
  have hdeg := b12br_degree 4 (fun n => PowerSeries.coeff n G) (1 + 6 * X + X ^ 2)
    (2 * (X * (1 + X))) (X ^ 2) 2 (m' + 1) (by compute_degree!) (by compute_degree!)
    (by compute_degree!)
    (by simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, natDegree_one])
    (by
      intro n hn1 hnm
      obtain ⟨wn, hwn⟩ := b12br_unit_lt p hp hpp n (by omega) (by omega)
      exact ⟨i2 ^ 3 * wn, by linear_combination (2 * i2) ^ 3 * hwn
        + (4 * i2 ^ 2 + 2 * i2 + 1) * h2⟩)
    hr1 hr2 hr3
  have hc : ∀ n : ℕ, 8 * ((n : B) + 1) * (PowerSeries.coeff (n + 1) G).eval 0
      + (2 * (n : B) + 1) * (PowerSeries.coeff n G).eval 0 = 0 := by
    intro n
    match n with
    | 0 =>
      have h := congrArg (eval 0) hr1
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
        eval_zero] at h
      show 8 * (((0 : ℕ) : B) + 1) * (PowerSeries.coeff 1 G).eval 0
        + (2 * ((0 : ℕ) : B) + 1) * (PowerSeries.coeff 0 G).eval 0 = 0
      push_cast
      linear_combination h
    | 1 =>
      have h := congrArg (eval 0) hr2
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
        eval_zero] at h
      show 8 * (((1 : ℕ) : B) + 1) * (PowerSeries.coeff 2 G).eval 0
        + (2 * ((1 : ℕ) : B) + 1) * (PowerSeries.coeff 1 G).eval 0 = 0
      push_cast
      linear_combination h
    | n + 2 =>
      have h := congrArg (eval 0) (hr3 n)
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
        eval_zero] at h
      show 8 * (((n + 2 : ℕ) : B) + 1) * (PowerSeries.coeff (n + 3) G).eval 0
        + (2 * ((n + 2 : ℕ) : B) + 1) * (PowerSeries.coeff (n + 2) G).eval 0 = 0
      push_cast
      linear_combination h
  have hfac : ∀ n : ℕ, 16 ^ n * ((n.factorial : ℕ) : B) ^ 2 * (PowerSeries.coeff n G).eval 0
      = (-1) ^ n * (((2 * n).factorial : ℕ) : B) := by
    intro n
    induction n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      linear_combination (16 ^ n * ((n.factorial : ℕ) : B) ^ 2 * (2 * ((n : B) + 1))) * hc n
        - ((2 * (n : B) + 2) * (2 * (n : B) + 1)) * ih
  have hcen : (-1) ^ (m' + 1) * (((2 * (m' + 1)).factorial : ℕ) : B)
      = 16 ^ (m' + 1) * (((m' + 1).factorial : ℕ) : B) ^ 2 := by
    obtain ⟨z, hz⟩ := b12br_central p (m' + 1) hp hpm
    have h := congrArg (Int.cast : ℤ → B) hz
    push_cast at h
    linear_combination h + z * hpp
  have hγ0 : (PowerSeries.coeff (m' + 1) G).eval 0 = 1 := by
    have hu16 : IsUnit ((16 : B) ^ (m' + 1) * (((m' + 1).factorial : ℕ) : B) ^ 2) := by
      refine IsUnit.mul (IsUnit.pow _ ?_) (IsUnit.pow _ (b12br_fact_unit p hp hpp _ (by omega)))
      have h16 : (16 : B) * i2 ^ 4 = 1 := by
        linear_combination (4 * i2 ^ 2 + 1) * (2 * i2 + 1) * h2
      exact b12br_isUnit _ (i2 ^ 4) h16
    have h0 : ((PowerSeries.coeff (m' + 1) G).eval 0 - 1)
        * ((16 : B) ^ (m' + 1) * (((m' + 1).factorial : ℕ) : B) ^ 2) = 0 := by
      linear_combination hfac (m' + 1) + hcen
    have := (hu16.mul_left_eq_zero).mp h0
    linear_combination this
  obtain ⟨Dx, hDxA, hDxM, hDx⟩ := b12br_Dx_exists B
  obtain ⟨Ds, hDsA, hDsM, hDs⟩ := b12br_Ds_exists B[X]
  obtain ⟨x, hx⟩ : ∃ x : PowerSeries B[X], x = PowerSeries.C X := ⟨_, rfl⟩
  have hDxx : Dx x = x := by
    rw [hx, b12br_Dx_C Dx hDx, derivative_X, mul_one]
  have hDxs : Dx PowerSeries.X = 0 := b12br_Dx_X Dx hDx
  have hDsx : Ds x = 0 := by rw [hx]; exact b12br_Ds_C Ds hDs X
  have hDss : Ds PowerSeries.X = PowerSeries.X := b12br_Ds_X Ds hDs
  have hQx : G ^ 2 * (PowerSeries.X ^ 3 * x ^ 2 + 2 * PowerSeries.X ^ 2 * x ^ 2
      + 2 * PowerSeries.X ^ 2 * x + PowerSeries.X * x ^ 2 + 6 * PowerSeries.X * x
      + PowerSeries.X + 4) = 4 := by
    rw [hx]
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at hQ'
    linear_combination hQ'
  generalize hs : (PowerSeries.X : PowerSeries B[X]) = s at hQx hDxs hDss
  have hDxQ : Dx (s ^ 3 * x ^ 2 + 2 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + s * x ^ 2 + 6 * s * x
      + s + 4) = 2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 2 * s * x ^ 2
        + 6 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM]
    ring
  have hDxa : Dx (2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 2 * s * x ^ 2
      + 6 * s * x) = 4 * s ^ 3 * x ^ 2 + 8 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 4 * s * x ^ 2
        + 6 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM]
    ring
  have hDsQ : Ds (s ^ 3 * x ^ 2 + 2 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + s * x ^ 2 + 6 * s * x
      + s + 4) = 3 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + s * x ^ 2
        + 6 * s * x + s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have hDsc : Ds (3 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + s * x ^ 2
      + 6 * s * x + s) = 9 * s ^ 3 * x ^ 2 + 8 * s ^ 2 * x ^ 2 + 8 * s ^ 2 * x + s * x ^ 2
        + 6 * s * x + s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have hDsa : Ds (2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 2 * s * x ^ 2
      + 6 * s * x) = 6 * s ^ 3 * x ^ 2 + 8 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + 2 * s * x ^ 2
        + 6 * s * x := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have r1 : 8 * Dx G = -(2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x
      + 2 * s * x ^ 2 + 6 * s * x) * G ^ 3 := by
    have h := b12br_der_rule3 Dx hDxM G _ 4 (b12br_fd_ofNat Dx hDxA hDxM 4) hGu hQx
    rw [hDxQ] at h
    linear_combination h
  have r2 : 8 * Ds G = -(3 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + s * x ^ 2
      + 6 * s * x + s) * G ^ 3 := by
    have h := b12br_der_rule3 Ds hDsM G _ 4 (b12br_fd_ofNat Ds hDsA hDsM 4) hGu hQx
    rw [hDsQ] at h
    linear_combination h
  have r3 := b12br_der_apply Dx hDxA hDxM 8 _ _ G (Dx G) (b12br_fd_ofNat Dx hDxA hDxM 8) hDxa r1
  have r4 := b12br_der_apply Ds hDsA hDsM 8 _ _ G (Ds G) (b12br_fd_ofNat Ds hDsA hDsM 8) hDsc r2
  have r5 := b12br_der_apply Ds hDsA hDsM 8 _ _ G (Dx G) (b12br_fd_ofNat Ds hDsA hDsM 8) hDsa r1
  have hcert := b12br_cert1 s x G (Dx G) (Dx (Dx G)) (Ds G) (Ds (Ds G)) (Ds (Dx G))
    (PowerSeries.C (-20 * X ^ 2 - 220 * X + 20)) (PowerSeries.C (-24 * X ^ 2 - 44 * X - 16)) 0
    (PowerSeries.C (32 * X ^ 2 + 352 * X - 32)) (PowerSeries.C (48 * X ^ 2 + 64 * X))
    (PowerSeries.C (16 * X ^ 2 - 112 * X)) (PowerSeries.C (16 * X ^ 2 - 12 * X))
    (PowerSeries.C (48 * X ^ 2 - 36 * X)) (PowerSeries.C (36 * X ^ 2 - 27 * X))
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    rfl
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    hQx r1 r2 r3 r4 r5
  have h16 : IsUnit (16 : PowerSeries B[X]) :=
    b12br_isUnit _ (j ^ 4) (by linear_combination (4 * j ^ 2 + 1) * (2 * j + 1) * hj2)
  have hcert' := (h16.mul_right_eq_zero).mp hcert
  subst hs
  have hco := congrArg (PowerSeries.coeff (m' + 1)) hcert'
  simp only [map_add, add_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hDx, hDs,
    map_zero, zero_mul] at hco
  have hpX : ((p : ℕ) : B[X]) ^ 2 = 0 := by
    rw [← map_natCast C, ← map_pow, hpp, map_zero]
  have hL : C (20 : B) * ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative
      (PowerSeries.coeff (m' + 1) G))) - (11 * X + 2 * X ^ 2) * (X * derivative
        (PowerSeries.coeff (m' + 1) G)) - (3 * X + X ^ 2) * PowerSeries.coeff (m' + 1) G)
      = C (8 * (p : B)) * (2 * (1 - 11 * X - X ^ 2) * (X * derivative
        (PowerSeries.coeff (m' + 1) G)) - (11 * X + 2 * X ^ 2) * PowerSeries.coeff (m' + 1) G) := by
    rw [hpm] at hpX ⊢
    simp only [map_mul, map_natCast, map_ofNat] at hpX ⊢
    push_cast at hpX hco ⊢
    linear_combination hco + (X * (28 - 4 * X) * PowerSeries.coeff (m' + 1) G
      + X * (3 - 4 * X) * PowerSeries.coeff m' G) * hpX
  obtain ⟨w5, hw5⟩ := b12br_unit_lt p hp hpp 5 (by norm_num) hp5
  push_cast at hw5
  have hw20 : (20 : B) * (i2 ^ 2 * w5) = 1 := by
    linear_combination 4 * i2 ^ 2 * hw5 + (2 * i2 + 1) * h2
  have hpert := b12br_perturb_c p hp hpp u th (fun i => coeff (PowerSeries.coeff (m' + 1) G) i)
    20 8 (i2 ^ 2 * w5) hw20 hu0 hu1 hur hth0 hth1 hrel
    (by
      beta_reduce
      have h := congrArg (fun f => coeff f 1) hL
      simp only [coeff_C_mul, b12br_coeffL_one, b12br_coeffL'_one] at h
      linear_combination h)
    (by
      intro n _
      beta_reduce
      have h := congrArg (fun f => coeff f (n + 2)) hL
      simp only [coeff_C_mul, b12br_coeffL_add_two, b12br_coeffL'_add_two] at h
      linear_combination h)
  beta_reduce at hpert
  have ha0 : coeff (PowerSeries.coeff (m' + 1) G) 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]; exact hγ0
  ext i
  simp only [coeff_sub, coeff_ofNat_mul, mul_assoc, coeff_natCast_mul, b12br_coeff_sum]
  by_cases hi : i < p
  · rw [if_pos hi, if_pos hi, hpert i hi, ha0]
    linear_combination (-2 * (p : B) * th i) * hw20
  · rw [if_neg hi, if_neg hi]
    have hlt : natDegree (PowerSeries.coeff (m' + 1) G) < i :=
      lt_of_le_of_lt (hdeg (m' + 1) le_rfl) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    ring
end
section
open Polynomial
theorem b12br_bridge2 {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (G : PowerSeries B[X]) (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (1 + PowerSeries.C (2 * (1 + X)) * PowerSeries.X
      + PowerSeries.C (X ^ 2 + 6 * X + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * X) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff (p - 1) G
      = 5 * ∑ n ∈ Finset.range p, C (u n) * X ^ n
        - (p : B[X]) * ∑ n ∈ Finset.range p, C (th n) * X ^ n := by
  have hp2 := hp.two_le
  obtain ⟨n0, hn0⟩ : ∃ n0, p = n0 + 1 := ⟨p - 1, by omega⟩
  rw [show p - 1 = n0 by omega]
  obtain ⟨i2, h2⟩ := b12br_unit_lt p hp hpp 2 (by norm_num) (by omega)
  push_cast at h2
  obtain ⟨j, hj⟩ : ∃ j : PowerSeries B[X], j = PowerSeries.C (C i2) := ⟨_, rfl⟩
  have hj2 : 2 * j = 1 := by
    have h := congrArg (fun b : B => PowerSeries.C (C b)) h2
    simp only [map_mul, map_ofNat, map_one] at h
    rw [hj]; exact h
  have hGu : IsUnit G := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hG0]; exact isUnit_one
  have hQ' : G ^ 2 * (PowerSeries.C (C 1) + PowerSeries.C (2 * (1 + X)) * PowerSeries.X
      + PowerSeries.C (X ^ 2 + 6 * X + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * X) * PowerSeries.X ^ 3) = PowerSeries.C (C 1) := by
    simp only [map_one]; exact hG
  obtain ⟨hr1, hr2, hr3⟩ := b12br_rec 1 _ _ _ G hGu hQ'
  have hdeg := b12br_degree 1 (fun n => PowerSeries.coeff n G) (2 * (1 + X))
    (X ^ 2 + 6 * X + 1) (4 * X) 1 n0 (by compute_degree!) (by compute_degree!)
    (by compute_degree!)
    (by simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, natDegree_one])
    (by
      intro n hn1 hnm
      obtain ⟨wn, hwn⟩ := b12br_unit_lt p hp hpp n (by omega) (by omega)
      exact ⟨i2 * wn, by linear_combination (2 * i2) * hwn + h2⟩)
    hr1 hr2 hr3
  have hcan : ∀ k : ℕ, 1 ≤ k → k < p → ∀ y z : B, 2 * (k : B) * y = 2 * (k : B) * z → y = z := by
    intro k hk1 hkp y z hyz
    obtain ⟨wk, hwk⟩ := b12br_unit_lt p hp hpp k (by omega) hkp
    linear_combination (i2 * wk) * hyz - (y - z) * (2 * i2 * hwk + h2)
  have hc0 : (PowerSeries.coeff 0 G).eval 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, eval_one]
  have hc1 : 2 * (PowerSeries.coeff 1 G).eval 0 + 2 * (PowerSeries.coeff 0 G).eval 0 = 0 := by
    have h := congrArg (eval 0) hr1
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
      eval_zero] at h
    linear_combination h
  have hc2 : 4 * (PowerSeries.coeff 2 G).eval 0 + 6 * (PowerSeries.coeff 1 G).eval 0
      + 2 * (PowerSeries.coeff 0 G).eval 0 = 0 := by
    have h := congrArg (eval 0) hr2
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
      eval_zero] at h
    linear_combination h
  have hc3 : ∀ n : ℕ, 2 * ((n : B) + 3) * (PowerSeries.coeff (n + 3) G).eval 0
      + 2 * (2 * (n : B) + 5) * (PowerSeries.coeff (n + 2) G).eval 0
      + (2 * (n : B) + 4) * (PowerSeries.coeff (n + 1) G).eval 0 = 0 := by
    intro n
    have h := congrArg (eval 0) (hr3 n)
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
      eval_zero] at h
    linear_combination h
  have hcv : ∀ n : ℕ, n + 1 < p → (PowerSeries.coeff n G).eval 0 = (-1) ^ n ∧
      (PowerSeries.coeff (n + 1) G).eval 0 = (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by rw [hc0]; ring, ?_⟩
      show (PowerSeries.coeff 1 G).eval 0 = (-1) ^ 1
      apply hcan 1 le_rfl (by omega)
      push_cast
      linear_combination hc1 - 2 * hc0
    | succ n ih =>
      intro hn
      obtain ⟨h0, h1⟩ := ih (by omega)
      refine ⟨h1, ?_⟩
      rcases n with _ | n
      · show (PowerSeries.coeff 2 G).eval 0 = (-1) ^ 2
        apply hcan 2 (by norm_num) (by omega)
        have h1' : (PowerSeries.coeff 1 G).eval 0 = -1 := by simpa using h1
        push_cast
        linear_combination hc2 - 6 * h1' - 2 * hc0
      · show (PowerSeries.coeff (n + 3) G).eval 0 = (-1) ^ (n + 3)
        apply hcan (n + 3) (by omega) (by omega)
        have h1'' : (PowerSeries.coeff (n + 2) G).eval 0 = (-1) ^ (n + 2) := h1
        push_cast
        linear_combination hc3 n - 2 * (2 * (n : B) + 5) * h1'' - (2 * (n : B) + 4) * h0
  have hγ0 : (PowerSeries.coeff n0 G).eval 0 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, n0 = 2 * m := by
      have hodd := hp.eq_one_or_self_of_dvd 2
      rcases Nat.even_or_odd n0 with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, by omega⟩
      · exfalso
        have h2d : 2 ∣ p := ⟨m + 1, by omega⟩
        rcases hodd h2d with h | h <;> omega
    rcases n0 with _ | n1
    · omega
    · rw [(hcv n1 (by omega)).2, hm]
      rw [pow_mul]; norm_num
  obtain ⟨Dx, hDxA, hDxM, hDx⟩ := b12br_Dx_exists B
  obtain ⟨Ds, hDsA, hDsM, hDs⟩ := b12br_Ds_exists B[X]
  obtain ⟨x, hx⟩ : ∃ x : PowerSeries B[X], x = PowerSeries.C X := ⟨_, rfl⟩
  have hDxx : Dx x = x := by
    rw [hx, b12br_Dx_C Dx hDx, derivative_X, mul_one]
  have hDxs : Dx PowerSeries.X = 0 := b12br_Dx_X Dx hDx
  have hDsx : Ds x = 0 := by rw [hx]; exact b12br_Ds_C Ds hDs X
  have hDss : Ds PowerSeries.X = PowerSeries.X := b12br_Ds_X Ds hDs
  have hQx : G ^ 2 * (4 * PowerSeries.X ^ 3 * x + PowerSeries.X ^ 2 * x ^ 2
      + 6 * PowerSeries.X ^ 2 * x + PowerSeries.X ^ 2 + 2 * PowerSeries.X * x
      + 2 * PowerSeries.X + 1) = 1 := by
    rw [hx]
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at hG
    linear_combination hG
  generalize hs : (PowerSeries.X : PowerSeries B[X]) = s at hQx hDxs hDss
  have hDxQ : Dx (4 * s ^ 3 * x + s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + s ^ 2 + 2 * s * x + 2 * s + 1)
      = 4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM, b12br_fd_one Dx hDxM]
    ring
  have hDxa : Dx (4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x)
      = 4 * s ^ 3 * x + 4 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM]
    ring
  have hDsQ : Ds (4 * s ^ 3 * x + s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + s ^ 2 + 2 * s * x + 2 * s + 1)
      = 12 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s ^ 2 + 2 * s * x + 2 * s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM, b12br_fd_one Ds hDsM]
    ring
  have hDsc : Ds (12 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s ^ 2 + 2 * s * x
      + 2 * s) = 36 * s ^ 3 * x + 4 * s ^ 2 * x ^ 2 + 24 * s ^ 2 * x + 4 * s ^ 2 + 2 * s * x
        + 2 * s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have hDsa : Ds (4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x)
      = 12 * s ^ 3 * x + 4 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s * x := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have r1 : 2 * Dx G = -(4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x)
      * G ^ 3 := by
    have h := b12br_der_rule3 Dx hDxM G _ 1 (b12br_fd_one Dx hDxM) hGu hQx
    rw [hDxQ] at h
    linear_combination h
  have r2 : 2 * Ds G = -(12 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s ^ 2
      + 2 * s * x + 2 * s) * G ^ 3 := by
    have h := b12br_der_rule3 Ds hDsM G _ 1 (b12br_fd_one Ds hDsM) hGu hQx
    rw [hDsQ] at h
    linear_combination h
  have r3 := b12br_der_apply Dx hDxA hDxM 2 _ _ G (Dx G) (b12br_fd_ofNat Dx hDxA hDxM 2) hDxa r1
  have r4 := b12br_der_apply Ds hDsA hDsM 2 _ _ G (Ds G) (b12br_fd_ofNat Ds hDsA hDsM 2) hDsc r2
  have r5 := b12br_der_apply Ds hDsA hDsM 2 _ _ G (Dx G) (b12br_fd_ofNat Ds hDsA hDsM 2) hDsa r1
  have hcert := b12br_cert2 s x G (Dx G) (Dx (Dx G)) (Ds G) (Ds (Ds G)) (Ds (Dx G))
    (PowerSeries.C (4 * X - 3)) (PowerSeries.C (-5 * X ^ 2 - 55 * X + 5))
    (PowerSeries.C (-8 * X ^ 2 - 33 * X - 2)) (PowerSeries.C (4 * X ^ 2 + X - 3))
    (PowerSeries.C (2 * X ^ 2 + 22 * X - 2)) (PowerSeries.C (16 * X ^ 2 + 21 * X - 6))
    (PowerSeries.C (7 * X ^ 2 + 5 * X - 3))
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    hQx r1 r2 r3 r4 r5
  have h2u : IsUnit (2 : PowerSeries B[X]) := b12br_isUnit _ j hj2
  have hcert' := (h2u.mul_right_eq_zero).mp hcert
  subst hs
  have hco := congrArg (PowerSeries.coeff (n0 + 1)) hcert'
  simp only [map_add, add_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hDx, hDs,
    map_zero] at hco
  have hpX : ((p : ℕ) : B[X]) ^ 2 = 0 := by
    rw [← map_natCast C, ← map_pow, hpp, map_zero]
  have hL : C (5 : B) * ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative
      (PowerSeries.coeff n0 G))) - (11 * X + 2 * X ^ 2) * (X * derivative
        (PowerSeries.coeff n0 G)) - (3 * X + X ^ 2) * PowerSeries.coeff n0 G)
      = C (1 * (p : B)) * (2 * (1 - 11 * X - X ^ 2) * (X * derivative
        (PowerSeries.coeff n0 G)) - (11 * X + 2 * X ^ 2) * PowerSeries.coeff n0 G) := by
    rw [hn0] at hpX ⊢
    simp only [map_mul, map_one, map_natCast, map_ofNat] at hpX ⊢
    push_cast at hpX hco ⊢
    linear_combination hco + ((3 - 5 * X - 7 * X ^ 2) * PowerSeries.coeff n0 G
      + (3 - 4 * X) * PowerSeries.coeff (n0 + 1) G) * hpX
  obtain ⟨w5, hw5⟩ := b12br_unit_lt p hp hpp 5 (by norm_num) hp5
  push_cast at hw5
  have hpert := b12br_perturb_c p hp hpp u th (fun i => coeff (PowerSeries.coeff n0 G) i)
    5 1 w5 hw5 hu0 hu1 hur hth0 hth1 hrel
    (by
      beta_reduce
      have h := congrArg (fun f => coeff f 1) hL
      simp only [coeff_C_mul, b12br_coeffL_one, b12br_coeffL'_one] at h
      linear_combination h)
    (by
      intro n _
      beta_reduce
      have h := congrArg (fun f => coeff f (n + 2)) hL
      simp only [coeff_C_mul, b12br_coeffL_add_two, b12br_coeffL'_add_two] at h
      linear_combination h)
  beta_reduce at hpert
  have ha0 : coeff (PowerSeries.coeff n0 G) 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]; exact hγ0
  ext i
  simp only [coeff_sub, coeff_ofNat_mul, coeff_natCast_mul, b12br_coeff_sum]
  by_cases hi : i < p
  · rw [if_pos hi, if_pos hi, hpert i hi, ha0]
    linear_combination (-(p : B) * th i) * hw5
  · rw [if_neg hi, if_neg hi]
    have hlt : natDegree (PowerSeries.coeff n0 G) < i :=
      lt_of_le_of_lt (hdeg n0 le_rfl) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    ring
end
section
open Polynomial
theorem b12br_bridge1_eval {B : Type*} [CommRing B] (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpm : p = 2 * m + 1) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (i2 : B) (h2 : 2 * i2 = 1) (z : B) (Gz : PowerSeries B)
    (hGz0 : PowerSeries.constantCoeff Gz = 1)
    (hGz : Gz ^ 2 * (1 + PowerSeries.C (i2 ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
      + PowerSeries.C (i2 * (z * (1 + z))) * PowerSeries.X ^ 2
      + PowerSeries.C (i2 ^ 2 * z ^ 2) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff m Gz
      = 5 * ∑ n ∈ Finset.range p, u n * z ^ n - 2 * (p : B) * ∑ n ∈ Finset.range p, th n * z ^ n := by
  have h4 : 4 * C (i2 ^ 2) = (1 : B[X]) := by
    have h := congrArg (fun b : B => C b) (show 4 * i2 ^ 2 = 1 by linear_combination (2 * i2 + 1) * h2)
    simp only [map_mul, map_ofNat, map_one] at h
    exact h
  obtain ⟨G, hG0, hG⟩ := b12br_sqrt_exists (C (i2 ^ 2)) h4
    (1 + PowerSeries.C (C (i2 ^ 2) * (1 + 6 * X + X ^ 2)) * PowerSeries.X
      + PowerSeries.C (C i2 * (X * (1 + X))) * PowerSeries.X ^ 2
      + PowerSeries.C (C (i2 ^ 2) * X ^ 2) * PowerSeries.X ^ 3)
    (by simp [PowerSeries.constantCoeff_X])
  have hBr := b12br_bridge1 p m hp hp5 hpm hpp u th hu0 hu1 hur hth0 hth1 hrel i2 h2 G hG0 hG
  have h2u : IsUnit (2 : B) := b12br_isUnit _ i2 h2
  have hmap : PowerSeries.map (evalRingHom z) G = Gz := by
    apply b12br_sqrt_unique h2u _ _ _ _ hGz0 _ hGz
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one]
    · have h := congrArg (PowerSeries.map (evalRingHom z)) hG
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        coe_evalRingHom, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X, eval_ofNat] at h
      simp only [map_mul, map_add, map_pow, map_one]
      linear_combination h
  have hc : PowerSeries.coeff m Gz = eval z (PowerSeries.coeff m G) := by
    rw [← hmap, PowerSeries.coeff_map, coe_evalRingHom]
  rw [hc]
  have h := congrArg (eval z) hBr
  simp only [eval_mul, eval_sub, eval_finset_sum, eval_C, eval_pow, eval_X, eval_ofNat,
    eval_natCast] at h
  linear_combination h
theorem b12br_bridge2_eval {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (z : B) (Gz : PowerSeries B) (hGz0 : PowerSeries.constantCoeff Gz = 1)
    (hGz : Gz ^ 2 * (1 + PowerSeries.C (2 * (1 + z)) * PowerSeries.X
      + PowerSeries.C (z ^ 2 + 6 * z + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * z) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff (p - 1) Gz
      = 5 * ∑ n ∈ Finset.range p, u n * z ^ n - (p : B) * ∑ n ∈ Finset.range p, th n * z ^ n := by
  obtain ⟨i2, h2⟩ := b12br_unit_lt p hp hpp 2 (by norm_num) (by omega)
  push_cast at h2
  have h4 : 4 * C (i2 ^ 2) = (1 : B[X]) := by
    have h := congrArg (fun b : B => C b) (show 4 * i2 ^ 2 = 1 by linear_combination (2 * i2 + 1) * h2)
    simp only [map_mul, map_ofNat, map_one] at h
    exact h
  obtain ⟨G, hG0, hG⟩ := b12br_sqrt_exists (C (i2 ^ 2)) h4
    (1 + PowerSeries.C (2 * (1 + X)) * PowerSeries.X
      + PowerSeries.C (X ^ 2 + 6 * X + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * X) * PowerSeries.X ^ 3)
    (by simp [PowerSeries.constantCoeff_X])
  have hBr := b12br_bridge2 p hp hp5 hpp u th hu0 hu1 hur hth0 hth1 hrel G hG0 hG
  have h2u : IsUnit (2 : B) := b12br_isUnit _ i2 h2
  have hmap : PowerSeries.map (evalRingHom z) G = Gz := by
    apply b12br_sqrt_unique h2u _ _ _ _ hGz0 _ hGz
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one]
    · have h := congrArg (PowerSeries.map (evalRingHom z)) hG
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        coe_evalRingHom, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X, eval_ofNat] at h
      simp only [map_mul, map_add, map_pow, map_one]
      linear_combination h
  have hc : PowerSeries.coeff (p - 1) Gz = eval z (PowerSeries.coeff (p - 1) G) := by
    rw [← hmap, PowerSeries.coeff_map, coe_evalRingHom]
  rw [hc]
  have h := congrArg (eval z) hBr
  simp only [eval_mul, eval_sub, eval_finset_sum, eval_C, eval_pow, eval_X, eval_ofNat,
    eval_natCast] at h
  linear_combination h
end
section
namespace OMA.B12e
theorem b12e_bridges {O : Type*} [CommRing O] (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpm : p = 2 * m + 1) (B : Type*) [CommRing B] (f : O →+* B)
    (hf : ∀ x : O, f x = 0 ↔ (p : O) ^ 2 ∣ x)
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n)))
    (i2 z : O) (h2 : 2 * i2 = 1)
    (G : PowerSeries O) (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (1 + PowerSeries.C (i2 ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
      + PowerSeries.C (i2 * (z * (1 + z))) * PowerSeries.X ^ 2
      + PowerSeries.C (i2 ^ 2 * z ^ 2) * PowerSeries.X ^ 3) = 1)
    (K : PowerSeries O) (hK0 : PowerSeries.constantCoeff K = 1)
    (hK : K ^ 2 * (1 + PowerSeries.C (2 * (1 + z)) * PowerSeries.X
      + PowerSeries.C (z ^ 2 + 6 * z + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * z) * PowerSeries.X ^ 3) = 1) :
    (p : O) ^ 2 ∣ 5 * PowerSeries.coeff m G - (5 * ∑ n ∈ Finset.range p, u n * z ^ n
        - 2 * (p : O) * ∑ n ∈ Finset.range p, th n * z ^ n) ∧
    (p : O) ^ 2 ∣ 5 * PowerSeries.coeff (p - 1) K - (5 * ∑ n ∈ Finset.range p, u n * z ^ n
        - (p : O) * ∑ n ∈ Finset.range p, th n * z ^ n) := by
  have hpp : ((p : ℕ) : B) ^ 2 = 0 := by
    rw [← map_natCast f p, ← map_pow]
    exact (hf _).mpr dvd_rfl
  have hur' : ∀ n : ℕ, ((n : B) + 2) ^ 2 * f (u (n + 2))
      = (11 * (n : B) ^ 2 + 33 * n + 25) * f (u (n + 1)) + ((n : B) + 1) ^ 2 * f (u n) := by
    intro n
    have h := congrArg f (hur n)
    simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one] at h
    exact h
  have hrel' : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * f (th (n + 2))
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * f (th (n + 1)) + ((n : B) + 1) ^ 2 * f (th n)
        - 2 * ((n : B) + 2) * f (u (n + 2)) + (22 * (n : B) + 33) * f (u (n + 1))
        + 2 * ((n : B) + 1) * f (u n))) = 0 := by
    intro n hn
    have h := (hf _).mpr (hrel n hn)
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one] at h
    exact h
  have hu0' : f (u 0) = 1 := by rw [hu0, map_one]
  have hu1' : f (u 1) = 3 := by rw [hu1, map_ofNat]
  have hth0' : f (th 0) = 0 := by rw [hth0, map_zero]
  have hth1' : f (th 1) = 5 := by rw [hth1, map_ofNat]
  have hF : f (∑ n ∈ Finset.range p, u n * z ^ n) = ∑ n ∈ Finset.range p, f (u n) * f z ^ n := by
    rw [map_sum]
    simp only [map_mul, map_pow]
  have hT : f (∑ n ∈ Finset.range p, th n * z ^ n)
      = ∑ n ∈ Finset.range p, f (th n) * f z ^ n := by
    rw [map_sum]
    simp only [map_mul, map_pow]
  constructor
  · have h2' : 2 * f i2 = 1 := by
      have h := congrArg f h2
      simp only [map_mul, map_ofNat, map_one] at h
      exact h
    have hG0' : PowerSeries.constantCoeff (PowerSeries.map f G) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one]
    have hG' : PowerSeries.map f G ^ 2 * (1 + PowerSeries.C (f i2 ^ 2 * (1 + 6 * f z + f z ^ 2))
        * PowerSeries.X + PowerSeries.C (f i2 * (f z * (1 + f z))) * PowerSeries.X ^ 2
        + PowerSeries.C (f i2 ^ 2 * f z ^ 2) * PowerSeries.X ^ 3) = 1 := by
      have h := congrArg (PowerSeries.map f) hG
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        map_ofNat] at h ⊢
      linear_combination h
    have hb := b12br_bridge1_eval p m hp hp5 hpm hpp (fun n => f (u n)) (fun n => f (th n))
      hu0' hu1' hur' hth0' hth1' hrel' (f i2) h2' (f z) (PowerSeries.map f G) hG0' hG'
    rw [PowerSeries.coeff_map] at hb
    beta_reduce at hb
    rw [← hf]
    simp only [map_sub, map_mul, map_ofNat, map_natCast]
    rw [hF, hT]
    linear_combination hb
  · have hK0' : PowerSeries.constantCoeff (PowerSeries.map f K) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hK0, map_one]
    have hK' : PowerSeries.map f K ^ 2 * (1 + PowerSeries.C (2 * (1 + f z)) * PowerSeries.X
        + PowerSeries.C (f z ^ 2 + 6 * f z + 1) * PowerSeries.X ^ 2
        + PowerSeries.C (4 * f z) * PowerSeries.X ^ 3) = 1 := by
      have h := congrArg (PowerSeries.map f) hK
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        map_ofNat] at h ⊢
      linear_combination h
    have hb := b12br_bridge2_eval p hp hp5 hpp (fun n => f (u n)) (fun n => f (th n))
      hu0' hu1' hur' hth0' hth1' hrel' (f z) (PowerSeries.map f K) hK0' hK'
    rw [PowerSeries.coeff_map] at hb
    beta_reduce at hb
    rw [← hf]
    simp only [map_sub, map_mul, map_ofNat, map_natCast]
    rw [hF, hT]
    linear_combination hb
theorem b12e_core {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (k : O) (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4
      + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t : O) (ht : t = -z) (b2 b4 b6 : O) (hb2 : b2 = t ^ 2 - 6 * t + 1)
    (hb4 : b4 = -(t * (1 - t))) (hb6 : b6 = t ^ 2)
    (m0 n0 : ℤ) (hmn : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p)
    (la lb : O) (hll : la * lb = p) (hlb : IsUnit lb)
    (hglob : ∃ A B : Polynomial O, A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧
      IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2 * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4) * A * B ^ 3 + Polynomial.C b6 * B ^ 4) ∧
      ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 →
        A.coeff 0 = 0 ∧ A.eval t = t * B.eval t) ∧
      ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 →
        A.coeff 0 = t * B.coeff 0 ∧ A.eval t = 0))
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n))) :
    ∃ g H a b : O, IsUnit a ∧ IsUnit b ∧ IsUnit z ∧
      (p : O) ^ 2 ∣ g ^ 2 * a - b * lb ^ 2 ∧
      (p : O) ^ 2 ∣ 5 * g - (5 * ∑ n ∈ Finset.range p, u n * z ^ n
        - 2 * (p : O) * ∑ n ∈ Finset.range p, th n * z ^ n) ∧
      (p : O) ^ 2 ∣ 5 * (z ^ (p - 1) * H) - (5 * ∑ n ∈ Finset.range p, u n * z ^ n
        - (p : O) * ∑ n ∈ Finset.range p, th n * z ^ n) ∧
      (p % 5 = 1 → (p : O) ^ 2 ∣ H ^ 2 * b ^ 2 * 1 - a ^ 2 * lb ^ 2 ∧
        (p : O) ∣ a * z ^ p - 1 * z * b) ∧
      (p % 5 = 4 → (p : O) ^ 2 ∣ H ^ 2 * b ^ 2 * z ^ 2 - a ^ 2 * lb ^ 2 ∧
        (p : O) ∣ a * z ^ p - (-1) * z * b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by omega
  have hzu : IsUnit z := b12e_zunit k t10 z hk ht10 hz
  have htu : IsUnit t := by rw [ht]; exact hzu.neg
  have hb6u : IsUnit b6 := by rw [hb6]; exact htu.pow 2
  have h2 : 2 * (5 * t10) = 1 := by linear_combination ht10
  have hi4 : 4 * (5 * t10) ^ 2 = 1 := by linear_combination (2 * (5 * t10) + 1) * h2
  obtain ⟨A, Bq, hAdeg, hAp, hAi, hBdeg, hB0, hBi, hDGL, hcs1, hcs4⟩ := hglob
  obtain ⟨G, hG0, hG⟩ := b12br_sqrt_exists ((5 * t10) ^ 2) hi4
    (1 + PowerSeries.C ((5 * t10) ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
      + PowerSeries.C ((5 * t10) * (z * (1 + z))) * PowerSeries.X ^ 2
      + PowerSeries.C ((5 * t10) ^ 2 * z ^ 2) * PowerSeries.X ^ 3)
    (by simp [PowerSeries.constantCoeff_X])
  have hFQ : ((1 + Polynomial.C ((5 * t10) ^ 2 * b2) * Polynomial.X
      + Polynomial.C (2 * (5 * t10) ^ 2 * b4) * Polynomial.X ^ 2
      + Polynomial.C ((5 * t10) ^ 2 * b6) * Polynomial.X ^ 3 : Polynomial O) : PowerSeries O)
      = 1 + PowerSeries.C ((5 * t10) ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
        + PowerSeries.C ((5 * t10) * (z * (1 + z))) * PowerSeries.X ^ 2
        + PowerSeries.C ((5 * t10) ^ 2 * z ^ 2) * PowerSeries.X ^ 3 := by
    have e1 : (5 * t10) ^ 2 * b2 = (5 * t10) ^ 2 * (1 + 6 * z + z ^ 2) := by rw [hb2, ht]; ring
    have e2 : 2 * (5 * t10) ^ 2 * b4 = (5 * t10) * (z * (1 + z)) := by
      rw [hb4, ht]
      linear_combination ((5 * t10) * z * (1 + z)) * h2
    have e3 : (5 * t10) ^ 2 * b6 = (5 * t10) ^ 2 * z ^ 2 := by rw [hb6, ht]; ring
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_one]
    rw [e1, e2, e3]
  have hL1 := OMA.B12lok.b12lok_L1app p hp5 m hm hloc hnu b2 b4 b6 ((5 * t10) ^ 2) hi4 _ rfl _ rfl
    G hG0 (by rw [hFQ]; exact hG) la lb hll hlb A Bq hAdeg hAp hAi hBdeg hB0 hBi hDGL
  obtain ⟨ib6, hib6⟩ := hb6u.exists_left_inv
  have hqc : ((4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2
      + Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6 : Polynomial O) : PowerSeries O)
      = 4 * PowerSeries.X ^ 3 + PowerSeries.C b2 * PowerSeries.X ^ 2
        + PowerSeries.C (2 * b4) * PowerSeries.X + PowerSeries.C b6 := by
    have h4C : (4 : Polynomial O) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
    rw [h4C]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X]
    rw [show (PowerSeries.C (4 : O)) = 4 from map_ofNat _ 4]
  obtain ⟨H, hH0, hH⟩ := b12br_sqrt_exists ((5 * t10) ^ 2) hi4
    (PowerSeries.C ib6 * (4 * PowerSeries.X ^ 3 + PowerSeries.C b2 * PowerSeries.X ^ 2
        + PowerSeries.C (2 * b4) * PowerSeries.X + PowerSeries.C b6))
    (by simp [PowerSeries.constantCoeff_X, hib6])
  have hHq : H ^ 2 * ((4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2
      + Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6 : Polynomial O) : PowerSeries O)
      = PowerSeries.C b6 := by
    rw [hqc]
    have hCC : PowerSeries.C ib6 * PowerSeries.C b6 = (1 : PowerSeries O) := by
      rw [← map_mul, hib6, map_one]
    linear_combination (PowerSeries.C b6) * hH - (H ^ 2 * (4 * PowerSeries.X ^ 3
      + PowerSeries.C b2 * PowerSeries.X ^ 2 + PowerSeries.C (2 * b4) * PowerSeries.X
      + PowerSeries.C b6)) * hCC
  have hL2 : ∀ hqhu : IsUnit (4 * A.coeff 0 ^ 3 + b2 * A.coeff 0 ^ 2 * Bq.coeff 0 +
      2 * b4 * A.coeff 0 * Bq.coeff 0 ^ 2 + b6 * Bq.coeff 0 ^ 3),
      (p : O) ^ 2 ∣ (PowerSeries.coeff (p - 1) H) ^ 2 * (4 * A.coeff 0 ^ 3 +
        b2 * A.coeff 0 ^ 2 * Bq.coeff 0 + 2 * b4 * A.coeff 0 * Bq.coeff 0 ^ 2 +
        b6 * Bq.coeff 0 ^ 3) - b6 * (A.coeff p) ^ 2 * Bq.coeff 0 * lb ^ 2 := fun hqhu =>
    OMA.B12lok.b12lok_L2app p hp5 hloc hnu b2 b4 b6 _ rfl t htu hb6 H hH0 hHq la lb hll hlb
      A Bq hAdeg hAp hAi hBdeg hB0 hBi hDGL _ rfl hqhu
  have hK0 : PowerSeries.constantCoeff (PowerSeries.rescale z H) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hH0]
  have hK : (PowerSeries.rescale z H) ^ 2 * (1 + PowerSeries.C (2 * (1 + z)) * PowerSeries.X
      + PowerSeries.C (z ^ 2 + 6 * z + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * z) * PowerSeries.X ^ 3) = 1 := by
    have h := congrArg (PowerSeries.rescale z) hHq
    rw [hqc, hb2, hb4, hb6, ht] at h
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat,
      PowerSeries.rescale_X, b12e_rescale_C] at h
    have hCz : PowerSeries.C ib6 * PowerSeries.C z ^ 2 = (1 : PowerSeries O) := by
      have h' := congrArg PowerSeries.C hib6
      rw [hb6, ht] at h'
      simp only [map_mul, map_pow, map_neg, map_one] at h'
      linear_combination h'
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
    linear_combination (PowerSeries.C ib6) * h - ((PowerSeries.rescale z H) ^ 2 *
      (1 + 2 * (1 + PowerSeries.C z) * PowerSeries.X
        + (PowerSeries.C z ^ 2 + 6 * PowerSeries.C z + 1) * PowerSeries.X ^ 2
        + 4 * PowerSeries.C z * PowerSeries.X ^ 3) - 1) * hCz
  obtain ⟨hbr1, hbr2⟩ := b12e_bridges p m hp (by omega) hm (O ⧸ Ideal.span {(p : O) ^ 2})
    (Ideal.Quotient.mk _) (fun x => Ideal.Quotient.eq_zero_iff_dvd _ _) u th hu0 hu1 hur hth0
    hth1 hrel (5 * t10) z h2 G hG0 hG (PowerSeries.rescale z H) hK0 hK
  rw [PowerSeries.coeff_rescale] at hbr2
  obtain ⟨hcase1, hcase4, hcase0⟩ := b12e_case5 m0 n0 p hmn
  have hj : (m0 - 2 * n0) % 5 = 0 ∨ (m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 2 ∨
      (m0 - 2 * n0) % 5 = 3 ∨ (m0 - 2 * n0) % 5 = 4 := by omega
  have hp5ne : p % 5 ≠ 0 := by
    intro h
    have h5 : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5
    omega
  have htp : t ^ p = -(z ^ p) := by
    rw [ht]
    exact Odd.neg_pow ⟨m, hm⟩ z
  have eA := b12e_evalA (p : O) (p - 1) A (by omega) (fun i hi1 hi2 => hAi i hi1 (by omega)) t
  rw [Nat.sub_add_cancel hp.one_lt.le] at eA
  obtain ⟨c1, hc1⟩ := eA
  obtain ⟨c2, hc2⟩ := b12e_evalB (p : O) Bq hBi t
  refine ⟨PowerSeries.coeff m G, PowerSeries.coeff (p - 1) H, A.coeff p, Bq.coeff 0, hAp, hB0,
    hzu, hL1, hbr1, hbr2, ?_, ?_⟩
  · intro h51
    have hjj : (m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 := by
      rcases hj with h | h | h | h | h
      · exact absurd (hcase0 h) hp5ne
      · exact Or.inl h
      · have := hcase4 (Or.inl h); omega
      · have := hcase4 (Or.inr h); omega
      · exact Or.inr h
    obtain ⟨hA0, hAt⟩ := hcs1 hjj
    have hqh : 4 * A.coeff 0 ^ 3 + b2 * A.coeff 0 ^ 2 * Bq.coeff 0 +
        2 * b4 * A.coeff 0 * Bq.coeff 0 ^ 2 + b6 * Bq.coeff 0 ^ 3 = b6 * Bq.coeff 0 ^ 3 := by
      rw [hA0]; ring
    have h2' := hL2 (by rw [hqh]; exact hb6u.mul (hB0.pow 3))
    rw [hqh] at h2'
    refine ⟨b12e_dvd_cancel _ (b6 * Bq.coeff 0) _ (hb6u.mul hB0) ?_, ?_⟩
    · obtain ⟨c, hc⟩ := h2'
      exact ⟨c, by linear_combination hc⟩
    · exact ⟨c1 + z * c2, by
        linear_combination hc1 + z * hc2 - hAt + hA0 + A.coeff p * htp
          - Polynomial.eval t Bq * ht⟩
  · intro h54
    have hjj : (m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 := by
      rcases hj with h | h | h | h | h
      · exact absurd (hcase0 h) hp5ne
      · have := hcase1 (Or.inl h); omega
      · exact Or.inl h
      · exact Or.inr h
      · have := hcase1 (Or.inr h); omega
    obtain ⟨hA0, hAt⟩ := hcs4 hjj
    have hqh : 4 * A.coeff 0 ^ 3 + b2 * A.coeff 0 ^ 2 * Bq.coeff 0 +
        2 * b4 * A.coeff 0 * Bq.coeff 0 ^ 2 + b6 * Bq.coeff 0 ^ 3
        = b6 * z ^ 2 * Bq.coeff 0 ^ 3 := by
      rw [hA0, hb2, hb4, hb6, ht]; ring
    have h2' := hL2 (by rw [hqh]; exact (hb6u.mul (hzu.pow 2)).mul (hB0.pow 3))
    rw [hqh] at h2'
    refine ⟨b12e_dvd_cancel _ (b6 * Bq.coeff 0) _ (hb6u.mul hB0) ?_, ?_⟩
    · obtain ⟨c, hc⟩ := h2'
      exact ⟨c, by linear_combination hc⟩
    · exact ⟨c1, by
        linear_combination hc1 - hAt + hA0 + A.coeff p * htp + Bq.coeff 0 * ht⟩
theorem b12e_kern {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (k : O) (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4
      + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t : O) (ht : t = -z) (b2 b4 b6 : O) (hb2 : b2 = t ^ 2 - 6 * t + 1)
    (hb4 : b4 = -(t * (1 - t))) (hb6 : b6 = t ^ 2)
    (m0 n0 : ℤ) (hmn : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p)
    (la lb : O) (hll : la * lb = p) (hlb : IsUnit lb)
    (hglob : ∃ A B : Polynomial O, A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧
      IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2 * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4) * A * B ^ 3 + Polynomial.C b6 * B ^ 4) ∧
      ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 →
        A.coeff 0 = 0 ∧ A.eval t = t * B.eval t) ∧
      ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 →
        A.coeff 0 = t * B.coeff 0 ∧ A.eval t = 0))
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n))) :
    (p % 5 = 1 → (p : O) ^ 2 ∣ ((∑ n ∈ Finset.range p, u n * z ^ n) ^ 6
        - 2 * (p : O) * (∑ n ∈ Finset.range p, u n * z ^ n) ^ 5
          * ∑ n ∈ Finset.range p, th n * z ^ n) * z ^ 2 - (z ^ p) ^ 2 * lb ^ 6) ∧
    (p % 5 = 4 → (p : O) ^ 2 ∣ ((∑ n ∈ Finset.range p, u n * z ^ n) ^ 6
        - 2 * (p : O) * (∑ n ∈ Finset.range p, u n * z ^ n) ^ 5
          * ∑ n ∈ Finset.range p, th n * z ^ n) * z ^ 4 - (z ^ p) ^ 2 * lb ^ 6) := by
  obtain ⟨g, H, a, b, ha, hb, hzu, hL1, hB1, hB2, h1, h4⟩ := b12e_core p hp13 hloc hnu k hk t10
    ht10 z hz t ht b2 b4 b6 hb2 hb4 hb6 m0 n0 hmn la lb hll hlb hglob u th hu0 hu1 hur hth0 hth1
    hrel
  have h5 : IsUnit (5 : O) := IsUnit.of_mul_eq_one (2 * t10) (by linear_combination ht10)
  have hzz : z ^ (p - 1) * z = z ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
  constructor
  · intro h51
    obtain ⟨c, hc⟩ := b12e_finK p g H a b lb _ _ (z ^ (p - 1)) 1 ha hb h5 hL1 (h1 h51).1 hB1 hB2
    exact ⟨z ^ 2 * c, by linear_combination z ^ 2 * hc + (z ^ (p - 1) * z + z ^ p) * lb ^ 6 * hzz⟩
  · intro h54
    obtain ⟨c, hc⟩ := b12e_finK p g H a b lb _ _ (z ^ (p - 1)) (z ^ 2) ha hb h5 hL1 (h4 h54).1 hB1
      hB2
    exact ⟨z ^ 2 * c, by linear_combination z ^ 2 * hc + (z ^ (p - 1) * z + z ^ p) * lb ^ 6 * hzz⟩
theorem b12e_satzE {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (k : O) (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4
      + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t : O) (ht : t = -z) (b2 b4 b6 : O) (hb2 : b2 = t ^ 2 - 6 * t + 1)
    (hb4 : b4 = -(t * (1 - t))) (hb6 : b6 = t ^ 2)
    (gt : O) (hgt : 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5
      + 4 * k ^ 6 + 3 * k ^ 7)
    (m0 n0 : ℤ) (hmn : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p)
    (la lb : O) (hla : la = m0 + n0 * gt) (hll : la * lb = p) (hlb : IsUnit lb)
    (hglob : ∃ A B : Polynomial O, A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧
      IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2 * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4) * A * B ^ 3 + Polynomial.C b6 * B ^ 4) ∧
      ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 →
        A.coeff 0 = 0 ∧ A.eval t = t * B.eval t) ∧
      ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 →
        A.coeff 0 = t * B.coeff 0 ∧ A.eval t = 0))
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n)))
    (s : O) (hM : (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) * (z ^ p - s)
      + (p : O) * z ^ p * ∑ n ∈ Finset.range p, th n * z ^ n) :
    (p % 5 = 1 → (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 6 * z ^ 2 - lb ^ 6 * s ^ 2 ∧
      (p : O) ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 * z - lb ^ 2 * s) ∧
    (p % 5 = 4 → (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 6 * z ^ 4 - lb ^ 6 * s ^ 2 ∧
      (p : O) ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 * z + lb ^ 2 * s) := by
  obtain ⟨g, H, a, b, ha, hb, hzu, hL1, hB1, hB2, h1, h4⟩ := b12e_core p hp13 hloc hnu k hk t10
    ht10 z hz t ht b2 b4 b6 hb2 hb4 hb6 m0 n0 hmn la lb hll hlb hglob u th hu0 hu1 hur hth0 hth1
    hrel
  obtain ⟨hK1, hK4⟩ := b12e_kern p hp13 hloc hnu k hk t10 ht10 z hz t ht b2 b4 b6 hb2 hb4 hb6
    m0 n0 hmn la lb hll hlb hglob u th hu0 hu1 hur hth0 hth1 hrel
  have h5 : IsUnit (5 : O) := IsUnit.of_mul_eq_one (2 * t10) (by linear_combination ht10)
  have hg : (p : O) ∣ g - ∑ n ∈ Finset.range p, u n * z ^ n := by
    obtain ⟨c, hc⟩ := hB1
    exact b12e_dvd_cancel _ 5 _ h5
      ⟨(p : O) * c - 2 * ∑ n ∈ Finset.range p, th n * z ^ n, by linear_combination hc⟩
  constructor
  · intro h51
    obtain ⟨hd, hE⟩ := b12e_finE p hloc hnu _ _ (z ^ 2) (z ^ p) s lb (hzu.pow p) hlb (hK1 h51) hM
    refine ⟨hE, ?_⟩
    obtain ⟨c, hc⟩ := b12e_finP p g _ a b lb z (z ^ p) s 1 ha hg hL1 (h1 h51).2 (one_pow 2) hd
    exact ⟨c, by linear_combination hc⟩
  · intro h54
    obtain ⟨hd, hE⟩ := b12e_finE p hloc hnu _ _ (z ^ 4) (z ^ p) s lb (hzu.pow p) hlb (hK4 h54) hM
    refine ⟨hE, ?_⟩
    obtain ⟨c, hc⟩ := b12e_finP p g _ a b lb z (z ^ p) s (-1) ha hg hL1 (h4 h54).2 (by norm_num) hd
    exact ⟨c, by linear_combination hc⟩
theorem b12e_satzE_fix {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (k : O) (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4
      + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t : O) (ht : t = -z) (b2 b4 b6 : O) (hb2 : b2 = t ^ 2 - 6 * t + 1)
    (hb4 : b4 = -(t * (1 - t))) (hb6 : b6 = t ^ 2)
    (gt : O) (hgt : 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5
      + 4 * k ^ 6 + 3 * k ^ 7)
    (m0 n0 : ℤ) (hmn : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p)
    (la lb : O) (hla : la = m0 + n0 * gt) (hll : la * lb = p) (hlb : IsUnit lb)
    (hglob : ∃ A B : Polynomial O, A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧
      IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2 * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4) * A * B ^ 3 + Polynomial.C b6 * B ^ 4) ∧
      ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 →
        A.coeff 0 = 0 ∧ A.eval t = t * B.eval t) ∧
      ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 →
        A.coeff 0 = t * B.coeff 0 ∧ A.eval t = 0))
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n)))
    (s : O) (hM : (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) * (z ^ p - s)
      + (p : O) * z ^ p * ∑ n ∈ Finset.range p, th n * z ^ n)
    (hs1 : p % 5 = 1 → s = z) (hs4 : p % 5 = 4 → s * z = -1) :
    (p % 5 = 1 → (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 - lb ^ 2) ∧
    (p % 5 = 4 → (p : O) ^ 2 ∣ (z * ∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 - lb ^ 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨E1, E4⟩ := b12e_satzE p hp13 hloc hnu k hk t10 ht10 z hz t ht b2 b4 b6 hb2 hb4 hb6 gt
    hgt m0 n0 hmn la lb hla hll hlb hglob u th hu0 hu1 hur hth0 hth1 hrel s hM
  have hzu : IsUnit z := b12e_zunit k t10 z hk ht10 hz
  have h3 : IsUnit (3 : O) := by
    have h := b12e_unit_nat p hloc hnu 3
      ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
    exact_mod_cast h
  constructor
  · intro h51
    obtain ⟨hE, hP⟩ := E1 h51
    have hs := hs1 h51
    rw [hs] at hE hP
    apply b12e_finF p _ _ h3 (hlb.pow 2)
    · obtain ⟨c, hc⟩ := hE
      exact b12e_dvd_cancel _ (z ^ 2) _ (hzu.pow 2) ⟨c, by linear_combination hc⟩
    · obtain ⟨c, hc⟩ := hP
      exact b12e_dvd_cancel _ z _ hzu ⟨c, by linear_combination hc⟩
  · intro h54
    obtain ⟨hE, hP⟩ := E4 h54
    have hs := hs4 h54
    apply b12e_finF p _ _ h3 (hlb.pow 2)
    · obtain ⟨c, hc⟩ := hE
      exact ⟨z ^ 2 * c, by linear_combination z ^ 2 * hc + lb ^ 6 * (s * z - 1) * hs⟩
    · obtain ⟨c, hc⟩ := hP
      exact ⟨z * c, by linear_combination z * hc - lb ^ 2 * hs⟩
end OMA.B12e
end
section
namespace OMA.H4
open OMA.S_oeis_a329478
def Fq (n k : ℕ) : ℚ := ((n.choose k : ℕ) : ℚ) ^ 2 * ((n + k).choose k : ℕ)
def Qq (n k : ℕ) : ℚ := (k : ℚ) ^ 2 + 6 * k * n + 7 * k - 11 * (n : ℚ) ^ 2 - 37 * n - 30
def Gq (n k : ℕ) : ℚ :=
  (k : ℚ) * Qq n k * (((n + 1).choose (k - 1) : ℕ) : ℚ) ^ 2 * ((n + k).choose k : ℕ) / ((n : ℚ) + 1)
lemma key_alg (N J u w c0 c1 c2 w1 w2 w1' : ℚ) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (h2 : (N + 2) * u = c2 * (J + 1)) (h1 : c1 * (J + 1) = u * (N + 1 - J))
    (h0 : c0 * (N + 1) = c1 * (N - J)) (hw1 : w * (N + J + 2) = w1 * (N + 1))
    (hw2 : w1 * (N + J + 3) = w2 * (N + 2)) (hw1' : (N + J + 2) * w = w1' * (J + 2)) :
    (N + 2) ^ 2 * (c2 ^ 2 * w2) - (11 * N ^ 2 + 33 * N + 25) * (c1 ^ 2 * w1)
        - (N + 1) ^ 2 * (c0 ^ 2 * w)
      = (J + 2) * ((J + 2) ^ 2 + 6 * (J + 2) * N + 7 * (J + 2) - 11 * N ^ 2 - 37 * N - 30)
            * c1 ^ 2 * w1' / (N + 1)
        - (J + 1) * ((J + 1) ^ 2 + 6 * (J + 1) * N + 7 * (J + 1) - 11 * N ^ 2 - 37 * N - 30)
            * u ^ 2 * w / (N + 1) := by
  have hJ1 : J + 1 ≠ 0 := by intro h; linarith
  have hJ2 : J + 2 ≠ 0 := by intro h; linarith
  have hN1 : N + 1 ≠ 0 := by intro h; linarith
  have hN2 : N + 2 ≠ 0 := by intro h; linarith
  have e2 : c2 = (N + 2) * u / (J + 1) := by rw [eq_div_iff hJ1]; exact h2.symm
  have e1 : c1 = u * (N + 1 - J) / (J + 1) := by rw [eq_div_iff hJ1]; exact h1
  have e0 : c0 = c1 * (N - J) / (N + 1) := by rw [eq_div_iff hN1]; exact h0
  have ew1 : w1 = w * (N + J + 2) / (N + 1) := by rw [eq_div_iff hN1]; exact hw1.symm
  have ew2 : w2 = w1 * (N + J + 3) / (N + 2) := by rw [eq_div_iff hN2]; exact hw2.symm
  have ew1' : w1' = (N + J + 2) * w / (J + 2) := by rw [eq_div_iff hJ2]; exact hw1'.symm
  subst e0 ew2
  subst e1 e2 ew1 ew1'
  field_simp
  ring
lemma local_id (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * Fq (n + 2) k - (11 * (n : ℚ) ^ 2 + 33 * n + 25) * Fq (n + 1) k
        - ((n : ℚ) + 1) ^ 2 * Fq n k
      = Gq n (k + 1) - Gq n k := by
  rcases k with _ | j
  · have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
    simp [Fq, Gq, Qq]
    field_simp
    ring
  · have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have r2 : ((n : ℚ) + 2) * (((n + 1).choose j : ℕ) : ℚ)
        = (((n + 2).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) := by
      have h : (n + 2) * (n + 1).choose j = (n + 2).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq (n + 1) j
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have r1 : (((n + 1).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1)
        = (((n + 1).choose j : ℕ) : ℚ) * ((n : ℚ) + 1 - j) := by
      by_cases hjn : j ≤ n + 1
      · have h := Nat.choose_succ_right_eq (n + 1) j
        have h' := congrArg (Nat.cast : ℕ → ℚ) h
        push_cast [Nat.cast_sub hjn] at h'
        linear_combination h'
      · rw [Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 < j by omega)]
        simp
    have r0 : (((n).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 1)
        = (((n + 1).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) - j) := by
      by_cases hjn : j ≤ n
      · have h := Nat.choose_mul_succ_eq n (j + 1)
        rw [show n + 1 - (j + 1) = n - j by omega] at h
        have h' := congrArg (Nat.cast : ℕ → ℚ) h
        push_cast [Nat.cast_sub hjn] at h'
        linear_combination h'
      · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega)]
        simp
    have rw1 : (((n + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + j + 2)
        = (((n + 1 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 1) := by
      have h := Nat.choose_mul_succ_eq (n + (j + 1)) (j + 1)
      rw [show n + (j + 1) + 1 - (j + 1) = n + 1 by omega,
        show n + (j + 1) + 1 = n + 1 + (j + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have rw2 : (((n + 1 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + j + 3)
        = (((n + 2 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 2) := by
      have h := Nat.choose_mul_succ_eq (n + 1 + (j + 1)) (j + 1)
      rw [show n + 1 + (j + 1) + 1 - (j + 1) = n + 2 by omega,
        show n + 1 + (j + 1) + 1 = n + 2 + (j + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have rw1' : ((n : ℚ) + j + 2) * (((n + (j + 1)).choose (j + 1) : ℕ) : ℚ)
        = (((n + (j + 1 + 1)).choose (j + 1 + 1) : ℕ) : ℚ) * ((j : ℚ) + 2) := by
      have h := Nat.add_one_mul_choose_eq (n + (j + 1)) (j + 1)
      rw [show n + (j + 1) + 1 = n + (j + 1 + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have K := key_alg (n : ℚ) (j : ℚ) _ _ _ _ _ _ _ _ hn hj r2 r1 r0 rw1 rw2 rw1'
    simp only [Fq, Gq, Qq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linear_combination K
lemma beta_q (m M : ℕ) (h : m ≤ M) :
    ((beta m : ℤ) : ℚ) = ∑ k ∈ Finset.range (M + 1), Fq m k := by
  have e : ((beta m : ℤ) : ℚ) = ∑ k ∈ Finset.range (m + 1), Fq m k := by
    simp only [beta, Fq, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  rw [e]
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    simp [Fq, Nat.choose_eq_zero_of_lt (show m < k by omega)]
theorem beta_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * beta (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * beta (n + 1) + ((n : ℤ) + 1) ^ 2 * beta n := by
  have key : ((n : ℚ) + 2) ^ 2 * ((beta (n + 2) : ℤ) : ℚ)
      = (11 * (n : ℚ) ^ 2 + 33 * n + 25) * ((beta (n + 1) : ℤ) : ℚ)
        + ((n : ℚ) + 1) ^ 2 * ((beta n : ℤ) : ℚ) := by
    rw [beta_q (n + 2) (n + 2) le_rfl, beta_q (n + 1) (n + 2) (by omega),
      beta_q n (n + 2) (by omega)]
    have hs : ∑ k ∈ Finset.range (n + 2 + 1), (((n : ℚ) + 2) ^ 2 * Fq (n + 2) k
        - (11 * (n : ℚ) ^ 2 + 33 * n + 25) * Fq (n + 1) k - ((n : ℚ) + 1) ^ 2 * Fq n k)
        = Gq n (n + 2 + 1) - Gq n 0 := by
      rw [← Finset.sum_range_sub (Gq n) (n + 2 + 1)]
      exact Finset.sum_congr rfl (fun k _ => local_id n k)
    have hG0 : Gq n 0 = 0 := by unfold Gq; simp
    have hc : (n + 1).choose (n + 2 + 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hG3 : Gq n (n + 2 + 1) = 0 := by unfold Gq; rw [hc]; simp
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hG0, hG3] at hs
    linear_combination hs
  exact_mod_cast key
theorem beta_zero : beta 0 = 1 := by
  simp [beta]
theorem beta_one : beta 1 = 3 := by
  simp [beta, Finset.sum_range_succ]
lemma beta_zmod (p m : ℕ) : ((beta m : ℤ) : ZMod p)
    = ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ZMod p) ^ 2 * ((m + j).choose j : ℕ) := by
  simp only [beta, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
lemma luc (p a b : ℕ) [Fact p.Prime] :
    (((p * a).choose (p * b) : ℕ) : ZMod p) = ((a.choose b : ℕ) : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_mul_mul_modEq_choose_nat
theorem beta_pred_prime (p : ℕ) (hp : p.Prime) : ((beta (p - 1) : ℤ) : ZMod p) = 1 := by
  rw [beta_zmod]
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range (p - 1 + 1) := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  rw [← Finset.sum_subset hsub ?_]
  · simp
  · intro j hj hj0
    simp only [Finset.mem_range, Finset.mem_singleton] at hj hj0
    have hp2 := hp.two_le
    have hd : p ∣ (p - 1 + j).choose j := hp.dvd_choose (by omega) (by omega) (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    ring
theorem beta_prime (p : ℕ) (hp : p.Prime) : ((beta p : ℤ) : ZMod p) = 3 := by
  haveI := Fact.mk hp
  rw [beta_zmod]
  have hp0 := hp.ne_zero
  have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub ?_]
  · have h21 : (((p + p).choose p : ℕ) : ZMod p) = 2 := by
      have h := luc p 2 1
      rw [mul_one, mul_two] at h
      rw [h]
      simp
    have hn1 : (0 : ℕ) ∉ ({p} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [Finset.sum_insert hn1, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.choose_self, add_zero, Nat.cast_one, one_pow, mul_one,
      one_mul, h21]
    norm_num
  · intro j hj hjs
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hj hjs
    have hd : p ∣ p.choose j := hp.dvd_choose_self hjs.1 (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    ring
theorem beta_two_prime (p : ℕ) (hp : p.Prime) : ((beta (2 * p) : ℤ) : ZMod p) = 19 := by
  haveI := Fact.mk hp
  rw [beta_zmod]
  have hp0 := hp.ne_zero
  have hsub : ({0, p, 2 * p} : Finset ℕ) ⊆ Finset.range (2 * p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub ?_]
  · have h21 : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
      have h := luc p 2 1
      rw [mul_one, mul_comm p 2] at h
      rw [h]
      simp
    have h31 : (((2 * p + p).choose p : ℕ) : ZMod p) = 3 := by
      have h := luc p 3 1
      rw [mul_one, show p * 3 = 2 * p + p by ring] at h
      rw [h]
      simp
    have h42 : (((2 * p + 2 * p).choose (2 * p) : ℕ) : ZMod p) = 6 := by
      have h := luc p 4 2
      rw [show p * 4 = 2 * p + 2 * p by ring, show p * 2 = 2 * p by ring] at h
      rw [h, show Nat.choose 4 2 = 6 from rfl]
      simp
    have hn1 : (0 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    have hn2 : p ∉ ({2 * p} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    rw [h21, h31, h42]
    simp only [Nat.choose_zero_right, Nat.choose_self, add_zero, Nat.cast_one, one_pow, mul_one,
      one_mul]
    norm_num
  · intro x hx hxs
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hxs
    have hmod : x % p ≠ 0 := by
      intro h0
      have h1 := Nat.mod_add_div x p
      rw [h0, zero_add] at h1
      have h2 : x / p < 3 := Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨hx0, hxp, hx2⟩ := hxs
      generalize x / p = q at h1 h2
      interval_cases q <;> omega
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * p) (k := x) (p := p)
    rw [show 2 * p % p = 0 by simp, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hmod),
      zero_mul] at hL
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hL]
    simp
end OMA.H4
end
section
namespace OMA.B12ueb
open OMA.S_oeis_a329478 Polynomial
theorem b12u_unit_O {O : Type*} [CommRing O] (p : ℕ) (hp : p.Prime)
    (hloc : ∀ a : O, IsUnit a ∨ (p : O) ∣ a) (hnu : ¬ IsUnit (p : O)) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : O) := by
  rcases hloc n with h | ⟨c, hc⟩
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hn
    apply hnu
    have h1 : ((a : ℤ) : O) * (p : O) + ((b : ℤ) : O) * (n : O) = 1 := by
      have := congrArg (Int.cast : ℤ → O) hab
      push_cast at this
      exact this
    rw [hc] at h1
    exact IsUnit.of_mul_eq_one ((a : O) + (b : O) * c) (by linear_combination h1)
theorem b12u_pick {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [hpf : Fact p.Prime] (h13 : 13 ≤ p)
    (hloc : ∀ a : O, IsUnit a ∨ (p : O) ∣ a) (hnu : ¬ IsUnit (p : O))
    (k t z s : O) (th : ℕ → ℤ) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (ht : 10 * t = 1) (hz : z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hglob : ∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0))
    (hth0 : th 0 = 0) (hth1 : th 1 = 5) (hrel : ∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n))
    (hs1 : p % 5 = 1 → s = z) (hs4 : p % 5 = 4 → s * z = -1)
    (hM : (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n) * (z ^ p - s) +
      (p : O) * z ^ p * ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n)
    (x0 : ℤ) (gt : O) (hgt : 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7)
    (m0 n0 : ℤ) (hmn : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p) (la lb c : O) (hla : la = (m0 : O) + (n0 : O) * gt)
    (hll : la * lb = p) (hc : la = (p : O) * c) (hsum : la + lb = 2 * (x0 : O)) :
    (p % 5 = 1 → (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n) ^ 2 -
      ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) ∧
    (p % 5 = 4 → (p : O) ^ 2 ∣ (z * ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n) ^ 2 -
      ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) := by
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hpf.out.ne_zero
  have hlb : IsUnit lb := by
    refine IsUnit.of_mul_eq_one c ?_
    have h1 : (p : O) * (c * lb - 1) = 0 := by linear_combination lb * hc.symm + hll
    have h2 := (mul_eq_zero.mp h1).resolve_left hp0
    linear_combination h2
  have hg := hglob gt la lb m0 n0 hgt hmn hla hll hlb
  have hu0 : ((beta 0 : ℤ) : O) = 1 := by norm_num [beta]
  have hu1 : ((beta 1 : ℤ) : O) = 3 := by norm_num [beta, Finset.sum_range_succ]
  have hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * ((beta (n + 2) : ℤ) : O)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * ((beta (n + 1) : ℤ) : O) + ((n : O) + 1) ^ 2 * ((beta n : ℤ) : O) := by
    intro n
    have h := congrArg (Int.cast : ℤ → O) (OMA.H4.beta_rec n)
    push_cast at h
    exact h
  have hrel' : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * ((th (n + 2) : ℤ) : O)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * ((th (n + 1) : ℤ) : O) + ((n : O) + 1) ^ 2 * ((th n : ℤ) : O)
        - 2 * ((n : O) + 2) * ((beta (n + 2) : ℤ) : O) + (22 * (n : O) + 33) * ((beta (n + 1) : ℤ) : O)
        + 2 * ((n : O) + 1) * ((beta n : ℤ) : O))) := by
    intro n hn
    obtain ⟨d, hd⟩ := hrel n hn
    refine ⟨(d : O), ?_⟩
    have h := congrArg (Int.cast : ℤ → O) hd
    push_cast at h
    linear_combination (p : O) * h
  have hconc := OMA.B12e.b12e_satzE_fix (O := O) p h13 hloc hnu k (by linear_combination hk) t ht z hz (-z) rfl
    (z ^ 2 + 6 * z + 1) (z * (1 + z)) (z ^ 2) (by ring) (by ring) (by ring) gt hgt m0 n0 hmn la lb hla hll hlb
    hg (fun n => ((beta n : ℤ) : O)) (fun n => ((th n : ℤ) : O)) hu0 hu1 hur (by simp [hth0])
    (by simp [hth1]) hrel' s hM hs1 hs4
  have hZ : ((4 * x0 ^ 2 - 2 * p : ℤ) : O) = 4 * (x0 : O) ^ 2 - 2 * (p : O) := by push_cast; ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨d, hd⟩ := hconc.1 h
    refine ⟨d - c ^ 2, ?_⟩
    rw [hZ]
    linear_combination hd + (la + lb + 2 * (x0 : O)) * hsum - 2 * hll - (la + (p : O) * c) * hc
  · obtain ⟨d, hd⟩ := hconc.2 h
    refine ⟨d - c ^ 2, ?_⟩
    rw [hZ]
    linear_combination hd + (la + lb + 2 * (x0 : O)) * hsum - 2 * hll - (la + (p : O) * c) * hc
theorem b12u_H3_of_ext : ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    (∀ (gt la lb : O) (m0 n0 : ℤ), 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 → m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = p → la = (m0 : O) + (n0 : O) * gt → la * lb = p → IsUnit lb →
      ∃ A B : O[X], A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧
        B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
        (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C (z ^ 2 + 6 * z + 1) * X ^ 2 + C (2 * (z * (1 + z))) * X + C (z ^ 2)) =
          C (la ^ 2) * (4 * A ^ 3 * B + C (z ^ 2 + 6 * z + 1) * A ^ 2 * B ^ 2 + C (2 * (z * (1 + z))) * A * B ^ 3 + C (z ^ 2) * B ^ 4) ∧
        ((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4 → A.coeff 0 = 0 ∧ A.eval (-z) = -z * B.eval (-z)) ∧
        ((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3 → A.coeff 0 = -z * B.coeff 0 ∧ A.eval (-z) = 0)) →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 5 = 1 → s = z) → (p % 5 = 4 → s * z = -1) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = x0 ^ 2 + 15 * y0 ^ 2 →
      (p % 5 = 1 → (p : O) ^ 2 ∣ F ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) ∧
      (p % 5 = 4 → (p : O) ^ 2 ∣ (z * F) ^ 2 - ((4 * x0 ^ 2 - 2 * p : ℤ) : O)) := by
  intro p hp h13 O _ _ _ hloc hnu k t z s F Θ th hk ht hz hF hΘ hglob hth0 hth1 hrel hs1 hs4 hM x0 y0 hxy
  haveI := Fact.mk hp
  subst hF hΘ
  have h5n : ¬ (p : ℤ) ∣ 5 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  obtain ⟨i5, hi5⟩ := (b12u_unit_O p hp hloc hnu 5 h5n).exists_right_inv
  push_cast at hi5
  obtain ⟨gt, hgt⟩ : ∃ gt : O, 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 :=
    ⟨i5 * (2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7), by linear_combination (2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7) * hi5⟩
  have hgam : gt ^ 2 - gt + 4 = 0 := by
    have h25 : (25 : O) * (gt ^ 2 - gt + 4) = 0 := by
      linear_combination (5 * gt + (2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7) - 5) * hgt + (9*k ^ 6 + 15*k ^ 5 + 64*k ^ 4 - 28*k ^ 3 - 84*k ^ 2 + 71*k + 94) * hk
    rcases mul_eq_zero.mp h25 with h | h
    · norm_num at h
    · exact h
  have hxyO : (p : O) = (x0 : O) ^ 2 + 15 * (y0 : O) ^ 2 := by
    have := congrArg (Int.cast : ℤ → O) hxy
    push_cast at this
    exact this
  obtain ⟨l1, hl1⟩ : ∃ l : O, l = ((x0 - y0 : ℤ) : O) + ((2 * y0 : ℤ) : O) * gt := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l : O, l = ((x0 + y0 : ℤ) : O) + ((-2 * y0 : ℤ) : O) * gt := ⟨_, rfl⟩
  have h12 : l1 * l2 = p := by
    rw [hl1, hl2]; push_cast
    linear_combination (-4 * (y0 : O) ^ 2) * hgam - hxyO
  have hs12 : l1 + l2 = 2 * (x0 : O) := by rw [hl1, hl2]; push_cast; ring
  rcases hloc l1 with ⟨u, hu⟩ | ⟨c, hc⟩
  · refine b12u_pick p h13 hloc hnu k t z s th hk ht hz hglob hth0 hth1 hrel hs1 hs4 hM x0 gt hgt
      (x0 + y0) (-2 * y0) (by linear_combination -hxy) l2 l1 (↑u⁻¹) hl2 (by rw [mul_comm]; exact h12) ?_
      (by rw [add_comm]; exact hs12)
    rw [← h12, ← hu, mul_comm (u : O) l2, mul_assoc, Units.mul_inv, mul_one]
  · exact b12u_pick p h13 hloc hnu k t z s th hk ht hz hglob hth0 hth1 hrel hs1 hs4 hM x0 gt hgt
      (x0 - y0) (2 * y0) (by linear_combination -hxy) l1 l2 c hl1 h12 hc hs12
end OMA.B12ueb
end
theorem OMA.solution : OMA.R_oeis_a329478_R1_H2_R1_H2_R1.H3 := OMA.B12ueb.b12u_H3_of_ext
