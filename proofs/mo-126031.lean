import OMAStatements.S_mo_126031

-- Proof of mo-126031: cyclic covers over a non-algebraically closed field

namespace OMA.P_mo_126031

open OMA.S_mo_126031

private lemma part1_ev_duality (d i a : ℕ) (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hid : i < d) :
    evRem d i a < d ∧
    d * evFloor d i a + evRem d i a = i * a ∧
    inPolarDiv d (d - i) a = inPolarDiv d i a ∧
    (evRem d i a ≠ 0 → evRem d i a + evRem d (d - i) a = d) ∧
    evFloor d i a + evFloor d (d - i) a + inPolarDiv d i a = a := by
  have hd_pos : 0 < d := by omega
  have hr1 : evRem d i a < d := Nat.mod_lt (i * a) hd_pos
  have hr2 : evRem d (d - i) a < d := Nat.mod_lt ((d - i) * a) hd_pos
  have hdiv1 : d * evFloor d i a + evRem d i a = i * a := Nat.div_add_mod (i * a) d
  have hdiv2 : d * evFloor d (d - i) a + evRem d (d - i) a = (d - i) * a :=
    Nat.div_add_mod ((d - i) * a) d
  have hsum : d * (evFloor d i a + evFloor d (d - i) a) +
      (evRem d i a + evRem d (d - i) a) = d * a := by
    calc
      d * (evFloor d i a + evFloor d (d - i) a) + (evRem d i a + evRem d (d - i) a) =
          (d * evFloor d i a + evRem d i a) +
            (d * evFloor d (d - i) a + evRem d (d - i) a) := by ring
      _ = i * a + (d - i) * a := by rw [hdiv1, hdiv2]
      _ = (i + (d - i)) * a := (Nat.add_mul i (d - i) a).symm
      _ = d * a := by rw [Nat.add_sub_of_le (by omega : i ≤ d)]
  have hcases :
      (evRem d i a = 0 →
        evRem d (d - i) a = 0 ∧ evFloor d i a + evFloor d (d - i) a = a) ∧
      (evRem d i a ≠ 0 →
        evRem d i a + evRem d (d - i) a = d ∧ evRem d (d - i) a ≠ 0 ∧
        evFloor d i a + evFloor d (d - i) a + 1 = a) := by
    constructor
    · intro h0
      rw [h0, Nat.zero_add] at hsum
      have hq_le : evFloor d i a + evFloor d (d - i) a ≤ a := by
        by_contra hgt
        have h1 : a + 1 ≤ evFloor d i a + evFloor d (d - i) a := by omega
        have h2 : d * (a + 1) ≤ d * (evFloor d i a + evFloor d (d - i) a) :=
          Nat.mul_le_mul_left d h1
        have h3 : d * (a + 1) = d * a + d := Nat.mul_succ d a
        omega
      have hq_eq : evFloor d i a + evFloor d (d - i) a = a := by
        by_contra hne
        have h1 : evFloor d i a + evFloor d (d - i) a + 1 ≤ a := by omega
        have h2 : d * (evFloor d i a + evFloor d (d - i) a + 1) ≤ d * a :=
          Nat.mul_le_mul_left d h1
        have h3 : d * (evFloor d i a + evFloor d (d - i) a + 1) =
            d * (evFloor d i a + evFloor d (d - i) a) + d := Nat.mul_succ d _
        omega
      rw [hq_eq] at hsum
      exact ⟨by omega, hq_eq⟩
    · intro hne
      have hq_eq : evFloor d i a + evFloor d (d - i) a + 1 = a := by
        have h1 : evFloor d i a + evFloor d (d - i) a < a := by
          by_contra hge
          have h2 : a ≤ evFloor d i a + evFloor d (d - i) a := by omega
          have h3 : d * a ≤ d * (evFloor d i a + evFloor d (d - i) a) :=
            Nat.mul_le_mul_left d h2
          omega
        have h2 : a ≤ evFloor d i a + evFloor d (d - i) a + 1 := by
          by_contra hgt
          have h3 : evFloor d i a + evFloor d (d - i) a + 2 ≤ a := by omega
          have h4 : d * (evFloor d i a + evFloor d (d - i) a + 2) ≤ d * a :=
            Nat.mul_le_mul_left d h3
          have h5 : d * (evFloor d i a + evFloor d (d - i) a + 2) =
              d * (evFloor d i a + evFloor d (d - i) a) + 2 * d := by ring
          omega
        omega
      have hsum_d : d * a = d * (evFloor d i a + evFloor d (d - i) a) + d := by
        calc
          d * a = d * (evFloor d i a + evFloor d (d - i) a + 1) := by rw [hq_eq]
          _ = d * (evFloor d i a + evFloor d (d - i) a) + d := Nat.mul_succ d _
      have hrsum : evRem d i a + evRem d (d - i) a = d := by omega
      exact ⟨hrsum, by omega, hq_eq⟩
  refine ⟨hr1, hdiv1, ?_, ?_, ?_⟩
  · unfold inPolarDiv
    by_cases h0 : evRem d i a = 0
    · have ⟨h0', _⟩ := hcases.1 h0
      simp [h0, h0']
    · have ⟨_, hne', _⟩ := hcases.2 h0
      simp [h0, hne']
  · intro hne
    exact (hcases.2 hne).1
  · unfold inPolarDiv
    by_cases h0 : evRem d i a = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      exact (hcases.1 h0).2
    · simp only [h0, ↓reduceIte]
      exact (hcases.2 h0).2.2

private lemma evRem_add_mod (d u v a : ℕ) :
    evRem d ((u + v) % d) a = (evRem d u a + evRem d v a) % d := by
  unfold evRem
  calc
    (u + v) % d * a % d = ((u + v) % d * (a % d)) % d := by rw [Nat.mul_mod, Nat.mod_mod]
    _ = ((u + v) * a) % d := (Nat.mul_mod (u + v) a d).symm
    _ = (u * a + v * a) % d := by rw [Nat.add_mul]
    _ = ((u * a) % d + (v * a) % d) % d := Nat.add_mod (u * a) (v * a) d

private lemma part2_ev_cocycle (d i j m a : ℕ) (hd : 1 ≤ d)
    (_hi : i < d) (_hj : j < d) (_hm : m < d) :
    evCocycle d i j a ≤ 1 ∧
    (i + j < d → evFloor d (i + j) a = evFloor d i a + evFloor d j a + evCocycle d i j a) ∧
    (d ≤ i + j → a + evFloor d (i + j - d) a = evFloor d i a + evFloor d j a + evCocycle d i j a) ∧
    evCocycle d i j a = evCocycle d j i a ∧
    evCocycle d i j a + evCocycle d ((i + j) % d) m a =
      evCocycle d i ((j + m) % d) a + evCocycle d j m a := by
  have hd_pos : 0 < d := by omega
  have hri : evRem d i a < d := Nat.mod_lt _ hd_pos
  have hrj : evRem d j a < d := Nat.mod_lt _ hd_pos
  have hdiv_sum : ((i + j) * a) / d = evFloor d i a + evFloor d j a + evCocycle d i j a := by
    have h1 : (i + j) * a =
        d * (evFloor d i a + evFloor d j a) + (evRem d i a + evRem d j a) := by
      have hi_eq := Nat.div_add_mod (i * a) d
      have hj_eq := Nat.div_add_mod (j * a) d
      unfold evFloor evRem
      calc
        (i + j) * a = i * a + j * a := Nat.add_mul i j a
        _ = (d * (i * a / d) + i * a % d) + (d * (j * a / d) + j * a % d) := by rw [hi_eq, hj_eq]
        _ = d * (i * a / d + j * a / d) + (i * a % d + j * a % d) := by ring
    rw [h1, Nat.mul_add_div hd_pos]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold evCocycle
    have hlt : (evRem d i a + evRem d j a) / d < 2 := by
      exact Nat.div_lt_of_lt_mul (by omega)
    omega
  · intro _
    exact hdiv_sum
  · intro hij
    have hsplit : (i + j) * a = d * a + (i + j - d) * a := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hij]
    have hlhs : ((i + j) * a) / d = a + evFloor d (i + j - d) a := by
      rw [hsplit, Nat.mul_add_div hd_pos]
      rfl
    rw [← hlhs]
    exact hdiv_sum
  · unfold evCocycle
    rw [Nat.add_comm]
  · have h_lhs1 : d * evCocycle d i j a + evRem d ((i + j) % d) a =
        evRem d i a + evRem d j a := by
      rw [evRem_add_mod]
      exact Nat.div_add_mod (evRem d i a + evRem d j a) d
    have h_lhs2 : d * evCocycle d ((i + j) % d) m a + evRem d (((i + j) % d + m) % d) a =
        evRem d ((i + j) % d) a + evRem d m a := by
      rw [evRem_add_mod]
      exact Nat.div_add_mod (evRem d ((i + j) % d) a + evRem d m a) d
    have h_rhs1 : d * evCocycle d j m a + evRem d ((j + m) % d) a =
        evRem d j a + evRem d m a := by
      rw [evRem_add_mod]
      exact Nat.div_add_mod (evRem d j a + evRem d m a) d
    have h_rhs2 : d * evCocycle d i ((j + m) % d) a + evRem d ((i + (j + m) % d) % d) a =
        evRem d i a + evRem d ((j + m) % d) a := by
      rw [evRem_add_mod]
      exact Nat.div_add_mod (evRem d i a + evRem d ((j + m) % d) a) d
    have hmod_eq : ((i + j) % d + m) % d = (i + (j + m) % d) % d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod i ((j + m) % d) d, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hmul_eq :
        d * (evCocycle d i j a + evCocycle d ((i + j) % d) m a) =
          d * (evCocycle d i ((j + m) % d) a + evCocycle d j m a) := by
      have hL : d * (evCocycle d i j a + evCocycle d ((i + j) % d) m a) +
          evRem d (((i + j) % d + m) % d) a =
          evRem d i a + evRem d j a + evRem d m a := by
        have h1 : d * (evCocycle d i j a + evCocycle d ((i + j) % d) m a) =
            d * evCocycle d i j a + d * evCocycle d ((i + j) % d) m a := by ring
        omega
      have hR : d * (evCocycle d i ((j + m) % d) a + evCocycle d j m a) +
          evRem d ((i + (j + m) % d) % d) a =
          evRem d i a + evRem d j a + evRem d m a := by
        have h1 : d * (evCocycle d i ((j + m) % d) a + evCocycle d j m a) =
            d * evCocycle d i ((j + m) % d) a + d * evCocycle d j m a := by ring
        omega
      rw [hmod_eq] at hL
      omega
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul_eq

private lemma part3_log_connection :
    (∀ (d i a : ℕ), 1 ≤ d →
      (-1 : ℚ) < evResidue d i a ∧
      evResidue d i a ≤ 0 ∧
      (evResidue d i a = 0 ↔ d ∣ i * a)) ∧
    (∀ (res f g df dg : ℚ),
      logCovDeriv res (f * g) (df * g + f * dg) = df * g + f * logCovDeriv res g dg) ∧
    (∀ (r₁ r₂ g dg₁ dg₂ d₂g : ℚ),
      logCovDeriv r₁ (logCovDeriv r₂ g dg₂) (d₂g + r₂ * dg₁) =
      logCovDeriv r₂ (logCovDeriv r₁ g dg₁) (d₂g + r₁ * dg₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d i a hd
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr_lt_nat : evRem d i a < d := Nat.mod_lt (i * a) (by omega)
    have hnn_r : (0 : ℚ) ≤ (evRem d i a : ℚ) := (Rat.le_iff 0 _).mpr (by simp)
    have hnn_d : (0 : ℚ) ≤ (d : ℚ) := (Rat.le_iff 0 _).mpr (by simp)
    have hnn_q : (0 : ℚ) ≤ (evRem d i a : ℚ) / (d : ℚ) := Rat.div_nonneg hnn_r hnn_d
    refine ⟨?_, ?_, ?_⟩
    · unfold evResidue
      apply Rat.neg_lt_neg
      set q : ℚ := (evRem d i a : ℚ) / (d : ℚ)
      have hqd : q * (d : ℚ) = (evRem d i a : ℚ) := div_mul_cancel₀ _ hd_ne
      have hnum_eq : q.num * (d : ℤ) = (evRem d i a : ℤ) * (q.den : ℤ) := by
        have h1 : (q.num : ℚ) / (q.den : ℚ) * (d : ℚ) = (evRem d i a : ℚ) := by
          rw [Rat.num_div_den]; exact hqd
        have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
        have h2 : (q.num : ℚ) * (d : ℚ) = (evRem d i a : ℚ) * (q.den : ℚ) := by
          calc
            (q.num : ℚ) * (d : ℚ) = (q.num : ℚ) / (q.den : ℚ) * (d : ℚ) * (q.den : ℚ) := by
              rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hqden_ne]
            _ = (evRem d i a : ℚ) * (q.den : ℚ) := by rw [h1]
        exact_mod_cast h2
      have hq_nonneg : 0 ≤ q.num := by
        have h0 := (Rat.le_iff 0 q).mp hnn_q
        have hz : (0 : ℚ).num = 0 := rfl
        have hd0 : (0 : ℚ).den = 1 := rfl
        rw [hz, hd0] at h0
        omega
      have hqnum_lt : q.num < (q.den : ℤ) := by
        by_contra hge
        have h1 : (q.den : ℤ) ≤ q.num := by omega
        have hnat_le : q.den * d ≤ q.num.toNat * d := Nat.mul_le_mul_right d (by omega)
        have hnat_lt : evRem d i a * q.den < d * q.den := Nat.mul_lt_mul_of_pos_right hr_lt_nat q.den_pos
        have hqnum_cast : q.num = (q.num.toNat : ℤ) := by omega
        have hmul_nat : q.num.toNat * d = evRem d i a * q.den := by
          have : ((q.num.toNat * d : ℕ) : ℤ) = ((evRem d i a * q.den : ℕ) : ℤ) := by
            push_cast
            rw [← hqnum_cast]
            exact hnum_eq
          exact Int.ofNat.inj this
        have hcomm : d * q.den = q.den * d := Nat.mul_comm d q.den
        omega
      exact (Rat.lt_iff q 1).mpr (by simpa using hqnum_lt)
    · unfold evResidue
      have h0 := (Rat.le_iff 0 ((evRem d i a : ℚ) / (d : ℚ))).mp hnn_q
      exact (Rat.le_iff _ 0).mpr (by simp at h0 ⊢; omega)
    · unfold evResidue
      rw [neg_eq_zero, div_eq_zero_iff]
      constructor
      · rintro (hr0 | hd0)
        · have hrem0 : evRem d i a = 0 := Nat.cast_eq_zero.mp hr0
          exact Nat.dvd_of_mod_eq_zero hrem0
        · exact False.elim (hd_ne hd0)
      · intro hdvd
        left
        have hrem0 : evRem d i a = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [hrem0]
        rfl
  · intro res f g df dg
    unfold logCovDeriv
    ring
  · intro r₁ r₂ g dg₁ dg₂ d₂g
    unfold logCovDeriv
    ring

private lemma sumNat_le_sumNat (e_inf e_1 : ℕ → ℕ) :
    ∀ m : ℕ, (∀ t, t < m → e_inf t ≤ e_1 t) → sumNat e_inf m ≤ sumNat e_1 m
  | 0, _ => le_refl 0
  | m + 1, hle => by
    simp only [sumNat]
    have h1 := sumNat_le_sumNat e_inf e_1 m (fun t ht => hle t (Nat.lt_succ_of_lt ht))
    have h2 := hle m (Nat.lt_succ_self m)
    omega

private lemma part4_e1_degeneration_descent (m : ℕ) (e_inf e_1 : ℕ → ℕ)
    (hle : ∀ t, t < m → e_inf t ≤ e_1 t) :
    sumNat e_inf m = sumNat e_1 m ↔ ∀ t, t < m → e_inf t = e_1 t := by
  induction m with
  | zero =>
    simp [sumNat]
  | succ m ih =>
    have hle_m : ∀ t, t < m → e_inf t ≤ e_1 t := fun t ht => hle t (Nat.lt_succ_of_lt ht)
    have hsum_le := sumNat_le_sumNat e_inf e_1 m hle_m
    have htop_le := hle m (Nat.lt_succ_self m)
    constructor
    · intro hsum t ht
      simp only [sumNat] at hsum
      have hprev : sumNat e_inf m = sumNat e_1 m := by omega
      have htop : e_inf m = e_1 m := by omega
      by_cases htm : t = m
      · subst htm
        exact htop
      · exact (ih hle_m).mp hprev t (by omega)
    · intro heq
      simp only [sumNat]
      have hprev := (ih hle_m).mpr (fun t ht => heq t (Nat.lt_succ_of_lt ht))
      have htop := heq m (Nat.lt_succ_self m)
      omega

private lemma part5_galois_obstruction_q3 (ζ : ℚ) : ζ ^ 3 = 1 ↔ ζ = 1 := by
  constructor
  · intro h
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
      calc
        (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hpos : (0 : ℚ) < (2 * ζ + 1) ^ 2 + 3 := by
        have hsq : (0 : ℚ) ≤ (2 * ζ + 1) ^ 2 := sq_nonneg (2 * ζ + 1)
        exact add_pos_of_nonneg_of_pos hsq (by norm_num)
      have hzero : (2 * ζ + 1) ^ 2 + 3 = 0 := by
        calc
          (2 * ζ + 1) ^ 2 + 3 = 4 * (ζ ^ 2 + ζ + 1) := by ring
          _ = 4 * 0 := by rw [h2]
          _ = 0 := by ring
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
  · rintro rfl
    norm_num

end OMA.P_mo_126031

theorem OMA.solution : type_of% @OMA.S_mo_126031.main := by
  exact ⟨OMA.P_mo_126031.part1_ev_duality,
    OMA.P_mo_126031.part2_ev_cocycle,
    OMA.P_mo_126031.part3_log_connection,
    OMA.P_mo_126031.part4_e1_degeneration_descent,
    OMA.P_mo_126031.part5_galois_obstruction_q3⟩
