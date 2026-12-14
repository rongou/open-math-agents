import OMAStatements.S_mo_423536
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_423536

instance OMA.x423DecEq : DecidableEq Hurwitz := fun a b =>
  decidable_of_iff (a.x0 = b.x0 ∧ a.x1 = b.x1 ∧ a.x2 = b.x2 ∧ a.x3 = b.x3)
    (by cases a; cases b; simp)

def OMA.x423L : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

theorem OMA.x423_units_box : ∀ a ∈ OMA.x423L, ∀ b ∈ OMA.x423L, ∀ c ∈ OMA.x423L, ∀ d ∈ OMA.x423L,
    nrd ⟨a, b, c, d⟩ = 1 → (⟨a, b, c, d⟩ : Hurwitz) ∈ hurwitzUnits := by
  decide +kernel

theorem OMA.x423_n3_box : ∀ a ∈ OMA.x423L, ∀ b ∈ OMA.x423L, ∀ c ∈ OMA.x423L, ∀ d ∈ OMA.x423L,
    nrd ⟨a, b, c, d⟩ = 3 →
      ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ (⟨a, b, c, d⟩ : Hurwitz) = hmul u r := by
  decide +kernel

theorem OMA.x423_uniq : ∀ u₁, u₁ ∈ hurwitzUnits → ∀ u₂, u₂ ∈ hurwitzUnits →
    ∀ r₁, r₁ ∈ norm3Reps → ∀ r₂, r₂ ∈ norm3Reps → hmul u₁ r₁ = hmul u₂ r₂ → u₁ = u₂ ∧ r₁ = r₂ := by
  decide +kernel

theorem OMA.x423_nodup : hurwitzUnits.Nodup := by decide +kernel

theorem OMA.x423_assoc (p q r : Hurwitz) : hmul (hmul p q) r = hmul p (hmul q r) := by
  obtain ⟨p0, p1, p2, p3⟩ := p
  obtain ⟨q0, q1, q2, q3⟩ := q
  obtain ⟨r0, r1, r2, r3⟩ := r
  simp only [hmul, Hurwitz.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem OMA.x423_one (q : Hurwitz) : hmul hOne q = q ∧ hmul q hOne = q := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  simp only [hmul, hOne, Hurwitz.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

theorem OMA.x423_conj (q : Hurwitz) :
    hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧ hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩ := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  simp only [hmul, hconj, nrd, Hurwitz.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

theorem OMA.x423_nrd_mul (p q : Hurwitz) : nrd (hmul p q) = nrd p * nrd q := by
  obtain ⟨p0, p1, p2, p3⟩ := p
  obtain ⟨q0, q1, q2, q3⟩ := q
  simp only [hmul, nrd]
  ring

theorem OMA.x423_four (q : Hurwitz) : 4 * nrd q =
    (2 * q.x0 + q.x3) ^ 2 + (2 * q.x1 + q.x3) ^ 2 + (2 * q.x2 + q.x3) ^ 2 + q.x3 ^ 2 := by
  simp only [nrd]; ring

theorem OMA.x423_pos (q : Hurwitz) : 0 ≤ nrd q ∧ (nrd q = 0 ↔ q = hZero) := by
  have h4 := OMA.x423_four q
  have s0 := sq_nonneg (2 * q.x0 + q.x3)
  have s1 := sq_nonneg (2 * q.x1 + q.x3)
  have s2 := sq_nonneg (2 * q.x2 + q.x3)
  have s3 := sq_nonneg q.x3
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e3 : q.x3 ^ 2 = 0 := by linarith
    have e0 : (2 * q.x0 + q.x3) ^ 2 = 0 := by linarith
    have e1 : (2 * q.x1 + q.x3) ^ 2 = 0 := by linarith
    have e2 : (2 * q.x2 + q.x3) ^ 2 = 0 := by linarith
    have f3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
    have f2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e2
    obtain ⟨q0, q1, q2, q3⟩ := q
    simp only at f0 f1 f2 f3
    simp only [hZero, Hurwitz.mk.injEq]
    omega
  · subst h; rfl

theorem OMA.x423_scal (u : Hurwitz) (n : ℤ) : hmul u ⟨n, 0, 0, 0⟩ = ⟨n * u.x0, n * u.x1, n * u.x2, n * u.x3⟩ := by
  obtain ⟨u0, u1, u2, u3⟩ := u
  simp only [hmul, Hurwitz.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem OMA.x423_cancel (q u v : Hurwitz) (hq : 0 < nrd q) (h : hmul u q = hmul v q) : u = v := by
  have h2 : hmul (hmul u q) (hconj q) = hmul (hmul v q) (hconj q) := by rw [h]
  rw [OMA.x423_assoc, OMA.x423_assoc, (OMA.x423_conj q).1, OMA.x423_scal, OMA.x423_scal] at h2
  simp only [Hurwitz.mk.injEq] at h2
  obtain ⟨a, b, c, d⟩ := h2
  have hn : nrd q ≠ 0 := ne_of_gt hq
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp only [Hurwitz.mk.injEq]
  exact ⟨mul_left_cancel₀ hn a, mul_left_cancel₀ hn b, mul_left_cancel₀ hn c, mul_left_cancel₀ hn d⟩

theorem OMA.x423_bound (q : Hurwitz) (h : nrd q ≤ 3) :
    q.x0 ∈ OMA.x423L ∧ q.x1 ∈ OMA.x423L ∧ q.x2 ∈ OMA.x423L ∧ q.x3 ∈ OMA.x423L := by
  have h4 := OMA.x423_four q
  have s0 := sq_nonneg (2 * q.x0 + q.x3)
  have s1 := sq_nonneg (2 * q.x1 + q.x3)
  have s2 := sq_nonneg (2 * q.x2 + q.x3)
  have s3 := sq_nonneg q.x3
  have b3 : -3 ≤ q.x3 ∧ q.x3 ≤ 3 := by constructor <;> nlinarith
  have b0 : -3 ≤ 2 * q.x0 + q.x3 ∧ 2 * q.x0 + q.x3 ≤ 3 := by constructor <;> nlinarith
  have b1 : -3 ≤ 2 * q.x1 + q.x3 ∧ 2 * q.x1 + q.x3 ≤ 3 := by constructor <;> nlinarith
  have b2 : -3 ≤ 2 * q.x2 + q.x3 ∧ 2 * q.x2 + q.x3 ≤ 3 := by constructor <;> nlinarith
  have hL : ∀ z : ℤ, -3 ≤ z → z ≤ 3 → z ∈ OMA.x423L := by
    intro z h1 h2
    interval_cases z <;> simp [OMA.x423L]
  exact ⟨hL _ (by omega) (by omega), hL _ (by omega) (by omega), hL _ (by omega) (by omega),
    hL _ (by omega) (by omega)⟩

theorem OMA.x423_units_nrd : ∀ u ∈ hurwitzUnits, nrd u = 1 := by decide +kernel

theorem OMA.x423_reps_nrd : ∀ r ∈ norm3Reps, nrd r = 3 := by decide +kernel

theorem OMA.x423_zmod (a b c d : ZMod 2) :
    a * a + b * b + c * c + d * d + (a + b + c) * d = 0 → d = 0 ∧ a + b + c = 0 := by
  revert a b c d; decide

theorem OMA.x423_pi (q : Hurwitz) : nrd q % 2 = 0 ↔ ∃ q' : Hurwitz, q = hmul q' hPi := by
  constructor
  · intro h
    obtain ⟨x0, x1, x2, x3⟩ := q
    have h2 : (2 : ℤ) ∣ nrd ⟨x0, x1, x2, x3⟩ := Int.dvd_of_emod_eq_zero h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    simp only [nrd] at hz
    push_cast at hz
    obtain ⟨e3, es⟩ := OMA.x423_zmod _ _ _ _ hz
    have e3' : (2 : ℤ) ∣ x3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e3
    have es' : (2 : ℤ) ∣ x0 + x1 + x2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact es)
    obtain ⟨t, ht⟩ := e3'
    obtain ⟨s, hs⟩ := es'
    have hx0 : x0 = 2 * s - x1 - x2 := by linarith
    subst ht hx0
    refine ⟨⟨s - x2, x1 - s - t, -t, x2 + 2 * t⟩, ?_⟩
    simp only [hmul, hPi, Hurwitz.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rintro ⟨q', rfl⟩
    rw [OMA.x423_nrd_mul]
    have : nrd hPi = 2 := by decide
    rw [this]
    simp

theorem OMA.x423_units (q : Hurwitz) : nrd q = 1 ↔ q ∈ hurwitzUnits := by
  constructor
  · intro h
    obtain ⟨b0, b1, b2, b3⟩ := OMA.x423_bound q (by omega)
    obtain ⟨x0, x1, x2, x3⟩ := q
    exact OMA.x423_units_box _ b0 _ b1 _ b2 _ b3 h
  · exact OMA.x423_units_nrd q

theorem OMA.x423_n3 (q : Hurwitz) :
    nrd q = 3 ↔ ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ q = hmul u r := by
  constructor
  · intro h
    obtain ⟨b0, b1, b2, b3⟩ := OMA.x423_bound q (by omega)
    obtain ⟨x0, x1, x2, x3⟩ := q
    exact OMA.x423_n3_box _ b0 _ b1 _ b2 _ b3 h
  · rintro ⟨u, hu, r, hr, rfl⟩
    rw [OMA.x423_nrd_mul, OMA.x423_units_nrd u hu, OMA.x423_reps_nrd r hr]
    norm_num

theorem OMA.x423_aux (n : ℕ) (f : ℕ → ℕ) : ∀ k : ℕ,
    sumDivsAux n f k = ∑ d ∈ Finset.Ico 1 (k + 1), if d ∣ n then f d else 0 := by
  intro k
  induction k with
  | zero => simp [sumDivsAux]
  | succ k ih =>
    rw [sumDivsAux, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    simp [Nat.dvd_iff_mod_eq_zero]

theorem OMA.x423_sd (n : ℕ) (f : ℕ → ℕ) : sumDivs n f = ∑ d ∈ n.divisors, f d := by
  rw [sumDivs, OMA.x423_aux, Nat.divisors, Finset.sum_filter]

def OMA.x423g : ArithmeticFunction ℕ := ⟨fun d => if d % 2 = 1 then d else 0, by simp⟩

theorem OMA.x423g_apply (d : ℕ) : OMA.x423g d = if d % 2 = 1 then d else 0 := rfl

theorem OMA.x423g_mult : OMA.x423g.IsMultiplicative := by
  refine ⟨by simp [OMA.x423g_apply], fun {m n} _ => ?_⟩
  simp only [OMA.x423g_apply]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
  simp [Nat.mul_mod, hm, hn]

theorem OMA.x423_odd_eq (n : ℕ) : sigma1Odd n = (OMA.x423g * ArithmeticFunction.zeta) n := by
  rw [sigma1Odd, OMA.x423_sd, ArithmeticFunction.mul_zeta_apply]
  rfl

theorem OMA.x423_sig_eq (n : ℕ) : sigma1 n = ∑ d ∈ n.divisors, d := by
  rw [sigma1, OMA.x423_sd]

theorem OMA.x423_odd_sum (n : ℕ) :
    sigma1Odd n = ∑ d ∈ n.divisors with d % 2 = 1, d := by
  rw [sigma1Odd, OMA.x423_sd, Finset.sum_filter]

theorem OMA.x423_two (m : ℕ) (hm : 1 ≤ m) : sigma1Odd (2 * m) = sigma1Odd m := by
  rw [OMA.x423_odd_sum, OMA.x423_odd_sum]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, by omega⟩, h3⟩
    have hc : Nat.Coprime d 2 := by
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    exact hc.dvd_of_dvd_mul_left h1
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨Dvd.dvd.mul_left h1 2, by omega⟩, h3⟩

theorem OMA.x423_oddn (n : ℕ) (hn : n % 2 = 1) : sigma1Odd n = sigma1 n := by
  rw [sigma1Odd, sigma1, OMA.x423_sd, OMA.x423_sd]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd' : d ∣ n := Nat.dvd_of_mem_divisors hd
  have : Odd d := Odd.of_dvd_nat (Nat.odd_iff.mpr hn) hd'
  simp [Nat.odd_iff.mp this]

theorem OMA.x423_even (m : ℕ) (hm : 1 ≤ m) : sigma1Odd (2 * m) + 2 * sigma1 m = sigma1 (2 * m) := by
  rw [OMA.x423_odd_sum, OMA.x423_sig_eq, OMA.x423_sig_eq,
    ← Finset.sum_filter_add_sum_filter_not (2 * m).divisors (fun d => d % 2 = 1)]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun d _ => d / 2) (fun e _ => 2 * e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    simp only [Nat.mem_divisors]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hd
    obtain ⟨e, rfl⟩ : 2 ∣ d := by omega
    refine ⟨?_, by omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  · intro e he
    simp only [Nat.mem_divisors] at he
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_dvd_mul_left 2 he.1, by omega⟩, by omega⟩
  · intro d hd
    simp only [Finset.mem_filter] at hd
    omega
  · intro e _
    omega
  · intro d hd
    simp only [Finset.mem_filter] at hd
    omega

theorem OMA.x423_pow (k : ℕ) : sigma1Odd (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, mul_comm, OMA.x423_two _ (Nat.one_le_two_pow), ih]

theorem OMA.x423_mul (m n : ℕ) (h : Nat.gcd m n = 1) :
    sigma1Odd (m * n) = sigma1Odd m * sigma1Odd n := by
  rw [OMA.x423_odd_eq, OMA.x423_odd_eq, OMA.x423_odd_eq]
  exact (OMA.x423g_mult.mul ArithmeticFunction.isMultiplicative_zeta).map_mul_of_coprime h

theorem OMA.solution : type_of% @OMA.S_mo_423536.main := by
  refine ⟨OMA.x423_assoc, OMA.x423_one, OMA.x423_conj, OMA.x423_nrd_mul, OMA.x423_pos,
    fun q u v hq h => OMA.x423_cancel q u v hq h, ⟨by decide, OMA.x423_nodup, OMA.x423_units⟩,
    ⟨by decide, OMA.x423_pi⟩, ⟨by decide, OMA.x423_n3,
      fun u₁ u₂ r₁ r₂ h1 h2 h3 h4 h => OMA.x423_uniq u₁ h1 u₂ h2 r₁ h3 r₂ h4 h⟩,
    OMA.x423_two, OMA.x423_oddn, OMA.x423_even, OMA.x423_pow,
    fun m n _ _ h => OMA.x423_mul m n h⟩
