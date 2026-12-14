import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1

/-!
# Ward's local p-adic valuation law for nonsingular elliptic divisibility sequences

We prove `EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1` directly
by elementary arithmetic on the Ward recurrence modulo `p ^ (2 * e)`.

For any prime `p` not dividing `2 * 3 * W 2 * W 3`:
1. `q10` gives the rank of apparition `r ≥ 2` with `p ∣ |W n| ↔ r ∣ n`.
2. `q9` proves the exact Ward invariant identity
   `W 2 * W 3 * (W (n+2) * W (n-1)^2 + W (n-2) * W (n+1)^2 + W 2^2 * W n^3)`
   `= (W 4 + W 2^5) * W (n-1) * W n * W (n+1)` for all `n ≥ 2`.
3. Whenever `p ∣ |W n|` with valuation `e ≥ 1`, setting `u k = W (k * n) / W n` and
   `q = - W (n + 1) * W (n - 1)`, the invariant identity yields `u 2 ^ 2 ≡ 4 * q ^ 3 [MOD p ^ (2 * e)]`,
   providing a unit `c` in `ZMod (p ^ (2 * e))` with `c ^ 2 = q` and `u 2 = 2 * c ^ 3`.
4. The neighbor recurrences give `W (k * n + 1) * W (k * n - 1) ≡ - q ^ (k ^ 2) [MOD p ^ (2 * e)]`.
5. Strong induction on `k ≥ 1`, using the step-1 Ward recurrence when `p ∤ (k - 2)` and the
   step-2 Ward recurrence when `p ∣ (k - 2)` (hence `p ∤ (k - 4)` as `p ≥ 5`), proves
   `u k ≡ c ^ (k ^ 2 - 1) * k [MOD p ^ (2 * e)]` for all `k ≥ 1`.
6. Since `2 * e ≥ 2`, this immediately gives `v_p(W (n * k)) = v_p(W n)` for `p.Coprime k`
   and `v_p(W (n * p)) = v_p(W n) + 1`, from which `v_p(W (r * k)) = v_p(W r) + v_p(k)` follows.
-/

namespace OMA.EDSR1H1

open EllipticDivisibilitySequence

private def q138 (k : ℕ) : ℕ := k * (k - 1) / 2

private lemma q6 (k : ℕ) : 2 * q138 k = k * (k - 1) := by
  dsimp [q138]
  have q163 : Even (k * (k - 1)) := Nat.even_mul_pred_self k
  rcases q163 with ⟨m, hm⟩
  omega

private lemma q31 : q138 0 = 0 := rfl

private lemma q39 : q138 1 = 0 := rfl

private lemma q32 {k : ℕ} (hk : 1 ≤ k) : q138 (k + 1) + q138 (k - 1) = 2 * q138 k + 1 := by
  have h1 := q6 (k + 1)
  have h2 := q6 (k - 1)
  have h3 := q6 k
  have hz : (k + 1) * k + (k - 1) * (k - 2) = 2 * (k * (k - 1)) + 2 := by
    rcases k with _ | _ | t
    · omega
    · decide
    · have q111 : t + 1 + 1 - 1 = t + 1 := by omega
      have q110 : t + 1 + 1 - 2 = t := by omega
      rw [q111, q110]
      ring
  have q179 : 2 * q138 (k + 1) = (k + 1) * k := by simpa using h1
  have q177 : 2 * q138 (k - 1) = (k - 1) * (k - 2) := by
    simpa [Nat.sub_sub] using h2
  omega

private lemma q28 (k : ℕ) : k + 2 * q138 k = k ^ 2 := by
  rw [q6]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma q4 {a b c : ℕ} (hab : a ∣ b) (hac : a ∣ c) : a ∣ b - c := by
  rcases hab with ⟨x, rfl⟩
  rcases hac with ⟨y, rfl⟩
  exact ⟨x - y, by rw [Nat.mul_sub_left_distrib]⟩

private lemma q44 {k : ℕ} (hk : 5 ≤ k) :
    ((k - 1) ^ 2 - 1) + ((k - 3) ^ 2 - 1) + 2 * (2 ^ 2 - 1) =
      (k ^ 2 - 1) + ((k - 4) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h3 : 5 + t - 3 = t + 2 := by omega
  have h4 : 5 + t - 4 = t + 1 := by omega
  rw [h1, h3, h4]
  have q150 : (t + 4) ^ 2 = (t ^ 2 + 8 * t + 15) + 1 := by ring
  have q148 : (t + 2) ^ 2 = (t ^ 2 + 4 * t + 3) + 1 := by ring
  have q151 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have q147 : (t + 1) ^ 2 = (t ^ 2 + 2 * t) + 1 := by ring
  rw [q150, q148, q151, q147]
  omega

private lemma q43 {k : ℕ} (hk : 5 ≤ k) :
    (3 ^ 2 - 1) + 2 * ((k - 2) ^ 2 - 1) = (k ^ 2 - 1) + ((k - 4) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h2 : 5 + t - 2 = t + 3 := by omega
  have h4 : 5 + t - 4 = t + 1 := by omega
  rw [h2, h4]
  have q149 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  have q151 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have q147 : (t + 1) ^ 2 = (t ^ 2 + 2 * t) + 1 := by ring
  rw [q149, q151, q147]
  omega

private lemma q46 {k : ℕ} (hk : 5 ≤ k) :
    2 * (k - 1) ^ 2 = (k ^ 2 - 1) + ((k - 2) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h2 : 5 + t - 2 = t + 3 := by omega
  rw [h1, h2]
  have q150 : 2 * (t + 4) ^ 2 = 2 * t ^ 2 + 16 * t + 32 := by ring
  have q151 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have q149 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  rw [q150, q151, q149]
  omega

private lemma q45 {k : ℕ} (hk : 5 ≤ k) :
    2 + 2 * ((k - 1) ^ 2 - 1) = (k ^ 2 - 1) + ((k - 2) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h2 : 5 + t - 2 = t + 3 := by omega
  rw [h1, h2]
  have q150 : (t + 4) ^ 2 = (t ^ 2 + 8 * t + 15) + 1 := by ring
  have q151 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have q149 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  rw [q150, q151, q149]
  omega

private lemma q1 {p m : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : IsUnit (x : ZMod (p ^ m)) := by
  have q158 : ¬ p ∣ x.natAbs := λ h => hx (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have q67 : Nat.Coprime x.natAbs p := (hp.coprime_iff_not_dvd.mpr q158).symm
  have q123 : Nat.Coprime x.natAbs (p ^ m) := q67.pow_right m
  have q162 : IsCoprime x ((p ^ m : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using q123
  rcases q162 with ⟨a, b, hab⟩
  have q3 := congrArg (λ t : ℤ => (t : ZMod (p ^ m))) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_self, mul_zero, add_zero] at q3
  exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod (p ^ m)), by rw [mul_comm]; exact q3⟩

private lemma q0 {p m : ℕ} (a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) :
    IsUnit (a : ZMod (p ^ m)) := by
  have h : ¬ (p : ℤ) ∣ (a : ℤ) := λ hd => ha (Int.natCast_dvd_natCast.mp hd)
  simpa using q1 (m := m) hp h

private lemma q29 {W : ℤ → ℤ} (hW : IsNonsingularEDS W) :
    W 0 = 0 ∧ ∀ m : ℤ, W (-m) = -W m := by
  rcases hW with ⟨_, _, E, x, y, _, _, heval⟩
  constructor
  · have h0 : (W 0 : ℚ) = 0 := by
      rw [heval 0, WeierstrassCurve.ψ_zero, Polynomial.evalEval_zero]
    exact_mod_cast h0
  · intro m
    have hm : (W (-m) : ℚ) = -(W m : ℚ) := by
      rw [heval (-m), WeierstrassCurve.ψ_neg, Polynomial.evalEval_neg, ← heval m]
    exact_mod_cast hm

private lemma q25 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (a b c : ℤ) :
    W (a + b) * W (a - b) * W c ^ 2 =
      W (a + c) * W (a - c) * W b ^ 2 - W (b + c) * W (b - c) * W a ^ 2 := by
  have h := hw.1 a b c
  simp only [IsEllipticNet.rel, add_zero] at h
  linear_combination h

private lemma q2 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) =
      W (a + 1) * W (a - 1) * W b ^ 2 - W (b + 1) * W (b - 1) * W a ^ 2 := by
  have h := q25 hw a b 1
  rw [h1, one_pow, mul_one] at h
  exact h

/-- Exact Ward invariant identity for all `n ≥ 2`. -/
private lemma q9 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h0 : W 0 = 0) (h1 : W 1 = 1) (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0) :
    ∀ n : ℕ, 2 ≤ n →
      W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
        W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) =
      (W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [h0, h1]
    ring
  | succ n hn ih =>
    let N : ℤ → ℤ := λ m =>
      W (m + 2) * W (m - 1) ^ 2 + W (m - 2) * W (m + 1) ^ 2 + W 2 ^ 2 * W m ^ 3
    have q77 : W ((n : ℤ) + 3) * W ((n : ℤ) - 1) =
        W ((n : ℤ) + 2) * W (n : ℤ) * W 2 ^ 2 - W 3 * W ((n : ℤ) + 1) ^ 2 := by
      have h := q2 hw h1 ((n : ℤ) + 1) 2
      have q107 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have q106 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have q137 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have q136 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      rw [q107, q106, q137, q136] at h
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have q76 : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := q2 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have q49 : W ((n : ℤ) - 1) * N ((n : ℤ) + 1) = W ((n : ℤ) + 2) * N (n : ℤ) := by
      dsimp only [N]
      have q179 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have q177 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      have q176 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have q174 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      rw [q179, q177, q176, q174]
      linear_combination W (n : ℤ) ^ 2 * q77 - W ((n : ℤ) + 1) ^ 2 * q76
    have q125 : W ((n : ℤ) - 1) ≠ 0 := hnz ((n : ℤ) - 1) (by omega)
    have q129 : W ((n : ℤ) - 1) * (W 2 * W 3 * N ((n : ℤ) + 1)) =
        W ((n : ℤ) - 1) * ((W 4 + W 2 ^ 5) * W (n : ℤ) * W ((n : ℤ) + 1) * W ((n : ℤ) + 2)) := by
      calc W ((n : ℤ) - 1) * (W 2 * W 3 * N ((n : ℤ) + 1))
          = W 2 * W 3 * (W ((n : ℤ) - 1) * N ((n : ℤ) + 1)) := by ring
        _ = W ((n : ℤ) + 2) * (W 2 * W 3 * N (n : ℤ)) := by rw [q49]; ring
        _ = W ((n : ℤ) + 2) * ((W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1)) := by
            rw [ih]
        _ = W ((n : ℤ) - 1) * ((W 4 + W 2 ^ 5) * W (n : ℤ) * W ((n : ℤ) + 1) * W ((n : ℤ) + 2)) := by
            ring
    have q127 := mul_left_cancel₀ q125 q129
    have q3 : ((↑(n + 1) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    rw [q3]
    have q179 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
    have q177 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have q176 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
    have q174 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    simpa only [N, q179, q177, q176, q174] using q127

/-- Rank of apparition modulo a prime `p ∤ W 3`. -/
private lemma q10 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    {p : ℕ} (hp : p.Prime) (h3 : ¬ p ∣ (W 3).natAbs)
    (ex : ∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let z : ℤ → ZMod p := λ i => (W i : ZMod p)
  have hzero (i : ℤ) : z i = 0 ↔ p ∣ (W i).natAbs := by
    change ((W i : ℤ) : ZMod p) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have q143 : z 1 = 1 := by simp [z, h1]
  have q142 : z 3 ≠ 0 := λ e => h3 ((hzero 3).mp e)
  have hward (a b : ℤ) : z (a + b) * z (a - b) =
      z (a + 1) * z (a - 1) * z b ^ 2 - z (b + 1) * z (b - 1) * z a ^ 2 := by
    have h := q2 hw h1 a b
    simpa only [z, Int.cast_mul, Int.cast_sub, Int.cast_pow] using
      congrArg (λ t : ℤ => (t : ZMod p)) h
  let r := Nat.find ex
  have q36 : 0 < r ∧ p ∣ (W r).natAbs := Nat.find_spec ex
  have q139 : z (r : ℤ) = 0 := (hzero _).mpr q36.2
  have q153 : 2 ≤ r := by
    by_contra hlt
    have q154 : r = 1 := by omega
    rw [q154] at q139
    exact one_ne_zero (q143.symm.trans q139)
  have hlt_nz (j : ℕ) (hj : 0 < j) (hjr : j < r) : z (j : ℤ) ≠ 0 := λ e =>
    Nat.find_min ex hjr ⟨hj, (hzero _).mp e⟩
  have q141 : z ((r : ℤ) - 1) ≠ 0 := by
    have q3 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [← q3]
    exact hlt_nz (r - 1) (by omega) (by omega)
  have q140 : z ((r : ℤ) + 1) ≠ 0 := by
    intro h0
    have h := hward ((r : ℤ) - 1) 2
    have q179 : (r : ℤ) - 1 + 2 = (r : ℤ) + 1 := by ring
    have q177 : (r : ℤ) - 1 + 1 = (r : ℤ) := by ring
    rw [q179, q177, h0, q139] at h
    norm_num [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, q143] at h
    rcases h with q176 | hm'
    · exact q142 q176
    · exact q141 hm'
  have hadv (a : ℤ) (ha : z a ≠ 0) : z (a + (r : ℤ)) ≠ 0 := by
    intro h0
    have h := hward a (r : ℤ)
    rw [h0, q139, zero_mul, zero_pow two_ne_zero, mul_zero, zero_sub] at h
    have q113 : z ((r : ℤ) + 1) * z ((r : ℤ) - 1) * z a ^ 2 = 0 := neg_eq_zero.mp h.symm
    exact mul_ne_zero (mul_ne_zero q140 q141) (pow_ne_zero 2 ha) q113
  have hprog (j : ℕ) (hj : 0 < j) (hjr : j < r) (k : ℕ) : z ((k * r + j : ℕ) : ℤ) ≠ 0 := by
    induction k with
    | zero => simpa using hlt_nz j hj hjr
    | succ k ih =>
      have q99 : ((k + 1) * r + j : ℕ) = (k * r + j) + r := by ring
      rw [q99, Nat.cast_add]
      exact hadv _ ih
  refine ⟨r, q153, λ n hn => ⟨λ hpn => ?_, λ q152 => ?_⟩⟩
  · by_contra q158
    have q60 : 0 < n % r := Nat.pos_of_ne_zero (λ h0 => q158 (Nat.dvd_of_mod_eq_zero h0))
    have q74 : n % r < r := Nat.mod_lt n (by omega)
    have q124 := hprog (n % r) q60 q74 (n / r)
    have q42 : n / r * r + n % r = n := by rw [mul_comm, Nat.div_add_mod]
    rw [q42] at q124
    exact q124 ((hzero _).mpr hpn)
  · have hZ : (r : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr q152
    have hW := hw.2 _ _ hZ
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs] at q36 ⊢
    exact dvd_trans q36.2 hW

/-- Neighbor product formula `W (k * n + 1) * W (k * n - 1) = - qZ ^ (k ^ 2)` in `ZMod M`. -/
private lemma q16 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h1 : W 1 = 1) (hneg : ∀ m : ℤ, W (-m) = -W m)
    {n M : ℕ} (q8 : (M : ℤ) ∣ W (n : ℤ) ^ 2)
    (hα_unit : IsUnit (W ((n : ℤ) + 1) : ZMod M))
    (hβ_unit : IsUnit (W ((n : ℤ) - 1) : ZMod M)) :
    ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) *
      (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) =
      - (-(W ((n : ℤ) + 1) : ZMod M) * (W ((n : ℤ) - 1) : ZMod M)) ^ (k ^ 2) := by
  let αZ : ZMod M := (W ((n : ℤ) + 1) : ZMod M)
  let βZ : ZMod M := (W ((n : ℤ) - 1) : ZMod M)
  let qZ : ZMod M := -(αZ * βZ)
  have q11 : IsUnit qZ := (hα_unit.mul hβ_unit).neg
  have q24 : ∀ k : ℕ, (M : ℤ) ∣ W ((k * n : ℕ) : ℤ) * W (n : ℤ) ^ 2 := λ k =>
    dvd_mul_of_dvd_right q8 _
  have hA : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) = αZ ^ k * qZ ^ (q138 k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [q31, h1]
      | 1 => simp [q39, αZ]
      | m + 2 =>
        have q61 := q2 hw h1 ((((m + 1) * n : ℕ) : ℤ) + 1) (n : ℤ)
        have q169 : (((m + 1) * n : ℕ) : ℤ) + 1 + (n : ℤ) = (((m + 2) * n : ℕ) : ℤ) + 1 := by
          push_cast; ring
        have q168 : (((m + 1) * n : ℕ) : ℤ) + 1 - (n : ℤ) = (((m * n : ℕ) : ℤ)) + 1 := by
          push_cast; ring
        have q167 : (((m + 1) * n : ℕ) : ℤ) + 1 - 1 = (((m + 1) * n : ℕ) : ℤ) := by ring
        rw [q169, q168, q167] at q61
        have q13 : ((W ((((m + 1) * n : ℕ) : ℤ) + 1 + 1) *
            W (((m + 1) * n : ℕ) : ℤ) * W (n : ℤ) ^ 2 : ℤ) : ZMod M) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, mul_assoc]
          exact dvd_mul_of_dvd_right (q24 (m + 1)) _
        have q3 := congrArg (λ t : ℤ => (t : ZMod M)) q61
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at q3
        have q33 : (W ((((m + 1) * n : ℕ) : ℤ) + 1 + 1) : ZMod M) *
            (W (((m + 1) * n : ℕ) : ℤ) : ZMod M) * (W (n : ℤ) : ZMod M) ^ 2 = 0 := by
          simpa only [Int.cast_mul, Int.cast_pow] using q13
        rw [q33, zero_sub] at q3
        have q97 := ih (m + 1) (by omega)
        have q98 := ih m (by omega)
        rw [q97, q98] at q3
        have q26 : IsUnit (αZ ^ m * qZ ^ (q138 m)) := (hα_unit.pow m).mul (q11.pow (q138 m))
        have q146 := q32 (k := m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at q146
        apply q26.mul_right_cancel
        calc (W ((((m + 2) * n : ℕ) : ℤ) + 1) : ZMod M) * (αZ ^ m * qZ ^ (q138 m))
            = - (αZ * βZ * (αZ ^ (m + 1) * qZ ^ (q138 (m + 1))) ^ 2) := q3
          _ = qZ * (αZ ^ (m + 1) * qZ ^ (q138 (m + 1))) ^ 2 := by dsimp [qZ]; ring
          _ = αZ ^ (m + 2) * αZ ^ m * qZ ^ (2 * q138 (m + 1) + 1) := by ring
          _ = αZ ^ (m + 2) * αZ ^ m * qZ ^ (q138 (m + 2) + q138 m) := by rw [← q146]
          _ = (αZ ^ (m + 2) * qZ ^ (q138 (m + 2))) * (αZ ^ m * qZ ^ (q138 m)) := by
              rw [pow_add]; ring
  have hB : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) = - ((-βZ) ^ k * qZ ^ (q138 k)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 =>
        have q126 : W (-1) = -1 := by rw [hneg 1, h1]
        simp [q31, q126]
      | 1 => simp [q39, βZ]
      | m + 2 =>
        have q61 := q2 hw h1 ((((m + 1) * n : ℕ) : ℤ) - 1) (n : ℤ)
        have q169 : (((m + 1) * n : ℕ) : ℤ) - 1 + (n : ℤ) = (((m + 2) * n : ℕ) : ℤ) - 1 := by
          push_cast; ring
        have q168 : (((m + 1) * n : ℕ) : ℤ) - 1 - (n : ℤ) = (((m * n : ℕ) : ℤ)) - 1 := by
          push_cast; ring
        have q167 : (((m + 1) * n : ℕ) : ℤ) - 1 + 1 = (((m + 1) * n : ℕ) : ℤ) := by ring
        rw [q169, q168, q167] at q61
        have q13 : ((W (((m + 1) * n : ℕ) : ℤ) *
            W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * W (n : ℤ) ^ 2 : ℤ) : ZMod M) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          have : W (((m + 1) * n : ℕ) : ℤ) * W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * W (n : ℤ) ^ 2 =
              W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * (W (((m + 1) * n : ℕ) : ℤ) * W (n : ℤ) ^ 2) := by
            ring
          rw [this]
          exact dvd_mul_of_dvd_right (q24 (m + 1)) _
        have q3 := congrArg (λ t : ℤ => (t : ZMod M)) q61
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at q3
        have q33 : (W (((m + 1) * n : ℕ) : ℤ) : ZMod M) *
            (W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) : ZMod M) * (W (n : ℤ) : ZMod M) ^ 2 = 0 := by
          simpa only [Int.cast_mul, Int.cast_pow] using q13
        rw [q33, zero_sub] at q3
        have q97 := ih (m + 1) (by omega)
        have q98 := ih m (by omega)
        rw [q97, q98] at q3
        have q26 : IsUnit (- ((-βZ) ^ m * qZ ^ (q138 m))) :=
          ((hβ_unit.neg.pow m).mul (q11.pow (q138 m))).neg
        have q146 := q32 (k := m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at q146
        apply q26.mul_right_cancel
        calc (W ((((m + 2) * n : ℕ) : ℤ) - 1) : ZMod M) * (- ((-βZ) ^ m * qZ ^ (q138 m)))
            = - (αZ * βZ * (- ((-βZ) ^ (m + 1) * qZ ^ (q138 (m + 1)))) ^ 2) := q3
          _ = qZ * ((-βZ) ^ (m + 1) * qZ ^ (q138 (m + 1))) ^ 2 := by dsimp [qZ]; ring
          _ = (-βZ) ^ (m + 2) * (-βZ) ^ m * qZ ^ (2 * q138 (m + 1) + 1) := by ring
          _ = (-βZ) ^ (m + 2) * (-βZ) ^ m * qZ ^ (q138 (m + 2) + q138 m) := by rw [← q146]
          _ = (- ((-βZ) ^ (m + 2) * qZ ^ (q138 (m + 2)))) * (- ((-βZ) ^ m * qZ ^ (q138 m))) := by
              rw [pow_add]; ring
  intro k
  rw [hA k, hB k]
  have q91 : k + 2 * q138 k = k ^ 2 := q28 k
  have q35 : -αZ * βZ = qZ := by dsimp [qZ]; ring
  rw [q35]
  calc (αZ ^ k * qZ ^ (q138 k)) * (- ((-βZ) ^ k * qZ ^ (q138 k)))
      = - ((αZ * (-βZ)) ^ k * qZ ^ (2 * q138 k)) := by rw [mul_pow]; ring
    _ = - (qZ ^ k * qZ ^ (2 * q138 k)) := by
        have : αZ * (-βZ) = qZ := by dsimp [qZ]; ring
        rw [this]
    _ = - qZ ^ (k + 2 * q138 k) := by rw [← pow_add]
    _ = - qZ ^ (k ^ 2) := by rw [q91]

/-- Master congruence `(u k : ZMod (p ^ m)) = cZ ^ (k^2 - 1) * k` for all `k ≥ 1`. -/
private lemma q30 {p m : ℕ} (hp : p.Prime) (q156 : 5 ≤ p)
    (u : ℕ → ℤ) (cZ : ZMod (p ^ m))
    (q7 : IsUnit cZ) (q15 : IsUnit (2 : ZMod (p ^ m)))
    (q145 : u 1 = 1) (q14 : ((u 2 : ℤ) : ZMod (p ^ m)) = cZ ^ 3 * 2)
    (hstep1 : ∀ j : ℕ, 1 ≤ j →
      ((u (j + 1) : ℤ) : ZMod (p ^ m)) * ((u (j - 1) : ℤ) : ZMod (p ^ m)) =
        - (cZ ^ 2) ^ (j ^ 2) + cZ ^ 2 * ((u j : ℤ) : ZMod (p ^ m)) ^ 2)
    (hstep2 : ∀ j : ℕ, 2 ≤ j →
      ((u (j + 2) : ℤ) : ZMod (p ^ m)) * ((u (j - 2) : ℤ) : ZMod (p ^ m)) =
        ((u (j + 1) : ℤ) : ZMod (p ^ m)) * ((u (j - 1) : ℤ) : ZMod (p ^ m)) *
          ((u 2 : ℤ) : ZMod (p ^ m)) ^ 2 -
        ((u 3 : ℤ) : ZMod (p ^ m)) * ((u j : ℤ) : ZMod (p ^ m)) ^ 2) :
    ∀ k : ℕ, 1 ≤ k → ((u k : ℤ) : ZMod (p ^ m)) = cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1; simp [q145]
    by_cases hk2 : k = 2
    · subst hk2; simpa using q14
    by_cases hk3 : k = 3
    · subst hk3
      have hs := hstep1 2 (by decide)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
        q145, Int.cast_one, mul_one, q14] at hs
      rw [hs]
      norm_num
      ring
    by_cases hk4 : k = 4
    · subst hk4
      have hs := hstep1 3 (by decide)
      rw [show (3 : ℕ) + 1 = 4 by rfl, show (3 : ℕ) - 1 = 2 by rfl] at hs
      have q175 := ih 3 (by omega) (by omega)
      rw [q175, q14] at hs
      have q109 : IsUnit (cZ ^ 3 * (2 : ZMod (p ^ m))) := (q7.pow 3).mul q15
      apply q109.mul_right_cancel
      rw [hs]
      norm_num
      ring
    have q161 : 5 ≤ k := by omega
    by_cases q42 : p ∣ (k - 2)
    · -- Step-2 recurrence: `p ∤ (k - 4)` since `p ≥ 5`
      have q128 : ¬ p ∣ (k - 4) := by
        intro hd4
        have q73 : p ∣ (k - 2) - (k - 4) := q4 q42 hd4
        have q164 : (k - 2) - (k - 4) = 2 := by omega
        rw [q164] at q73
        have := Nat.le_of_dvd (by decide : 0 < 2) q73
        omega
      have hs := hstep2 (k - 2) (by omega)
      have q101 : k - 2 + 2 = k := by omega
      have q100 : k - 2 - 2 = k - 4 := by omega
      have q132 : k - 2 + 1 = k - 1 := by omega
      have q131 : k - 2 - 1 = k - 3 := by omega
      rw [q101, q100, q132, q131] at hs
      rw [ih (k - 4) (by omega) (by omega), ih (k - 1) (by omega) (by omega),
          ih (k - 3) (by omega) (by omega), ih (k - 2) (by omega) (by omega),
          ih 2 (by omega) (by omega), ih 3 (by omega) (by omega)] at hs
      have q87 : IsUnit (cZ ^ ((k - 4) ^ 2 - 1) * ((k - 4 : ℕ) : ZMod (p ^ m))) :=
        (q7.pow _).mul (q0 (m := m) (k - 4) hp q128)
      have q20 : ((k - 1 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have q19 : ((k - 2 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      have q69 : ((k - 3 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 3 := by
        rw [Nat.cast_sub (by omega)]; simp
      have q68 : ((k - 4 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 4 := by
        rw [Nat.cast_sub (by omega)]; simp
      have q121 := q44 q161
      have q120 := q43 q161
      apply q87.mul_right_cancel
      rw [hs, q20, q19, q69, q68]
      calc (cZ ^ ((k - 1) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 1)) *
            (cZ ^ ((k - 3) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 3)) *
            (cZ ^ (2 ^ 2 - 1) * (2 : ZMod (p ^ m))) ^ 2 -
            (cZ ^ (3 ^ 2 - 1) * (3 : ZMod (p ^ m))) *
            (cZ ^ ((k - 2) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 2)) ^ 2
          = cZ ^ (((k - 1) ^ 2 - 1) + ((k - 3) ^ 2 - 1) + 2 * (2 ^ 2 - 1)) *
              (4 * ((k : ZMod (p ^ m)) - 1) * ((k : ZMod (p ^ m)) - 3)) -
            cZ ^ ((3 ^ 2 - 1) + 2 * ((k - 2) ^ 2 - 1)) *
              (3 * ((k : ZMod (p ^ m)) - 2) ^ 2) := by
              simp only [mul_pow, ← pow_mul, ← pow_add]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 4) ^ 2 - 1)) *
              (4 * ((k : ZMod (p ^ m)) - 1) * ((k : ZMod (p ^ m)) - 3) -
                3 * ((k : ZMod (p ^ m)) - 2) ^ 2) := by
              rw [q121, q120]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 4) ^ 2 - 1)) *
              ((k : ZMod (p ^ m)) * ((k : ZMod (p ^ m)) - 4)) := by
              ring
        _ = (cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m))) *
              (cZ ^ ((k - 4) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 4)) := by
              rw [pow_add]; ring
    · -- Step-1 recurrence: `p ∤ (k - 2)`
      have hs := hstep1 (k - 1) (by omega)
      have q101 : k - 1 + 1 = k := by omega
      have q100 : k - 1 - 1 = k - 2 := by omega
      rw [q101, q100] at hs
      rw [ih (k - 2) (by omega) (by omega), ih (k - 1) (by omega) (by omega)] at hs
      have q88 : IsUnit (cZ ^ ((k - 2) ^ 2 - 1) * ((k - 2 : ℕ) : ZMod (p ^ m))) :=
        (q7.pow _).mul (q0 (m := m) (k - 2) hp q42)
      have q20 : ((k - 1 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have q19 : ((k - 2 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      have q130 := q46 q161
      have q122 := q45 q161
      apply q88.mul_right_cancel
      rw [hs, q20, q19]
      calc - (cZ ^ 2) ^ ((k - 1) ^ 2) +
            cZ ^ 2 * (cZ ^ ((k - 1) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 1)) ^ 2
          = - cZ ^ (2 * (k - 1) ^ 2) +
              cZ ^ (2 + 2 * ((k - 1) ^ 2 - 1)) * ((k : ZMod (p ^ m)) - 1) ^ 2 := by
              rw [← pow_mul, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
              ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 2) ^ 2 - 1)) * (((k : ZMod (p ^ m)) - 1) ^ 2 - 1) := by
              rw [q130, q122]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 2) ^ 2 - 1)) *
              ((k : ZMod (p ^ m)) * ((k : ZMod (p ^ m)) - 2)) := by
              ring
        _ = (cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m))) *
              (cZ ^ ((k - 2) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 2)) := by
              rw [pow_add]; ring

/-- Core local valuation law: for `p ∤ 2 * 3 * W 2 * W 3` and `p ∣ |W n|`,
we have `v_p(W (n * k)) = v_p(W n)` for `p.Coprime k` and `v_p(W (n * p)) = v_p(W n) + 1`. -/
private lemma valuation_lift_core {W : ℤ → ℤ} (hW : IsNonsingularEDS W)
    (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    {p : ℕ} (hp : p.Prime) (q156 : 5 ≤ p)
    (h2 : ¬ p ∣ (W 2).natAbs) (h3 : ¬ p ∣ (W 3).natAbs)
    {n : ℕ} (hn : 0 < n) (hpn : p ∣ (W n).natAbs) :
    (∀ k : ℕ, 0 < k → p.Coprime k →
      (W ((n * k : ℕ) : ℤ)).natAbs.factorization p = (W (n : ℤ)).natAbs.factorization p) ∧
    (W ((n * p : ℕ) : ℤ)).natAbs.factorization p = (W (n : ℤ)).natAbs.factorization p + 1 := by
  have hw : IsEllipticDvdSequence W := hW.1
  have h1 : W 1 = 1 := hW.2.1
  obtain ⟨h0, hneg⟩ := q29 hW
  obtain ⟨r, q153, hrank⟩ := q10 hw h1 hp h3 ⟨n, hn, hpn⟩
  have q152 : r ∣ n := (hrank n hn).mp hpn
  have q159 : 2 ≤ n := le_trans q153 (Nat.le_of_dvd hn q152)
  have q18 : W (n : ℤ) ≠ 0 := hnz (n : ℤ) (by omega)
  have q21 : (W (n : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr q18
  set e : ℕ := (W (n : ℤ)).natAbs.factorization p
  have he1 : 1 ≤ e := by
    have q50 : 0 < (W (n : ℤ)).natAbs.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp q21 hpn
    omega
  set M : ℕ := p ^ (2 * e)
  have q40 : p ^ e ∣ (W (n : ℤ)).natAbs := Nat.ordProj_dvd _ p
  have q27 : ((p : ℤ) ^ e) ∣ W (n : ℤ) := by
    have h : ((p ^ e : ℕ) : ℤ) ∣ W (n : ℤ) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr q40)
    simpa using h
  have q8 : (M : ℤ) ∣ W (n : ℤ) ^ 2 := by
    rcases q27 with ⟨t, ht⟩
    refine ⟨t ^ 2, ?_⟩
    rw [ht]
    simp only [M, Nat.cast_pow]
    rw [pow_mul]
    ring
  -- `W (n + 1)` and `W (n - 1)` are not divisible by `p`
  have q79 : ¬ (p : ℤ) ∣ W ((n : ℤ) + 1) := by
    intro hd
    have q92 : p ∣ (W ((n + 1 : ℕ) : ℤ)).natAbs := by
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [this]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have q154 : r ∣ n + 1 := (hrank (n + 1) (by omega)).mp q92
    have q178 : r ∣ 1 := by
      have := q4 q154 q152
      simpa using this
    have := Nat.le_of_dvd one_pos q178
    omega
  have q80 : ¬ (p : ℤ) ∣ W ((n : ℤ) - 1) := by
    intro hd
    have q3 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have q92 : p ∣ (W ((n - 1 : ℕ) : ℤ)).natAbs := by
      rw [q3]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have q154 : r ∣ n - 1 := (hrank (n - 1) (by omega)).mp q92
    have q178 : r ∣ 1 := by
      have := q4 q152 q154
      have q164 : n - (n - 1) = 1 := by omega
      rwa [q164] at this
    have := Nat.le_of_dvd one_pos q178
    omega
  have q52 : ¬ (p : ℤ) ∣ W 2 := λ hd => h2 (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  have q93 : ¬ (p : ℤ) ∣ W 3 := λ hd => h3 (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  -- Define integer quotients `u k = W (k * n) / W n`
  let u : ℕ → ℤ := λ k => W ((k * n : ℕ) : ℤ) / W (n : ℤ)
  have q5 : ∀ k : ℕ, W ((k * n : ℕ) : ℤ) = W (n : ℤ) * u k := by
    intro k
    have q102 : W (n : ℤ) ∣ W ((k * n : ℕ) : ℤ) :=
      hw.2 (n : ℤ) ((k * n : ℕ) : ℤ) ⟨(k : ℤ), by push_cast; ring⟩
    exact (Int.mul_ediv_cancel' q102).symm
  have q145 : u 1 = 1 := by
    dsimp [u]
    rw [one_mul, Int.ediv_self q18]
  -- Unit elements in `ZMod M`
  let αZ : ZMod M := (W ((n : ℤ) + 1) : ZMod M)
  let βZ : ZMod M := (W ((n : ℤ) - 1) : ZMod M)
  let qZ : ZMod M := -(αZ * βZ)
  have hα_unit : IsUnit αZ := q1 (m := 2 * e) hp q79
  have hβ_unit : IsUnit βZ := q1 (m := 2 * e) hp q80
  have q11 : IsUnit qZ := (hα_unit.mul hβ_unit).neg
  have q82 : ¬ p ∣ 2 := λ hd => by
    have q160 : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have q15 : IsUnit (2 : ZMod M) := by
    simpa using q0 (m := 2 * e) 2 hp q82
  have q57 : IsUnit (W 2 : ZMod M) := q1 (m := 2 * e) hp q52
  -- Prove `W 2 * u 2 = W (n + 2) * W (n - 1)^2 - W (n - 2) * W (n + 1)^2`
  have q84 : W 2 * u 2 =
      W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 - W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 := by
    have h := q2 hw h1 ((n : ℤ) + 1) ((n : ℤ) - 1)
    have q133 : (n : ℤ) + 1 + ((n : ℤ) - 1) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
    have q73 : (n : ℤ) + 1 - ((n : ℤ) - 1) = 2 := by ring
    have q107 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    have q106 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have q135 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
    have q134 : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
    rw [q133, q73, q107, q106, q135, q134, q5 2] at h
    apply mul_left_cancel₀ q18
    linear_combination h
  -- Prove `(u 2 : ZMod M) ^ 2 = 4 * qZ ^ 3`
  have q90 : ((u 2 : ℤ) : ZMod M) ^ 2 = 4 * qZ ^ 3 := by
    have q72 := q9 hw h0 h1 hnz n q159
    have q78 : ((p : ℤ) ^ e) ∣
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) := by
      have q65 : ((p : ℤ) ^ e) ∣
          W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
            W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) := by
        rw [q72]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right q27 _) _
      have q104 : IsCoprime (W 2 * W 3) ((p : ℤ) ^ e) := by
        have q117 : ¬ (p : ℤ) ∣ W 2 * W 3 := λ hd => by
          have q155 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases q155.dvd_or_dvd hd with h | h
          · exact q52 h
          · exact q93 h
        have q103 : Nat.Coprime (W 2 * W 3).natAbs p :=
          (hp.coprime_iff_not_dvd.mpr (λ hd =>
            q117 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)))).symm
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd] using q103.pow_right e
      have q64 : ((p : ℤ) ^ e) ∣
          (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
            W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) :=
        q104.symm.dvd_of_dvd_mul_left q65
      have q53 : ((p : ℤ) ^ e) ∣ W 2 ^ 2 * W (n : ℤ) ^ 3 :=
        dvd_mul_of_dvd_right (dvd_pow q27 (by decide : 3 ≠ 0)) _
      exact (dvd_add_left q53).mp q64
    have q56 : (M : ℤ) ∣
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) ^ 2 := by
      rcases q78 with ⟨t, ht⟩
      refine ⟨t ^ 2, ?_⟩
      rw [ht]
      simp only [M, Nat.cast_pow]
      rw [pow_mul]
      ring
    have q75 : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := q2 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have q66 : W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) =
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) ^ 2 +
        4 * W 3 * (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) ^ 2 * W (n : ℤ) ^ 2 := by
      linear_combination
        (W 2 * u 2 + (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 - W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2)) * q84 -
        4 * W ((n : ℤ) + 1) ^ 2 * W ((n : ℤ) - 1) ^ 2 * q75
    have q47 : (M : ℤ) ∣
        W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) := by
      rw [q66]
      exact dvd_add q56 (dvd_mul_of_dvd_right q8 _)
    have q37 : ((W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr q47
    push_cast at q37
    change (W 2 : ZMod M) ^ 2 * (((u 2 : ℤ) : ZMod M) ^ 2 - 4 * qZ ^ 3) = 0 at q37
    have q112 : ((u 2 : ℤ) : ZMod M) ^ 2 - 4 * qZ ^ 3 = 0 :=
      (q57.pow 2).mul_left_cancel (by rw [mul_zero]; exact q37)
    exact sub_eq_zero.mp q112
  -- Construct the unit `cZ` in `ZMod M` with `cZ^2 = qZ` and `(u 2 : ZMod M) = cZ^3 * 2`
  obtain ⟨u2q, hu2q⟩ := (q15.mul q11).exists_right_inv
  let cZ : ZMod M := ((u 2 : ℤ) : ZMod M) * u2q
  have q55 : 2 * qZ * cZ = ((u 2 : ℤ) : ZMod M) := by
    calc 2 * qZ * cZ = ((u 2 : ℤ) : ZMod M) * (2 * qZ * u2q) := by dsimp [cZ]; ring
      _ = ((u 2 : ℤ) : ZMod M) := by rw [hu2q, mul_one]
  have q54 : cZ ^ 2 = qZ := by
    have q173 : (2 * qZ) ^ 2 * cZ ^ 2 = (2 * qZ) ^ 2 * qZ := by
      calc (2 * qZ) ^ 2 * cZ ^ 2 = (2 * qZ * cZ) ^ 2 := by ring
        _ = ((u 2 : ℤ) : ZMod M) ^ 2 := by rw [q55]
        _ = 4 * qZ ^ 3 := q90
        _ = (2 * qZ) ^ 2 * qZ := by ring
    exact ((q15.mul q11).pow 2).mul_left_cancel q173
  have q7 : IsUnit cZ := by
    rcases q11 with ⟨qu, hqu⟩
    refine isUnit_iff_exists_inv.mpr ⟨cZ * (qu⁻¹ : (ZMod M)ˣ), ?_⟩
    calc cZ * (cZ * (qu⁻¹ : (ZMod M)ˣ)) = cZ ^ 2 * (qu⁻¹ : (ZMod M)ˣ) := by ring
      _ = (qu : ZMod M) * (qu⁻¹ : (ZMod M)ˣ) := by rw [q54, hqu]
      _ = 1 := Units.mul_inv qu
  have q14 : ((u 2 : ℤ) : ZMod M) = cZ ^ 3 * 2 := by
    calc ((u 2 : ℤ) : ZMod M) = 2 * qZ * cZ := q55.symm
      _ = 2 * cZ ^ 2 * cZ := by rw [q54]
      _ = cZ ^ 3 * 2 := by ring
  -- Neighbor product mod `M`
  have q170 : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) *
      (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) = - qZ ^ (k ^ 2) := by
    intro k
    have h := q16 hw h1 hneg q8 hα_unit hβ_unit k
    have q35 : -αZ * βZ = qZ := by dsimp [qZ]; ring
    simpa only [αZ, βZ, q35] using h
  -- Exact recurrences for `u` mod `M`
  have q59 : ∀ m : ℕ, 1 ≤ m →
      ((u (m + 1) : ℤ) : ZMod M) * ((u (m - 1) : ℤ) : ZMod M) =
        - (cZ ^ 2) ^ (m ^ 2) + cZ ^ 2 * ((u m : ℤ) : ZMod M) ^ 2 := by
    intro m hm
    have h := q2 hw h1 ((m * n : ℕ) : ℤ) (n : ℤ)
    have q179 : ((m * n : ℕ) : ℤ) + (n : ℤ) = (((m + 1) * n : ℕ) : ℤ) := by push_cast; ring
    have q177 : ((m * n : ℕ) : ℤ) - (n : ℤ) = (((m - 1) * n : ℕ) : ℤ) := by
      have : (m - 1) * n + n = m * n := by
        cases m with
        | zero => omega
        | succ t => simp [Nat.add_mul]
      omega
    rw [q179, q177, q5 (m + 1), q5 (m - 1), q5 m] at h
    have q96 : u (m + 1) * u (m - 1) =
        W (((m * n : ℕ) : ℤ) + 1) * W (((m * n : ℕ) : ℤ) - 1) -
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * u m ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 q18)
      linear_combination h
    have q3 := congrArg (λ t : ℤ => (t : ZMod M)) q96
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at q3
    rw [q3, q170 m, q54]
    change - qZ ^ (m ^ 2) - αZ * βZ * ((u m : ℤ) : ZMod M) ^ 2 = _
    dsimp [qZ]
    ring
  have q58 : ∀ m : ℕ, 2 ≤ m →
      ((u (m + 2) : ℤ) : ZMod M) * ((u (m - 2) : ℤ) : ZMod M) =
        ((u (m + 1) : ℤ) : ZMod M) * ((u (m - 1) : ℤ) : ZMod M) * ((u 2 : ℤ) : ZMod M) ^ 2 -
        ((u 3 : ℤ) : ZMod M) * ((u m : ℤ) : ZMod M) ^ 2 := by
    intro m hm
    have h := q25 hw ((m * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ) (n : ℤ)
    have q179 : ((m * n : ℕ) : ℤ) + ((2 * n : ℕ) : ℤ) = (((m + 2) * n : ℕ) : ℤ) := by
      push_cast; ring
    have q177 : ((m * n : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ) = (((m - 2) * n : ℕ) : ℤ) := by
      have : (m - 2) * n + 2 * n = m * n := by
        have := Nat.sub_add_cancel hm
        calc (m - 2) * n + 2 * n = (m - 2 + 2) * n := by rw [Nat.add_mul]
          _ = m * n := by rw [this]
      omega
    have q176 : ((m * n : ℕ) : ℤ) + (n : ℤ) = (((m + 1) * n : ℕ) : ℤ) := by push_cast; ring
    have q174 : ((m * n : ℕ) : ℤ) - (n : ℤ) = (((m - 1) * n : ℕ) : ℤ) := by
      have : (m - 1) * n + n = m * n := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ m)
        calc (m - 1) * n + n = (m - 1 + 1) * n := by rw [Nat.add_mul, one_mul]
          _ = m * n := by rw [this]
      omega
    have q172 : ((2 * n : ℕ) : ℤ) + (n : ℤ) = (((3 * n : ℕ) : ℤ)) := by push_cast; ring
    have q171 : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by push_cast; ring
    rw [q179, q177, q176, q174, q172, q171, q5 (m + 2), q5 (m - 2), q5 (m + 1),
      q5 (m - 1), q5 2, q5 3, q5 m] at h
    have q96 : u (m + 2) * u (m - 2) =
        u (m + 1) * u (m - 1) * u 2 ^ 2 - u 3 * u m ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 q18)
      linear_combination h
    have q3 := congrArg (λ t : ℤ => (t : ZMod M)) q96
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow] using q3
  -- Master formula: `(u k : ZMod M) = cZ ^ (k^2 - 1) * k` for all `k ≥ 1`
  have q22 : ∀ k : ℕ, 1 ≤ k → ((u k : ℤ) : ZMod M) = cZ ^ (k ^ 2 - 1) * (k : ZMod M) :=
    q30 (m := 2 * e) hp q156 u cZ q7 q15 q145 q14 q59 q58
  -- Helper: factorization of `|W (n * k)| = factorization |W n| + factorization |u k|`
  have q23 : ∀ k : ℕ, 0 < k →
      (W ((n * k : ℕ) : ℤ)).natAbs.factorization p =
        (W (n : ℤ)).natAbs.factorization p + (u k).natAbs.factorization p := by
    intro k hk
    have q41 : W ((n * k : ℕ) : ℤ) = W (n : ℤ) * u k := by
      rw [Nat.mul_comm]; exact q5 k
    have q70 : W ((n * k : ℕ) : ℤ) ≠ 0 := hnz _ (by exact_mod_cast (Nat.mul_pos hn hk).ne')
    have q89 : (u k).natAbs ≠ 0 := by
      intro h0
      apply q70
      rw [q41, Int.natAbs_eq_zero.mp h0, mul_zero]
    rw [q41, Int.natAbs_mul, Nat.factorization_mul q21 q89, Finsupp.add_apply]
  -- Deduce both parts
  constructor
  · intro k hk q67
    rw [q23 k hk]
    have q116 : ¬ p ∣ k := λ hd => by
      have := Nat.dvd_gcd dvd_rfl hd
      rw [q67.gcd_eq_one] at this
      exact hp.ne_one (Nat.eq_one_of_dvd_one this)
    have q71 : IsUnit ((u k : ℤ) : ZMod M) := by
      rw [q22 k hk]
      exact (q7.pow _).mul (q0 (m := 2 * e) k hp q116)
    have q94 : ¬ p ∣ (u k).natAbs := by
      intro hd
      have q165 : (p : ℤ) ∣ u k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have q38 : p ∣ M := dvd_pow_self p (by omega : 2 * e ≠ 0)
      have hf : ZMod.castHom q38 (ZMod p) ((u k : ℤ) : ZMod M) = 0 := by
        rw [map_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr q165
      have q108 : IsUnit (ZMod.castHom q38 (ZMod p) ((u k : ℤ) : ZMod M)) :=
        q71.map (ZMod.castHom q38 (ZMod p))
      rw [hf] at q108
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      exact not_isUnit_zero q108
    rw [Nat.factorization_eq_zero_of_not_dvd q94, add_zero]
  · rw [q23 p hp.pos]
    have q144 : ((u p : ℤ) : ZMod M) = cZ ^ (p ^ 2 - 1) * (p : ZMod M) := q22 p hp.pos
    have q12 : p ^ 2 ∣ M := Nat.pow_dvd_pow p (by omega : 2 ≤ 2 * e)
    have q48 : ((u p : ℤ) : ZMod (p ^ 2)) =
        (ZMod.castHom q12 (ZMod (p ^ 2)) (cZ ^ (p ^ 2 - 1))) * (p : ZMod (p ^ 2)) := by
      have h := congrArg (ZMod.castHom q12 (ZMod (p ^ 2))) q144
      simpa [map_mul, map_intCast, map_natCast] using h
    have q51 : p ∣ (u p).natAbs := by
      have q63 : p ∣ M := dvd_pow_self p (by omega : 2 * e ≠ 0)
      have h := congrArg (ZMod.castHom q63 (ZMod p)) q144
      simp only [map_mul, map_intCast, map_natCast, ZMod.natCast_self, mul_zero] at h
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    have q17 : ¬ p ^ 2 ∣ (u p).natAbs := by
      intro hd
      have q165 : ((p ^ 2 : ℕ) : ℤ) ∣ u p := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have h0 : ((u p : ℤ) : ZMod (p ^ 2)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr q165
      rw [h0] at q48
      have q166 : IsUnit (ZMod.castHom q12 (ZMod (p ^ 2)) (cZ ^ (p ^ 2 - 1))) :=
        (q7.pow _).map (ZMod.castHom q12 (ZMod (p ^ 2)))
      have q157 : (p : ZMod (p ^ 2)) = 0 :=
        q166.mul_left_cancel (by rw [mul_zero]; exact q48.symm)
      have q102 : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp q157
      have q160 : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos q102
      nlinarith [hp.two_le]
    have q86 : (u p).natAbs ≠ 0 := by
      intro h0
      apply q17
      rw [h0]; exact dvd_zero _
    have hge1 : 1 ≤ (u p).natAbs.factorization p := by
      have := Nat.Prime.factorization_pos_of_dvd hp q86 q51
      omega
    have hlt2 : (u p).natAbs.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact q17 (dvd_trans (Nat.pow_dvd_pow p hge2) (Nat.ordProj_dvd _ p))
    have q119 : (u p).natAbs.factorization p = 1 := by omega
    rw [q119]

end OMA.EDSR1H1

theorem OMA.solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1.H1 := by
  classical
  intro W hW hnz
  refine ⟨({2, 3} : Finset ℕ) ∪ (W 2).natAbs.primeFactors ∪ (W 3).natAbs.primeFactors, ?_⟩
  intro p hp hprime hex
  have q115 : p ≠ 2 := λ h => hp (by simp [h])
  have q114 : p ≠ 3 := λ h => hp (by simp [h])
  have q156 : 5 ≤ p := by
    have h2 := hprime.two_le
    by_contra hlt
    interval_cases p
    · exact q115 rfl
    · exact q114 rfl
    · exact absurd hprime (by decide)
  have q85 : (W 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hnz 2 (by decide))
  have q83 : (W 3).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hnz 3 (by decide))
  have q118 : ¬ p ∣ (W 2).natAbs := λ hd =>
    hp (Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hd, q85⟩)))
  have q95 : ¬ p ∣ (W 3).natAbs := λ hd =>
    hp (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hd, q83⟩))
  obtain ⟨r, q153, hrank⟩ := OMA.EDSR1H1.q10 hW.1 hW.2.1 hprime q95 hex
  have q34 : 0 < r := by omega
  refine ⟨r, q34, hrank, ?_⟩
  have q62 : ∀ t : ℕ,
      (W ((r * p ^ t : ℕ) : ℤ)).natAbs.factorization p =
        (W (r : ℤ)).natAbs.factorization p + t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have q50 : 0 < r * p ^ t := Nat.mul_pos q34 (pow_pos hprime.pos t)
      have q42 : p ∣ (W ((r * p ^ t : ℕ) : ℤ)).natAbs := (hrank _ q50).mpr (dvd_mul_right r _)
      have q49 := (OMA.EDSR1H1.valuation_lift_core hW hnz hprime q156 q118 q95 q50 q42).2
      rw [pow_succ, ← Nat.mul_assoc, q49, ih, Nat.add_assoc]
  intro k hk
  let t := k.factorization p
  let c := ordCompl[p] k
  have q81 : p ^ t * c = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have q50 : 0 < r * p ^ t := Nat.mul_pos q34 (pow_pos hprime.pos t)
  have q42 : p ∣ (W ((r * p ^ t : ℕ) : ℤ)).natAbs := (hrank _ q50).mpr (dvd_mul_right r _)
  have q67 : p.Coprime c := Nat.coprime_ordCompl hprime hk.ne'
  have q105 : 0 < c := Nat.ordCompl_pos p hk.ne'
  have q26 := (OMA.EDSR1H1.valuation_lift_core hW hnz hprime q156 q118 q95 q50 q42).1 c q105 q67
  have q99 : r * p ^ t * c = r * k := by rw [Nat.mul_assoc, q81]
  rw [q99] at q26
  exact q26.trans (q62 t)
