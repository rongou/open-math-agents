import OMAStatements.S_mo_454384
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Crux:
∀ (p : ℕ), isPrime p → 5 ≤ p → ∀ (m : ℕ), 1 ≤ m →
  hasPadicVal p (weierstrassDisc (-3) (2 + (p : ℤ) ^ m)) m
-/

open OMA.S_mo_454384

private theorem prime_not_dvd_mul {p : ℕ} (hp : isPrime p) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b := by
  intro h
  have habs := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul] at habs
  rcases hp.2 _ _ habs with h | h
  · exact ha (Int.natCast_dvd.mpr h)
  · exact hb (Int.natCast_dvd.mpr h)

private theorem prime_not_dvd_pow {p : ℕ} (hp : isPrime p) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) : ¬ (p : ℤ) ∣ a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 1) (Int.natCast_dvd_natCast.mp h)
    have hp₂ := hp.1
    omega
  | succ n ih =>
    rw [pow_succ]
    exact prime_not_dvd_mul hp ih ha

private theorem not_dvd_small_nat {p a : ℕ} (ha : 0 < a) (hap : a < p) :
    ¬ (p : ℤ) ∣ (a : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  exact fun h => (not_le_of_gt hap) (Nat.le_of_dvd ha h)

private theorem disc_prime_pow_factor (p m : ℕ) :
    weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by
  unfold weierstrassDisc
  ring

private theorem disc_prime_pow_valuation (p : ℕ) (hp : isPrime p) (hp₅ : 5 ≤ p)
    (m : ℕ) (hm : 1 ≤ m) :
    hasPadicVal p (weierstrassDisc (-3) (2 + (p : ℤ) ^ m)) m := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have h₃ : ¬ (p : ℤ) ∣ (3 : ℤ) := not_dvd_small_nat (a := 3) (by decide) (by omega)
  have h₄ : ¬ (p : ℤ) ∣ (4 : ℤ) := not_dvd_small_nat (a := 4) (by decide) (by omega)
  have h₂₇ : ¬ (p : ℤ) ∣ (27 : ℤ) := by
    simpa only [show (3 : ℤ) ^ 3 = 27 by decide] using prime_not_dvd_pow hp h₃ 3
  have hpow : (p : ℤ) ∣ (p : ℤ) ^ m := by
    simpa only [pow_one] using pow_dvd_pow (p : ℤ) hm
  have hsum : ¬ (p : ℤ) ∣ 4 + (p : ℤ) ^ m := by
    intro h
    exact h₄ (by simpa only [add_sub_cancel_right] using dvd_sub h hpow)
  have hfactor : ¬ (p : ℤ) ∣ 27 * (4 + (p : ℤ) ^ m) :=
    prime_not_dvd_mul hp h₂₇ hsum
  rw [hasPadicVal, disc_prime_pow_factor, mul_assoc, mul_left_comm]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rintro ⟨k, hk⟩
  rw [pow_succ, mul_assoc] at hk
  exact hfactor ⟨k, mul_left_cancel₀ (pow_ne_zero _ hp_pos.ne') hk⟩

private theorem jnum_neg_three_valuation (p : ℕ) (hp : isPrime p) (hp₅ : 5 ≤ p) :
    hasPadicVal p (jNum (-3)) 0 := by
  have h₂ : ¬ (p : ℤ) ∣ (2 : ℤ) := not_dvd_small_nat (a := 2) (by decide) (by omega)
  have h₃ : ¬ (p : ℤ) ∣ (3 : ℤ) := not_dvd_small_nat (a := 3) (by decide) (by omega)
  rw [hasPadicVal, pow_zero, zero_add, pow_one]
  refine ⟨one_dvd _, ?_⟩
  have hj : jNum (-3) = -(2 ^ 8 * 3 ^ 6) := by norm_num [jNum]
  rw [hj, dvd_neg]
  exact prime_not_dvd_mul hp (prime_not_dvd_pow hp h₂ 8) (prime_not_dvd_pow hp h₃ 6)

private theorem modEq_shift (q a u : ℤ) : a ≡ a + q * u [ZMOD q] := by
  rw [Int.modEq_iff_dvd, add_sub_cancel_left]
  exact dvd_mul_right _ _

private theorem valuation_of_modEq {p d M : ℕ} {x y : ℤ}
    (hx : hasPadicVal p x d) (hM : d + 1 ≤ M) (hxy : x ≡ y [ZMOD (p : ℤ) ^ M]) :
    hasPadicVal p y d := by
  have hdiff := Int.modEq_iff_dvd.mp hxy
  have hd₁ := dvd_trans (pow_dvd_pow (p : ℤ) hM) hdiff
  have hd := dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ d)) hd₁
  exact ⟨(dvd_iff_dvd_of_dvd_sub hd).mpr hx.1,
    fun hy => hx.2 ((dvd_iff_dvd_of_dvd_sub hd₁).mp hy)⟩

private theorem disc_modEq_shift (q a b u v : ℤ) :
    weierstrassDisc a b ≡ weierstrassDisc (a + q * u) (b + q * v) [ZMOD q] := by
  unfold weierstrassDisc
  exact ((Int.ModEq.refl 4).mul ((modEq_shift q a u).pow 3)).add
    ((Int.ModEq.refl 27).mul ((modEq_shift q b v).pow 2))

private theorem jnum_modEq_shift (q a u : ℤ) :
    jNum a ≡ jNum (a + q * u) [ZMOD q] := by
  unfold jNum
  exact (Int.ModEq.refl 6912).mul ((modEq_shift q a u).pow 3)

theorem OMA.solution : type_of% @OMA.S_mo_454384.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i vN vD hi
    unfold multCompOrder neronCompactBound
    refine ⟨max_le ?_ ?_, fun c hc => hc.trans (le_max_right _ _)⟩
    · exact (show (vD : ℤ) - (vN : ℤ) ≤ -i by omega).trans (le_max_left _ _)
    · exact (show (1 : ℤ) ≤ 4 by decide).trans (le_max_right _ _)
  · intro p hp hp₅ m hm
    refine ⟨disc_prime_pow_factor p m, ?_, disc_prime_pow_valuation p hp hp₅ m hm,
      jnum_neg_three_valuation p hp hp₅, ?_⟩
    · rw [disc_prime_pow_factor]
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
      exact ne_of_gt (by positivity)
    · have hm_int : (1 : ℤ) ≤ m := by exact_mod_cast hm
      simpa [multCompOrder] using max_eq_left hm_int
  · intro p a₀ b₀ u v d r M
    constructor
    · intro hd hr hdM hrM
      exact ⟨valuation_of_modEq hd hdM (disc_modEq_shift ((p : ℤ) ^ M) a₀ b₀ u v),
        valuation_of_modEq hr hrM (jnum_modEq_shift ((p : ℤ) ^ M) a₀ u)⟩
    · intro hd hdM
      refine ⟨?_, ?_, by omega⟩
      · simpa only [zero_add] using
          valuation_of_modEq hd hdM (disc_modEq_shift ((p : ℤ) ^ M) 0 b₀ u v)
      · refine ⟨6912 * u ^ 3, ?_⟩
        rw [jNum, Nat.mul_comm 3 M, pow_mul, mul_pow]
        ring
  · intro m11 m12 m22 hm11 hdet
    unfold monodromyDet2 at hdet ⊢
    have hmul : 0 < m11 * m22 := (sq_nonneg m12).trans_lt (sub_pos.mp hdet)
    have hm22 : 0 < m22 := pos_of_mul_pos_right hmul hm11.le
    have hle : m11 * m22 - m12 ^ 2 ≤ m11 * m22 := sub_le_self _ (sq_nonneg m12)
    refine ⟨hm22, by omega, hle, ?_, ?_⟩
    · constructor
      · intro h
        have hsq : m12 ^ 2 = 0 := by linarith
        by_contra hne
        exact pow_ne_zero 2 hne hsq
      · rintro rfl
        simp
    · intro B h11 h22
      calc
        m11 * m22 - m12 ^ 2 ≤ m11 * m22 := hle
        _ ≤ B * B := mul_le_mul h11 h22 hm22.le (hm11.le.trans h11)
        _ = B ^ 2 := (pow_two B).symm
  · intro m11 m12 m22 u11 u12 u21 u22 h
    calc
      monodromyDet2 (cong11 m11 m12 m22 u11 u21)
          (cong12 m11 m12 m22 u11 u12 u21 u22)
          (cong22 m11 m12 m22 u12 u22) =
          monodromyDet2 m11 m12 m22 * (u11 * u22 - u12 * u21) ^ 2 := by
        unfold monodromyDet2 cong11 cong12 cong22
        ring
      _ = monodromyDet2 m11 m12 m22 := by rcases h with h | h <;> rw [h] <;> norm_num
  · intro m hm
    have hm_pos : 0 < m := by omega
    have hdiag : monodromyDet2 m 0 m = m ^ 2 := by
      unfold monodromyDet2
      ring
    have hoff : monodromyDet2 m (m - 1) m = 2 * m - 1 := by
      unfold monodromyDet2
      ring
    rw [hdiag, hoff]
    refine ⟨rfl, rfl, by positivity, by omega, ?_⟩
    intro hm₂
    have hm_sub : 0 < m - 1 := by omega
    have hsq : 0 < (m - 1) ^ 2 := by positivity
    nlinarith
  · intro g B f _ hf
    induction g with
    | zero => simp [prodNat]
    | succ g ih =>
      obtain ⟨hlo, hhi, hconst⟩ := ih (fun k hk => hf k (hk.trans (Nat.lt_succ_self g)))
      obtain ⟨hglo, hghi⟩ := hf g (Nat.lt_succ_self g)
      simp only [prodNat, pow_succ, hconst]
      exact ⟨by simpa using Nat.mul_le_mul hlo hglo, Nat.mul_le_mul hhi hghi, trivial⟩
