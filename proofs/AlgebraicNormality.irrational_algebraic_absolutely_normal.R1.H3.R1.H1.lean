import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1

-- Step AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3.R1.H1: hypothesis H1 of reduction AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3.R1
-- Credit: @ryanchard
-- H1 := (∀ x : ℝ, 0 < x → x < 1 / 2 → IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →     (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x) →   (∀ x : ℝ, IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →     (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x)

open NormalNumber

namespace OMA.TickAN

lemma nat_compl (b M a k : ℕ) (hb : 0 < b) (h : a + 1 + k = b * M) :
    k % b = b - 1 - a % b := by
  have hr : a % b < b := Nat.mod_lt _ hb
  have ha : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hqM : a / b < M := by
    have : b * (a / b) < b * M := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨s, hs⟩ : ∃ s, M = a / b + 1 + s := ⟨M - (a / b + 1), by omega⟩
  rw [hs, mul_add, mul_add, mul_one] at h
  have hk : k = b * s + (b - 1 - a % b) := by omega
  rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

lemma compl (b : ℕ) (hb : 2 ≤ b) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hirr : Irrational t) (n : ℕ) :
    ⌊(b : ℝ) ^ (n + 1) * (1 - t)⌋₊ % b = b - 1 - ⌊(b : ℝ) ^ (n + 1) * t⌋₊ % b := by
  set N : ℕ := b ^ (n + 1) with hN
  have hNc : ((N : ℕ) : ℝ) = (b : ℝ) ^ (n + 1) := by simp [hN]
  rw [← hNc]
  set u : ℝ := (N : ℝ) * t with hu
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by positivity
    exact_mod_cast this
  have hu0 : 0 ≤ u := by positivity
  have huN : u < N := by
    have := mul_lt_mul_of_pos_left ht1 hNpos
    simpa [hu] using this
  set a : ℕ := ⌊u⌋₊ with ha
  have hau : (a : ℝ) ≤ u := Nat.floor_le hu0
  have hua : u < a + 1 := Nat.lt_floor_add_one u
  have hne : u ≠ a := by
    intro h
    apply hirr
    refine ⟨(a : ℚ) / N, ?_⟩
    push_cast
    rw [← h, hu]
    field_simp
  have hau' : (a : ℝ) < u := lt_of_le_of_ne hau (Ne.symm hne)
  have haN : a + 1 ≤ N := by
    have : (a : ℝ) < N := lt_trans hau' huN
    have : a < N := by exact_mod_cast this
    omega
  obtain ⟨k, hk⟩ : ∃ k, N = a + 1 + k := ⟨N - (a + 1), by omega⟩
  have hfl : ⌊(N : ℝ) * (1 - t)⌋₊ = k := by
    rw [Nat.floor_eq_iff (by nlinarith)]
    have hkc : (N : ℝ) = a + 1 + k := by exact_mod_cast hk
    constructor <;> nlinarith
  rw [hfl]
  have hbN : N = b * b ^ n := by rw [hN, pow_succ, mul_comm]
  exact nat_compl b (b ^ n) a k (by omega) (by omega)

lemma transfer (b : ℕ) (hb : 2 ≤ b) (x z : ℝ)
    (hd : ∀ n, digitSeq b x n = b - 1 - digitSeq b z n) (hz : IsNormalInBase b z) :
    IsNormalInBase b x := by
  intro k w hw
  have := hz k (fun j => b - 1 - w j) (fun j => by omega)
  refine this.congr (fun n => ?_)
  congr 3
  apply Finset.filter_congr
  intro i _
  apply forall_congr'
  intro j
  rw [hd]
  have h1 : digitSeq b z (i + j) < b := Nat.mod_lt _ (by omega)
  have h2 := hw j
  omega

end OMA.TickAN

open OMA.TickAN in
theorem OMA.solution : OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1 := by
  intro h2 x hint hirr b hb hpow
  set y := Int.fract x with hy
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  have hyx : y = x - (⌊x⌋ : ℝ) := rfl
  have hyirr : Irrational y := by
    rintro ⟨q, hq⟩
    apply hirr
    refine ⟨q + ⌊x⌋, ?_⟩
    push_cast
    rw [hq, hyx]
    ring
  have hfl : IsIntegral ℤ ((⌊x⌋ : ℤ) : ℝ) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := ⌊x⌋))
  have hyint : IsIntegral ℤ y := by
    rw [hyx]
    exact hint.sub hfl
  have hyne0 : y ≠ 0 := by
    intro h
    apply hyirr
    exact ⟨0, by rw [h]; simp⟩
  have hyne : y ≠ 1 / 2 := by
    intro h
    apply hyirr
    exact ⟨1 / 2, by rw [h]; push_cast; ring⟩
  have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyne0)
  rcases lt_or_gt_of_ne hyne with hlt | hgt
  · have hn := h2 y hypos hlt hyint hyirr b hb hpow
    have e : digitSeq b x = digitSeq b y := by
      funext n
      simp [digitSeq, hy, Int.fract_fract]
    unfold IsNormalInBase at hn ⊢
    rw [e]
    exact hn
  · set z := 1 - y with hz
    have hzirr : Irrational z := by
      rintro ⟨q, hq⟩
      apply hyirr
      refine ⟨1 - q, ?_⟩
      push_cast
      rw [hq, hz]
      ring
    have hzint : IsIntegral ℤ z := by
      rw [hz]
      exact isIntegral_one.sub hyint
    have hz0 : 0 < z := by rw [hz]; linarith
    have hz1 : z < 1 / 2 := by rw [hz]; linarith
    have hn := h2 z hz0 hz1 hzint hzirr b hb hpow
    apply transfer b hb x z _ hn
    intro n
    have hfz : Int.fract z = z := Int.fract_eq_self.mpr ⟨hz0.le, by linarith⟩
    have hyz : y = 1 - z := by rw [hz]; ring
    have := compl b hb z hz0 (by linarith) hzirr n
    simp only [digitSeq, hfz]
    rw [← hy, hyz]
    exact this
