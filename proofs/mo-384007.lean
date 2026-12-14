import OMAStatements.S_mo_384007
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.Basic

open OMA.S_mo_384007

theorem OMA.solution : type_of% @OMA.S_mo_384007.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro R _ α β γ δ b00 b01 b11
    dsimp only
    unfold gl2ActSym2 quadricHurwitz quadricRestrict binQuadDisc
    ring
  · intro K _ h2 b00 b01 b11
    unfold quadricHurwitz quadricRestrict binQuadDisc
    constructor
    · intro h
      have hdet : b01 ^ 2 = b00 * b11 := by
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by ring
          rw [this]
          exact mul_ne_zero h2 h2
        have h4eq : (4 : K) * (b01 ^ 2 - b00 * b11) = 0 := by
          calc
            (4 : K) * (b01 ^ 2 - b00 * b11)
                = (2 * b01) ^ 2 - 4 * b00 * b11 := by ring
            _ = 0 := h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h4eq).resolve_left h4)
      by_cases hb : b00 = 0
      · subst b00
        have hb01 : b01 = 0 := sq_eq_zero_iff.mp (by simpa using hdet)
        refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;> simp [hb01]
      · refine ⟨b01, -b00, Or.inr (neg_ne_zero.mpr hb), ?_, ?_⟩
        · ring
        · rw [show 2 * (b01 * b01 + b11 * -b00) = 2 * (b01 ^ 2 - b00 * b11) by ring,
            hdet, sub_self, mul_zero]
    · rintro ⟨u, v, huv, h₁, h₂⟩
      have hu' : b00 * u + b01 * v = 0 := (mul_eq_zero.mp h₁).resolve_left h2
      have hv' : b01 * u + b11 * v = 0 := (mul_eq_zero.mp h₂).resolve_left h2
      have hdet : b01 ^ 2 - b00 * b11 = 0 := by
        rcases huv with hu | hv
        · have hprod : (b01 ^ 2 - b00 * b11) * u =
              b01 * (b01 * u + b11 * v) - b11 * (b00 * u + b01 * v) := by ring
          rw [hv', hu', mul_zero, mul_zero, sub_zero] at hprod
          exact (mul_eq_zero.mp hprod).resolve_right hu
        · have hprod : (b01 ^ 2 - b00 * b11) * v =
              b01 * (b00 * u + b01 * v) - b00 * (b01 * u + b11 * v) := by ring
          rw [hu', hv', mul_zero, mul_zero, sub_zero] at hprod
          exact (mul_eq_zero.mp hprod).resolve_right hv
      calc
        (2 * b01) ^ 2 - 4 * b00 * b11 = 4 * (b01 ^ 2 - b00 * b11) := by ring
        _ = 0 := by rw [hdet, mul_zero]
  · intro K _ α β γ δ f
    unfold binCubicDisc gl2ActCubic
    ring
  · intro R _ p q r s
    unfold binCubicDisc cubicWithDoubleRoot
    ring
  · intro δ g hδ hg
    unfold pluckerBound
    rcases δ with _ | _ | δ
    · omega
    · simp at hg ⊢
      omega
    · have hgenus : 2 * g ≤ (δ + 1) * δ := by simpa using hg
      have hsub : δ + 1 + 1 - 1 = δ + 1 := by omega
      rw [hsub]
      calc
        2 * (δ + 1 + 1) + 2 * g - 2 = 2 * (δ + 1) + 2 * g := by omega
        _ ≤ 2 * (δ + 1) + (δ + 1) * δ := Nat.add_le_add_left hgenus _
        _ = (δ + 1 + 1) * (δ + 1) := by ring
  · have hadd : ∀ a b : ℕ, pluckerBound a + pluckerBound b ≤ pluckerBound (a + b) := by
      intro a b
      unfold pluckerBound
      rcases a with _ | a
      · simp
      · rcases b with _ | b
        · simp
        · simp only [Nat.add_succ_sub_one, Nat.succ_sub_one]
          nlinarith
    intro ds
    induction ds with
    | nil => simp [pluckerBound]
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (Nat.add_le_add_left ih _) (hadd d ds.sum)
  · intro r d δ hδ
    have hmono : pluckerBound δ ≤ pluckerBound (d ^ r) := by
      unfold pluckerBound
      exact Nat.mul_le_mul hδ (Nat.sub_le_sub_right hδ 1)
    exact ⟨hmono, Nat.mul_le_mul_left _ hmono⟩
  · intro K _ p hp _ x y z
    refine ⟨?_, ?_, ?_⟩
    · unfold fermatGrad
      have hp1 : ((p + 1 : ℕ) : K) = 1 := by
        push_cast
        rw [CharP.cast_eq_zero, zero_add]
      simp [hp1]
    · intro h
      unfold fermatForm at h ⊢
      have hpow : (x ^ (p + 1) + y ^ (p + 1) + z ^ (p + 1)) ^ p =
          (x ^ p) ^ (p + 1) + (y ^ p) ^ (p + 1) + (z ^ p) ^ (p + 1) := by
        rw [add_pow_char, add_pow_char]
        simp only [← pow_mul, mul_comm p (p + 1)]
      rw [← hpow, h, zero_pow hp.out.ne_zero]
    · have hsub : p + 1 - 1 = p := by omega
      rw [pluckerBound, hsub]
      have hp1 : 1 < p := hp.out.two_le
      simpa only [mul_one] using
        (mul_lt_mul_of_pos_left hp1 (show 0 < p + 1 by omega))
