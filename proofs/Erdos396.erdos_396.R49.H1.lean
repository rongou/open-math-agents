import OMAReductions.R_Erdos396_erdos_396_R49
import Mathlib

-- Step Erdos396.erdos_396.R49.H1: hypothesis H1 of reduction Erdos396.erdos_396.R49

/-!
# Erdos396.erdos_396.R49.H1

`n.descFactorial (k + 1) = (k + 1)! * n.choose (k + 1)`, so divisibility of the central binomial by
the product splits through `Nat.dvd_div_iff_mul_dvd`. If `((k + 1)!) ^ 2 ∣ n - (k + 1)` then each
factor `n - j` is `≡ k + 1 - j`, so `n.descFactorial (k + 1) ≡ (k + 1)!` modulo `((k + 1)!) ^ 2`;
cancelling `(k + 1)!` gives `n.choose (k + 1) ≡ 1` modulo `(k + 1)!`, hence coprimality, the
roughness of the binomial coefficient, and the split of divisibility into coprime factors.
-/

namespace E396R49

theorem desc_mod (k n T : ℕ) (hT : n - (k + 1) = T) (M : ℕ) (hM : M ∣ T) (hkn : k + 1 ≤ n) :
    ∀ j, j ≤ k + 1 → n.descFactorial j ≡ (k + 1).descFactorial j [MOD M] := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.ModEq]
  | succ j ih =>
    intro hj
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    refine Nat.ModEq.mul ?_ (ih (by omega))
    obtain ⟨t, rfl⟩ := hM
    rw [show n - j = (k + 1 - j) + M * t by omega]
    exact Nat.add_mul_mod_self_left _ _ _

theorem cop (k n : ℕ) (hkn : k + 1 < n) (hd : ((k + 1).factorial) ^ 2 ∣ n - (k + 1)) :
    Nat.Coprime (n.choose (k + 1)) ((k + 1).factorial) := by
  set F := (k + 1).factorial with hF
  have hFpos : 0 < F := Nat.factorial_pos _
  have h1 := desc_mod k n (n - (k + 1)) rfl (F ^ 2) hd (by omega) (k + 1) le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, ← hF] at h1
  unfold Nat.ModEq at h1
  rw [sq, Nat.mul_mod_mul_left] at h1
  have h2 : F % (F * F) = F * (1 % F) := by
    rw [← Nat.mul_mod_mul_left, mul_one]
  rw [h2] at h1
  exact (Nat.ModEq.gcd_eq (Nat.eq_of_mul_eq_mul_left hFpos h1)).trans (Nat.gcd_one_left _)

end E396R49

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R49.H1 := by
  refine ⟨fun k n hkn => ⟨Nat.descFactorial_eq_factorial_mul_choose n (k + 1), ?_⟩,
    fun k n hkn hd => ?_⟩
  · rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact ⟨fun h => have hF := (Dvd.intro _ rfl).trans h; ⟨hF, (Nat.dvd_div_iff_mul_dvd hF).2 h⟩,
      fun ⟨hF, hC⟩ => (Nat.dvd_div_iff_mul_dvd hF).1 hC⟩
  · have hc := E396R49.cop k n hkn hd
    refine ⟨fun p hp hpd => ?_, hc, ?_⟩
    · by_contra! hle
      exact hp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hpd hc).eq_one_of_dvd (Nat.dvd_factorial hp.pos hle))
    · rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨hF, hC⟩ => hc.symm.mul_dvd_of_dvd_of_dvd hF hC⟩
