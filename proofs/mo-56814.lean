import OMAStatements.S_mo_56814
import Mathlib

-- (1) sum of real squares. (2) phi lands on the conic (I^2 = -1); phi = 0 forces s^2 = t^2 = 0.
-- (3) with a = x - i y, b = x + i y we have a b = -z^2; if a ≠ 0 take s^2 = a/2, t = z/(2s);
-- if a = 0 then z = 0, take s = 0 and -2 t^2 = b. Then v = phi s t exactly.
-- (4) phi (d s, d t) = d^2 phi (s, t); conversely, with s ≠ 0 put d = s'/s (else d = t'/t).

namespace OMA.Proof_mo_56814

open OMA.S_mo_56814 Complex

lemma phi0 (s t : ℂ) : phi s t 0 = s ^ 2 - t ^ 2 := rfl
lemma phi1 (s t : ℂ) : phi s t 1 = I * (s ^ 2 + t ^ 2) := rfl
lemma phi2 (s t : ℂ) : phi s t 2 = 2 * s * t := rfl

lemma vec_ext {u w : Fin 3 → ℂ} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) : u = w := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma part1 : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro x y z h
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

lemma part2 : ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
    phi s t ≠ 0 ∧ phi s t 0 ^ 2 + phi s t 1 ^ 2 + phi s t 2 ^ 2 = 0 := by
  intro s t hst
  refine ⟨?_, ?_⟩
  · intro h
    have h0 : phi s t 0 = 0 := by rw [h]; rfl
    have h1 : phi s t 1 = 0 := by rw [h]; rfl
    rw [phi0] at h0
    rw [phi1] at h1
    have h1' : s ^ 2 + t ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h I_ne_zero
      · exact h
    have hs : s ^ 2 = 0 := by linear_combination (h0 + h1') / 2
    have ht : t ^ 2 = 0 := by linear_combination (h1' - h0) / 2
    rcases hst with h | h
    · exact h (pow_eq_zero_iff two_ne_zero |>.mp hs)
    · exact h (pow_eq_zero_iff two_ne_zero |>.mp ht)
  · rw [phi0, phi1, phi2]
    linear_combination ((s ^ 2 + t ^ 2) ^ 2) * I_sq

lemma part3 : ∀ v : Fin 3 → ℂ, v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 →
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • phi s t := by
  intro v hv hq
  set a := v 0 - I * v 1 with ha
  set b := v 0 + I * v 1 with hb
  have hab : a * b = - v 2 ^ 2 := by
    rw [ha, hb]; linear_combination hq - v 1 ^ 2 * I_sq
  -- every v is exactly phi s t once 2 s^2 = a, -2 t^2 = b, 2 s t = v 2
  have recon : ∀ s t : ℂ, 2 * s ^ 2 = a → -2 * t ^ 2 = b → 2 * s * t = v 2 →
      v = (1 : ℂ) • phi s t := by
    intro s t h1 h2 h3
    rw [one_smul]
    apply vec_ext
    · rw [phi0]; linear_combination (-(h1 + h2)) / 2 + (ha + hb) / 2
    · rw [phi1]
      linear_combination (I * (-h1 + h2)) / 2 + (I * (ha - hb)) / 2 + v 1 * I_sq
    · rw [phi2]; exact h3.symm
  by_cases ha0 : a = 0
  · have hz : v 2 = 0 := by
      have : v 2 ^ 2 = 0 := by rw [ha0, zero_mul] at hab; linear_combination hab
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have hb0 : b ≠ 0 := by
      intro hb0
      apply hv
      apply vec_ext
      · show v 0 = 0; linear_combination (ha0 + hb0) / 2 - (ha + hb) / 2
      · show v 1 = 0
        linear_combination (I * (ha0 - hb0)) / 2 - (I * (ha - hb)) / 2 + v 1 * I_sq
      · exact hz
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (-b / 2)
    refine ⟨0, t, Or.inr ?_, 1, one_ne_zero, recon 0 t (by rw [ha0]; ring) ?_ (by rw [hz]; ring)⟩
    · rintro rfl; apply hb0; linear_combination -2 * ht
    · linear_combination 2 * ht
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (a / 2)
    have hs0 : s ≠ 0 := by rintro rfl; apply ha0; linear_combination 2 * hs
    refine ⟨s, v 2 / (2 * s), Or.inl hs0, 1, one_ne_zero, recon s (v 2 / (2 * s)) ?_ ?_ ?_⟩
    · linear_combination -2 * hs
    · have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs0
      have ha' : a = 2 * s ^ 2 := by linear_combination 2 * hs
      have hc2 : 2 * s * (v 2 / (2 * s)) = v 2 := by field_simp
      have key : (2 * s) ^ 2 * (-2 * (v 2 / (2 * s)) ^ 2) = (2 * s) ^ 2 * b := by
        rw [show (2 * s) ^ 2 * (-2 * (v 2 / (2 * s)) ^ 2) =
          -2 * (2 * s * (v 2 / (2 * s))) ^ 2 by ring, hc2]
        linear_combination (-2) * hab + 2 * b * ha'
      exact mul_left_cancel₀ (pow_ne_zero 2 h2s) key
    · field_simp

lemma part4 : ∀ s t s' t' : ℂ, (s ≠ 0 ∨ t ≠ 0) → (s' ≠ 0 ∨ t' ≠ 0) →
    ((∃ c : ℂ, c ≠ 0 ∧ phi s' t' = c • phi s t) ↔
      ∃ d : ℂ, d ≠ 0 ∧ s' = d * s ∧ t' = d * t) := by
  intro s t s' t' hst hst'
  constructor
  · rintro ⟨c, hc, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pi.smul_apply, smul_eq_mul, phi0, phi1, phi2] at h0 h1 h2
    have hs2 : s' ^ 2 = c * s ^ 2 := by
      linear_combination (h0 + (-I) * h1) / 2 + ((s' ^ 2 + t' ^ 2) - c * (s ^ 2 + t ^ 2)) * I_sq / 2
    have ht2 : t' ^ 2 = c * t ^ 2 := by
      linear_combination (-h0 + (-I) * h1) / 2 + ((s' ^ 2 + t' ^ 2) - c * (s ^ 2 + t ^ 2)) * I_sq / 2
    have hst2 : s' * t' = c * (s * t) := by linear_combination h2 / 2
    by_cases hs : s = 0
    · have ht : t ≠ 0 := hst.resolve_left (not_not.mpr hs)
      have hs' : s' = 0 := by
        rw [hs] at hs2; exact pow_eq_zero_iff two_ne_zero |>.mp (by rw [hs2]; ring)
      refine ⟨t' / t, ?_, by rw [hs, hs']; ring, by field_simp⟩
      intro h0'
      have : t' = 0 := by
        have := div_eq_zero_iff.mp h0'; rcases this with h | h
        · exact h
        · exact absurd h ht
      exact hst'.elim (fun h => h hs') (fun h => h this)
    · have hc' : c = (s' / s) ^ 2 := by field_simp; linear_combination -hs2
      refine ⟨s' / s, ?_, by field_simp, ?_⟩
      · intro h0'
        apply hc; rw [hc', h0']; ring
      · have hd : s' / s ≠ 0 := by
          intro h0'; apply hc; rw [hc', h0']; ring
        have hs'0 : s' ≠ 0 := by
          intro h; apply hd; rw [h, zero_div]
        apply mul_left_cancel₀ hs'0
        have e : s' = (s' / s) * s := by field_simp
        calc s' * t' = c * (s * t) := hst2
          _ = (s' / s) ^ 2 * (s * t) := by rw [hc']
          _ = ((s' / s) * s) * ((s' / s) * t) := by ring
          _ = s' * ((s' / s) * t) := by rw [← e]
  · rintro ⟨d, hd, rfl, rfl⟩
    refine ⟨d ^ 2, pow_ne_zero 2 hd, ?_⟩
    apply vec_ext
    · simp only [Pi.smul_apply, smul_eq_mul, phi0]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, phi1]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, phi2]; ring

theorem main_proof :
    (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
      phi s t ≠ 0 ∧ phi s t 0 ^ 2 + phi s t 1 ^ 2 + phi s t 2 ^ 2 = 0) ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 →
      ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • phi s t) ∧
    (∀ s t s' t' : ℂ, (s ≠ 0 ∨ t ≠ 0) → (s' ≠ 0 ∨ t' ≠ 0) →
      ((∃ c : ℂ, c ≠ 0 ∧ phi s' t' = c • phi s t) ↔
        ∃ d : ℂ, d ≠ 0 ∧ s' = d * s ∧ t' = d * t)) :=
  ⟨part1, part2, part3, part4⟩

end OMA.Proof_mo_56814

theorem OMA.solution : type_of% @OMA.S_mo_56814.main := OMA.Proof_mo_56814.main_proof
