import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H2 := by
  intro a N _ hmul
  have key : ∀ p r : ℕ, p.Prime → a p * a (p ^ (r + 1)) =
      a (p ^ (r + 2)) + (if p.Coprime N then (p : ℂ) * a (p ^ r) else 0) := by
    intro p r hp
    have h := hmul p (p ^ (r + 1))
    have hg : p.gcd (p ^ (r + 1)) = p := Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero r))
    have h1p : (1 : ℕ) ≠ p := (Nat.Prime.one_lt hp).ne
    rw [hg, Nat.Prime.divisors hp, Finset.sum_pair h1p] at h
    have e1 : p * p ^ (r + 1) / 1 ^ 2 = p ^ (r + 2) := by rw [one_pow, Nat.div_one, ← pow_succ']
    have e2 : p * p ^ (r + 1) / p ^ 2 = p ^ r := by
      rw [← pow_succ', show r + 1 + 1 = r + 2 by ring, pow_add]
      exact Nat.mul_div_cancel _ (pow_pos hp.pos 2)
    rw [e1, e2] at h
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · intro m n hmn
    have h := hmul m n
    rw [Nat.Coprime.gcd_eq_one hmn, Nat.divisors_one, Finset.sum_singleton] at h
    simpa using h.symm
  · intro p r hp hpN
    have h := key p r hp
    rw [if_pos ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)] at h
    rw [h]; ring
  · intro p r hp hpN
    have h := key p r hp
    rw [if_neg (fun hc => (Nat.Prime.coprime_iff_not_dvd hp).mp hc hpN), add_zero] at h
    exact h.symm
