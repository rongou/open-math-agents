import OMAStatements.S_mo_83880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
  simp only [OMA.S_mo_83880.latticeTest, OMA.S_mo_83880.det, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rintro ⟨x, y, h1, h2⟩
    subst h1 h2
    split_ifs with hD hab hab2
    · exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩
    · push Not at hD
      refine ⟨by linear_combination y * hD, by linear_combination (-x) * hD, ?_⟩
      exact Dvd.dvd.add (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) _) (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _)
    · push Not at hab
      obtain ⟨h1, h2⟩ := hab
      subst h1 h2
      refine ⟨by ring, ?_⟩
      exact Dvd.dvd.add (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) _) (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _)
    · push Not at hab hab2
      obtain ⟨h1, h2⟩ := hab
      obtain ⟨h3, h4⟩ := hab2
      subst h1 h2 h3 h4
      simp
  · intro h
    split_ifs at h with hD hab hab2
    · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
      refine ⟨p, q, ?_, ?_⟩
      · apply mul_left_cancel₀ hD
        linear_combination -a1 * hp - b1 * hq
      · apply mul_left_cancel₀ hD
        linear_combination -a2 * hp - b2 * hq
    · push Not at hD
      obtain ⟨hac, hbc, k, hk⟩ := h
      have hg := Int.gcd_eq_gcd_ab a1 b1
      refine ⟨Int.gcdA a1 b1 * k, Int.gcdB a1 b1 * k, ?_, ?_⟩
      · rw [hk, hg]; ring
      · rcases hab with ha | hb
        · apply mul_left_cancel₀ ha
          linear_combination (Int.gcdB a1 b1 * k) * hD - a2 * hk - a2 * k * hg - hac
        · apply mul_left_cancel₀ hb
          linear_combination (Int.gcdA a1 b1 * k) * (-hD) - b2 * hk - b2 * k * hg - hbc
    · push Not at hab
      obtain ⟨h1, h2⟩ := hab
      subst h1 h2
      obtain ⟨hc, k, hk⟩ := h
      have hg := Int.gcd_eq_gcd_ab a2 b2
      refine ⟨Int.gcdA a2 b2 * k, Int.gcdB a2 b2 * k, by rw [hc]; ring, ?_⟩
      rw [hk, hg]; ring
    · obtain ⟨h1, h2⟩ := h
      exact ⟨0, 0, by simp [h1], by simp [h2]⟩
