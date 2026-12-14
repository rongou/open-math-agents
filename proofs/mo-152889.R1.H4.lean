import OMAReductions.R_mo_152889_R1

namespace OMA.Mo152889

open OMA.S_mo_152889

lemma liftD (p q r s t u v w m : ℤ)
    (hT : ∀ i j k : ℤ, Q₄ (p * i + q * j + r * k) (s * i + t * j + u * k) (v * i + w * j + m * k) =
      324 * Q₃ i j k)
    (x y z : ℤ) (h1 : (18 : ℤ) ∣ p * x + q * y + r * z) (h2 : (18 : ℤ) ∣ s * x + t * y + u * z)
    (h3 : (18 : ℤ) ∣ v * x + w * y + m * z) : ∃ a b c : ℤ, Q₄ a b c = Q₃ x y z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  refine ⟨a, b, c, ?_⟩
  have key := hT x y z
  rw [ha, hb, hc] at key
  have scale : Q₄ (18 * a) (18 * b) (18 * c) = 324 * Q₄ a b c := by
    simp only [Q₄]
    ring
  linarith

set_option synthInstance.maxSize 4096 in
lemma coverD : ∀ r : ℕ, r < 18 → ∀ s : ℕ, s < 18 → ∀ t : ℕ, t < 18 →
    ((9 * r + 9 * s) % 18 = 0) ∨
    ((9 * s) % 18 = 0) ∨
    ((12 * r + 6 * s + 12 * t) % 18 = 0 ∧ (15 * r + 12 * s + 6 * t) % 18 = 0 ∧ (3 * r + 6 * s + 12 * t) % 18 = 0) ∨
    ((6 * r + 6 * s + 6 * t) % 18 = 0 ∧ (12 * r + 12 * s + 12 * t) % 18 = 0) ∨
    ((6 * s) % 18 = 0 ∧ (9 * r + 12 * s) % 18 = 0 ∧ (9 * r + 6 * s) % 18 = 0) ∨
    ((2 * r + 8 * t) % 18 = 0 ∧ (10 * r + 4 * t) % 18 = 0) ∨
    ((2 * r + 12 * s + 8 * t) % 18 = 0 ∧ (r + 6 * s + 4 * t) % 18 = 0 ∧ (11 * r + 12 * s + 8 * t) % 18 = 0) ∨
    ((16 * r + 12 * s + 10 * t) % 18 = 0 ∧ (8 * r + 6 * s + 14 * t) % 18 = 0) := by
  decide +kernel

theorem repD (x y z : ℤ) : ∃ a b c : ℤ, Q₄ a b c = Q₃ x y z := by
  have hx0 := Int.emod_nonneg x (by norm_num : (18 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 18)
  have hy0 := Int.emod_nonneg y (by norm_num : (18 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 18)
  have hz0 := Int.emod_nonneg z (by norm_num : (18 : ℤ) ≠ 0)
  have hz1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 18)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hy0
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hz0
  rcases coverD r (by omega) s (by omega) t (by omega) with h | h | h | h | h | h | h | h
  · exact liftD (-18) 0 0 9 (-9) 18 (-9) (-9) (-18)
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftD 18 0 0 0 9 18 0 9 (-18)
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftD (-6) 6 (-24) 15 (-6) 6 (-15) (-12) (-6)
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftD 6 6 24 12 (-6) (-6) (-12) (-12) 6
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftD (-18) (-12) 0 9 12 18 (-9) 6 (-18)
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftD 2 18 8 10 0 (-14) (-16) 0 (-10)
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftD (-16) (-6) 8 1 (-12) (-14) (-7) 12 (-10)
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftD (-20) (-6) (-8) 8 (-12) 14 (-2) 12 10
      (by intro i j k; simp only [Q₄, Q₃]; ring) x y z (by omega) (by omega) (by omega)

end OMA.Mo152889

theorem OMA.solution : OMA.R_mo_152889_R1.H4 :=
  OMA.Mo152889.repD
