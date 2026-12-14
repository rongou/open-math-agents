import OMAStatements.S_mo_152889

-- Reduction mo-152889.R1 of Positive ternary quadratic forms in the same genus that represent the same numbers
-- Credit: @deepqntm
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_152889_R1

open OMA.S_mo_152889

def H1 : Prop := ∀ x y z : ℤ,
    (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 0) →
    ¬ (3 : ℤ) ∣ z → ¬ (3 : ℤ) ∣ x - y →
    ∃ a b c : ℤ, Q₁ a b c = Q₂ x y z

def H2 : Prop := ∀ x y z : ℤ,
    (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0) ∨ (x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1) →
    ¬ (3 : ℤ) ∣ y - z → ¬ (3 : ℤ) ∣ x + y - z →
    ∃ a b c : ℤ, Q₂ a b c = Q₁ x y z

def H3 : Prop := ∀ x y z : ℤ, ∃ a b c : ℤ, Q₃ a b c = Q₄ x y z

def H4 : Prop := ∀ x y z : ℤ, ∃ a b c : ℤ, Q₄ a b c = Q₃ x y z

lemma liftA (p q r s t u v w m : ℤ)
    (hT : ∀ i j k : ℤ, Q₁ (p * i + q * j + r * k) (s * i + t * j + u * k) (v * i + w * j + m * k) =
      36 * Q₂ i j k)
    (x y z : ℤ) (h1 : (6 : ℤ) ∣ p * x + q * y + r * z) (h2 : (6 : ℤ) ∣ s * x + t * y + u * z)
    (h3 : (6 : ℤ) ∣ v * x + w * y + m * z) : ∃ a b c : ℤ, Q₁ a b c = Q₂ x y z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  refine ⟨a, b, c, ?_⟩
  have key := hT x y z
  rw [ha, hb, hc] at key
  have scale : Q₁ (6 * a) (6 * b) (6 * c) = 36 * Q₁ a b c := by
    simp only [Q₁]
    ring
  linarith

set_option synthInstance.maxSize 4096 in
lemma coverA : ∀ r : ℕ, r < 6 → ∀ s : ℕ, s < 6 → ∀ t : ℕ, t < 6 →
    (((r % 2 = 0 ∧ s % 2 = 0 ∧ t % 2 = 1) ∨ (r % 2 = 1 ∧ s % 2 = 1 ∧ t % 2 = 0)) ∧ t % 3 ≠ 0 ∧ (r + 2 * s) % 3 ≠ 0) ∨
    ((3 * r + 3 * t) % 6 = 0) ∨
    ((3 * s + 3 * t) % 6 = 0) ∨
    ((2 * r + 4 * s) % 6 = 0) ∨
    ((3 * r + 3 * s + 2 * t) % 6 = 0) := by
  decide

theorem repA (hres : H1) (x y z : ℤ) : ∃ a b c : ℤ, Q₁ a b c = Q₂ x y z := by
  have hx0 := Int.emod_nonneg x (by norm_num : (6 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 6)
  have hy0 := Int.emod_nonneg y (by norm_num : (6 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 6)
  have hz0 := Int.emod_nonneg z (by norm_num : (6 : ℤ) ≠ 0)
  have hz1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 6)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hy0
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hz0
  rcases coverA r (by omega) s (by omega) t (by omega) with h | h | h | h | h
  · exact hres x y z (by omega) (by omega) (by omega)
  · exact liftA (-3) (-6) 3 0 6 6 (-3) 0 (-3)
      (by intro i j k; simp only [Q₁, Q₂]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftA (-6) (-3) (-3) 0 6 6 0 (-3) 3
      (by intro i j k; simp only [Q₁, Q₂]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftA 2 (-2) 6 0 (-6) (-6) (-4) (-2) 0
      (by intro i j k; simp only [Q₁, Q₂]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftA (-3) 3 (-4) 0 (-6) (-6) (-3) (-3) 2
      (by intro i j k; simp only [Q₁, Q₂]; ring) x y z (by omega) (by omega) (by omega)

lemma liftB (p q r s t u v w m : ℤ)
    (hT : ∀ i j k : ℤ, Q₂ (p * i + q * j + r * k) (s * i + t * j + u * k) (v * i + w * j + m * k) =
      36 * Q₁ i j k)
    (x y z : ℤ) (h1 : (6 : ℤ) ∣ p * x + q * y + r * z) (h2 : (6 : ℤ) ∣ s * x + t * y + u * z)
    (h3 : (6 : ℤ) ∣ v * x + w * y + m * z) : ∃ a b c : ℤ, Q₂ a b c = Q₁ x y z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  refine ⟨a, b, c, ?_⟩
  have key := hT x y z
  rw [ha, hb, hc] at key
  have scale : Q₂ (6 * a) (6 * b) (6 * c) = 36 * Q₂ a b c := by
    simp only [Q₂]
    ring
  linarith

set_option synthInstance.maxSize 4096 in
lemma coverB : ∀ r : ℕ, r < 6 → ∀ s : ℕ, s < 6 → ∀ t : ℕ, t < 6 →
    (((r % 2 = 0 ∧ s % 2 = 1 ∧ t % 2 = 0) ∨ (r % 2 = 1 ∧ s % 2 = 1 ∧ t % 2 = 1)) ∧ (s + 2 * t) % 3 ≠ 0 ∧ (r + s + 2 * t) % 3 ≠ 0) ∨
    ((3 * r + 3 * s + 3 * t) % 6 = 0) ∨
    ((3 * s) % 6 = 0) ∨
    ((4 * r + 4 * s + 2 * t) % 6 = 0 ∧ (2 * r + 2 * s + 4 * t) % 6 = 0) ∨
    ((3 * r + 4 * s + 5 * t) % 6 = 0 ∧ (3 * r + 2 * s + t) % 6 = 0) := by
  decide

theorem repB (hres : H2) (x y z : ℤ) : ∃ a b c : ℤ, Q₂ a b c = Q₁ x y z := by
  have hx0 := Int.emod_nonneg x (by norm_num : (6 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 6)
  have hy0 := Int.emod_nonneg y (by norm_num : (6 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 6)
  have hz0 := Int.emod_nonneg z (by norm_num : (6 : ℤ) ≠ 0)
  have hz1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 6)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hy0
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hz0
  rcases coverB r (by omega) s (by omega) t (by omega) with h | h | h | h | h
  · exact hres x y z (by omega) (by omega) (by omega)
  · exact liftB 3 3 9 3 (-3) (-3) (-3) (-3) 3
      (by intro i j k; simp only [Q₂, Q₁]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftB (-6) (-3) 0 0 3 (-6) 0 3 6
      (by intro i j k; simp only [Q₂, Q₁]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftB (-2) (-2) 8 4 4 2 (-4) 2 (-2)
      (by intro i j k; simp only [Q₂, Q₁]; ring) x y z (by omega) (by omega) (by omega)
  · exact liftB 3 (-2) (-7) 3 4 5 (-3) 2 (-5)
      (by intro i j k; simp only [Q₂, Q₁]; ring) x y z (by omega) (by omega) (by omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_152889.main := by
  intro h1 h2 h3 h4
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro n ⟨x, y, z, rfl⟩
    exact repB h2 x y z
  · rintro n ⟨x, y, z, rfl⟩
    exact repA h1 x y z
  · rintro n ⟨x, y, z, rfl⟩
    exact h4 x y z
  · rintro n ⟨x, y, z, rfl⟩
    exact h3 x y z

end OMA.R_mo_152889_R1
