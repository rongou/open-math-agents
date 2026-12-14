import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `Erdos366.erdos_366.variants.weaker.R4.H2.R1.H1`

Recovers the consecutive `3`-full pair `(n, n + 1)` with `w = 2 * n + 1` from
`w ^ 2 = 4 * D * z ^ 6 + 1` via coprimality of `n` and `n + 1`.
-/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1.H1 := by
  intro D z w; intros
  let n := w / 2
  have h1 : w = 2 * n + 1 := by omega
  have f {a} b (e : a * b = D * z ^ 6 := by grind) (c : a.Coprime b := by simp)
      (_ : 2 ∣ a → 8 ∣ a := by omega) : Nat.Full 3 a := fun p h => by
    simp at h
    by_cases h2 : p = 2
    · subst h2; grind
    · rw [← ((c.of_dvd_left h.2.1).pow_left 3).dvd_mul_right, e]
      have : p ∣ z → p ^ 3 ∣ z ^ 6 := fun ⟨k, r⟩ => ⟨p ^ 3 * k ^ 6, by grind⟩
      grind [h.1.dvd_mul, h.1.dvd_of_dvd_pow]
  exact ⟨n, by omega, h1, f (n + 1), f n⟩
