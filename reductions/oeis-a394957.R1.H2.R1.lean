import OMAReductions.R_oeis_a394957_R1

-- Reduction oeis-a394957.R1.H2.R1 of step oeis-a394957.R1.H2
-- Credit: @SubLebOw
-- A non-maximal row n > 400 has two distinct index pairs with equal sums. Normalized, they read
-- i < k ≤ l < j ≤ n/2 with C(n,i) + C(n,j) = C(n,k) + C(n,l), and then n + 1 < 3j (proved below).
-- Proved here: span 2, shape (a, a+3, a+1, a+2) and shape (a, a+4, a+2, a+2) force n+2, n+3, n+4 to be
-- squares (each reduces to an explicit quadratic equation). Every collision found for 52 < n ≤ 700 has one of these shapes.
-- H1: the seven other shapes of span 3 or 4.
-- H2: collisions of long span j ≥ i + 5, with the proved bound n + 1 < 3j as an extra hypothesis.

namespace OMA.R_oeis_a394957_R1_H2_R1

def H1 : Prop := ∀ n i k l j : ℕ, 400 < n → i < k → k ≤ l → l < j → j ≤ n / 2 → j ≤ i + 4 →
    i + 3 ≤ j → ¬ (j = i + 3 ∧ k = i + 1 ∧ l = i + 2) → ¬ (j = i + 4 ∧ k = i + 2 ∧ l = i + 2) →
    n.choose i + n.choose j = n.choose k + n.choose l →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

def H2 : Prop := ∀ n i k l j : ℕ, 400 < n → i < k → k ≤ l → l < j → j ≤ n / 2 → i + 5 ≤ j →
    n + 1 < 3 * j → n.choose i + n.choose j = n.choose k + n.choose l →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

lemma choose_lt_succ (n r : ℕ) (h : r + 1 ≤ n / 2) : n.choose r < n.choose (r + 1) := by
  have e := Nat.choose_succ_right_eq n r
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have hnr : r + 1 < n - r := by omega
  have : n.choose r * (r + 1) < n.choose (r + 1) * (r + 1) := by
    rw [e]; exact Nat.mul_lt_mul_of_pos_left hnr hpos
  exact Nat.lt_of_mul_lt_mul_right this

lemma choose_strict (n a b : ℕ) (hab : a < b) (hb : b ≤ n / 2) : n.choose a < n.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact lt_trans (ih h (by omega)) (choose_lt_succ n b hb)
    · subst h; exact choose_lt_succ n a hb

lemma choose_mono (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n / 2) : n.choose a ≤ n.choose b := by
  rcases Nat.lt_or_eq_of_le hab with h | h
  · exact le_of_lt (choose_strict n a b h hb)
  · rw [h]

lemma choose_inj (n a b : ℕ) (ha : a ≤ n / 2) (hb : b ≤ n / 2) (h : n.choose a = n.choose b) :
    a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (ne_of_lt (choose_strict n a b hab hb))
  · exact hab
  · exact absurd h.symm (ne_of_lt (choose_strict n b a hab ha))

lemma eT (n m : ℕ) (hm : m ≤ n) :
    ((n.choose (m + 1) : ℕ) : ℤ) * ((m : ℤ) + 1) = (n.choose m : ℤ) * ((n : ℤ) - m) := by
  have := Nat.choose_succ_right_eq n m
  rw [← Nat.cast_sub hm]; exact_mod_cast this

lemma shape2 (n a : ℕ) (hn : 400 < n) (ha : a + 2 ≤ n / 2)
    (h : n.choose a + n.choose (a + 2) = n.choose (a + 1) + n.choose (a + 1)) :
    ∃ d : ℕ, 4 ≤ d ∧ n + 2 = d ^ 2 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 2) = n.choose (a + 1) + n.choose (a + 1) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (4*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 8*(a:ℤ) + (n:ℤ)^2 - 5*(n:ℤ) + 2) = 0 := by
    linear_combination (((a:ℤ) + 1)*((a:ℤ) + 2)) * hz - (-3*(a:ℤ) + (n:ℤ) - 5) * e0 - ((a:ℤ) + 1) * e1
  have hQ0 : 4*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 8*(a:ℤ) + (n:ℤ)^2 - 5*(n:ℤ) + 2 = 0 := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  have hd : ((n - 2 * a - 2 : ℕ) : ℤ) = (n : ℤ) - 2 * a - 2 := by omega
  have key : n + 2 = (n - 2 * a - 2) ^ 2 := by
    have : ((n + 2 : ℕ) : ℤ) = ((n - 2 * a - 2 : ℕ) : ℤ) ^ 2 := by
      rw [hd]; push_cast; linear_combination -hQ0
    exact_mod_cast this
  refine ⟨n - 2 * a - 2, ?_, key⟩
  by_contra hc
  have h3 : n - 2 * a - 2 ≤ 3 := by omega
  have : (n - 2 * a - 2) ^ 2 ≤ 9 := by nlinarith
  omega

lemma shape3 (n a : ℕ) (hn : 400 < n) (ha : a + 3 ≤ n / 2)
    (h : n.choose a + n.choose (a + 3) = n.choose (a + 1) + n.choose (a + 2)) :
    ∃ d : ℕ, 4 ≤ d ∧ n + 3 = d ^ 2 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have e2 : (n.choose (a + 3) : ℤ) * ((a : ℤ) + 3) = (n.choose (a + 2) : ℤ) * ((n : ℤ) - (a + 2)) := by
    have := eT n (a + 2) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 3) = n.choose (a + 1) + n.choose (a + 2) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (((n:ℤ) + 1) * (4*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 12*(a:ℤ) + (n:ℤ)^2 - 7*(n:ℤ) + 6)) = 0 := by
    linear_combination (((a:ℤ) + 1)*((a:ℤ) + 2)*((a:ℤ) + 3)) * hz
      - ((a:ℤ)^2 - 3*(a:ℤ)*(n:ℤ) + 2*(a:ℤ) + (n:ℤ)^2 - 6*(n:ℤ) - 1) * e0
      - (-2*(a:ℤ)^2 + (a:ℤ)*(n:ℤ) - 7*(a:ℤ) + (n:ℤ) - 5) * e1
      - ((a:ℤ)^2 + 3*(a:ℤ) + 2) * e2
  have hQ1 := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  have hQ0 : 4*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 12*(a:ℤ) + (n:ℤ)^2 - 7*(n:ℤ) + 6 = 0 :=
    (mul_eq_zero.mp hQ1).resolve_left (by positivity)
  have hd : ((n - 2 * a - 3 : ℕ) : ℤ) = (n : ℤ) - 2 * a - 3 := by omega
  have key : n + 3 = (n - 2 * a - 3) ^ 2 := by
    have : ((n + 3 : ℕ) : ℤ) = ((n - 2 * a - 3 : ℕ) : ℤ) ^ 2 := by
      rw [hd]; push_cast; linear_combination -hQ0
    exact_mod_cast this
  refine ⟨n - 2 * a - 3, ?_, key⟩
  by_contra hc
  have h3 : n - 2 * a - 3 ≤ 3 := by omega
  have : (n - 2 * a - 3) ^ 2 ≤ 9 := by nlinarith
  omega

lemma shape4 (n a : ℕ) (hn : 400 < n) (ha : a + 4 ≤ n / 2)
    (h : n.choose a + n.choose (a + 4) = n.choose (a + 2) + n.choose (a + 2)) :
    ∃ d : ℕ, 4 ≤ d ∧ n + 4 = d ^ 2 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have e2 : (n.choose (a + 3) : ℤ) * ((a : ℤ) + 3) = (n.choose (a + 2) : ℤ) * ((n : ℤ) - (a + 2)) := by
    have := eT n (a + 2) (by omega); push_cast at this; linear_combination this
  have e3 : (n.choose (a + 4) : ℤ) * ((a : ℤ) + 4) = (n.choose (a + 3) : ℤ) * ((n : ℤ) - (a + 3)) := by
    have := eT n (a + 3) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 4) = n.choose (a + 2) + n.choose (a + 2) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (((n:ℤ) + 1) * ((n:ℤ) + 2) * (4*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 16*(a:ℤ) + (n:ℤ)^2 - 9*(n:ℤ) + 12)) = 0 := by
    linear_combination (((a:ℤ) + 1)*((a:ℤ) + 2)*((a:ℤ) + 3)*((a:ℤ) + 4)) * hz
      - ((a:ℤ)^3 + (a:ℤ)^2*(n:ℤ) + 10*(a:ℤ)^2 - 3*(a:ℤ)*(n:ℤ)^2 - 2*(a:ℤ)*(n:ℤ) + 27*(a:ℤ) + (n:ℤ)^3 - 6*(n:ℤ)^2 - 13*(n:ℤ) + 18) * e0
      - (-(a:ℤ)^3 - 2*(a:ℤ)^2*(n:ℤ) - 10*(a:ℤ)^2 + (a:ℤ)*(n:ℤ)^2 - 7*(a:ℤ)*(n:ℤ) - 27*(a:ℤ) + (n:ℤ)^2 - 5*(n:ℤ) - 18) * e1
      - (-(a:ℤ)^3 + (a:ℤ)^2*(n:ℤ) - 6*(a:ℤ)^2 + 3*(a:ℤ)*(n:ℤ) - 11*(a:ℤ) + 2*(n:ℤ) - 6) * e2
      - ((a:ℤ)^3 + 6*(a:ℤ)^2 + 11*(a:ℤ) + 6) * e3
  have hQ1 := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  have hQ0 : 4*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 16*(a:ℤ) + (n:ℤ)^2 - 9*(n:ℤ) + 12 = 0 :=
    (mul_eq_zero.mp hQ1).resolve_left (by positivity)
  have hd : ((n - 2 * a - 4 : ℕ) : ℤ) = (n : ℤ) - 2 * a - 4 := by omega
  have key : n + 4 = (n - 2 * a - 4) ^ 2 := by
    have : ((n + 4 : ℕ) : ℤ) = ((n - 2 * a - 4 : ℕ) : ℤ) ^ 2 := by
      rw [hd]; push_cast; linear_combination -hQ0
    exact_mod_cast this
  refine ⟨n - 2 * a - 4, ?_, key⟩
  by_contra hc
  have h3 : n - 2 * a - 4 ≤ 3 := by omega
  have : (n - 2 * a - 4) ^ 2 ≤ 9 := by nlinarith
  omega

/-- Normal form of a collision whose larger top index is `j`. -/
lemma normalize (n i j k l : ℕ) (hij : i ≤ j) (hj : j ≤ n / 2) (hkl : k ≤ l) (hlj : l ≤ j)
    (hne : (i, j) ≠ (k, l)) (h : n.choose i + n.choose j = n.choose k + n.choose l) :
    i < k ∧ l < j := by
  rcases Nat.lt_or_eq_of_le hlj with hl | hl
  · refine ⟨?_, hl⟩
    have h1 : n.choose l < n.choose j := choose_strict n l j hl hj
    have h2 : n.choose i < n.choose k := by omega
    by_contra hc
    have := choose_mono n k i (by omega) (by omega)
    omega
  · subst hl
    have : n.choose i = n.choose k := by omega
    have := choose_inj n i k (by omega) (by omega) this
    exact absurd (by rw [this]) hne

/-- The far bound: the top index of a normalized collision exceeds (n+1)/3. -/
lemma far_bound (n i k l j : ℕ) (hik : i < k) (hkl : k ≤ l) (hlj : l < j) (hj : j ≤ n / 2)
    (h : n.choose i + n.choose j = n.choose k + n.choose l) : n + 1 < 3 * j := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  have hkt : n.choose k ≤ n.choose t := choose_mono n k t (by omega) (by omega)
  have hlt : n.choose l ≤ n.choose t := choose_mono n l t (by omega) (by omega)
  have hi : 0 < n.choose i := Nat.choose_pos (by omega)
  have hlt2 : n.choose (t + 1) < 2 * n.choose t := by omega
  have e := Nat.choose_succ_right_eq n t
  have hpos : 0 < n.choose t := Nat.choose_pos (by omega)
  have : n.choose t * (n - t) < n.choose t * (2 * (t + 1)) := by
    rw [← e]
    calc n.choose (t + 1) * (t + 1) < 2 * n.choose t * (t + 1) :=
          Nat.mul_lt_mul_of_pos_right hlt2 (by omega)
      _ = n.choose t * (2 * (t + 1)) := by ring
  have := Nat.lt_of_mul_lt_mul_left this
  omega

theorem main : H1 → H2 → OMA.R_oeis_a394957_R1.H2 := by
  intro h1 h2 n hn hcard
  rw [← OMA.R_oeis_a394957_R1.dom_card (n / 2)] at hcard
  unfold OMA.S_oeis_a394957.sumset at hcard
  obtain ⟨p, hp, q, hq, hpq, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun ij : ℕ × ℕ => n.choose ij.1 + n.choose ij.2)
    (fun a ha => Finset.mem_image_of_mem _ ha)
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
  simp only at hf
  have key : ∀ i j k l : ℕ, i ≤ j → j ≤ n / 2 → k ≤ l → l ≤ j → (i, j) ≠ (k, l) →
      n.choose i + n.choose j = n.choose k + n.choose l →
      (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
        ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2)) := by
    intro i j k l hij hj hkl hlj hne h
    obtain ⟨hik, hl⟩ := normalize n i j k l hij hj hkl hlj hne h
    by_cases hs : j ≤ i + 4
    · by_cases s2 : j = i + 2
      · obtain rfl : k = i + 1 := by omega
        obtain rfl : l = i + 1 := by omega
        subst s2
        obtain ⟨d, hd, hsq⟩ := shape2 n i hn hj h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inr (Or.inr hsq)⟩)))
      by_cases s3 : j = i + 3 ∧ k = i + 1 ∧ l = i + 2
      · obtain ⟨rfl, rfl, rfl⟩ := s3
        obtain ⟨d, hd, hsq⟩ := shape3 n i hn hj h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inr (Or.inl hsq)⟩)))
      by_cases s4 : j = i + 4 ∧ k = i + 2 ∧ l = i + 2
      · obtain ⟨rfl, rfl, rfl⟩ := s4
        obtain ⟨d, hd, hsq⟩ := shape4 n i hn hj h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inl hsq⟩)))
      exact h1 n i k l j hn hik hkl hl hj hs (by omega) s3 s4 h
    · exact h2 n i k l j hn hik hkl hl hj (by omega) (far_bound n i k l j hik hkl hl hj h) h
  rcases le_total l j with hlj | hjl
  · exact key i j k l hp.2 (by omega) hq.2 hlj hpq hf
  · exact key k l i j hq.2 (by omega) hp.2 hjl (Ne.symm hpq) hf.symm

end OMA.R_oeis_a394957_R1_H2_R1
