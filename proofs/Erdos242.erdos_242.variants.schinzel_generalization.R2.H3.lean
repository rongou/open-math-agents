import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2
import Mathlib

/-!
Step proof of `H3` for `Erdos242.erdos_242.variants.schinzel_generalization.R2`:
every fraction `a / n` with `1 ≤ a ≤ 3` and `2 ≤ n` admits a three-term Egyptian
fraction representation with strictly increasing positive integer denominators.
-/

private lemma h3_case_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (1 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let m : ℕ := n * (n + 1)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith
  refine ⟨n + 1, m + 1, m * (m + 1), by omega, ?_, ?_, ?_⟩
  · dsimp [m]; nlinarith
  · nlinarith
  · have hmc : (m : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by dsimp [m]; push_cast; ring
    push_cast
    rw [hmc]
    field_simp
    ring

private lemma h3_case_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (2 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨2, 3, 6, by omega, by omega, by omega, ?_⟩
    norm_num
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := h3_case_one hk2
      refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
      subst hk
      calc
        (2 / ((k + k : ℕ) : ℚ)) = (1 / (k : ℚ)) := by
          push_cast
          field_simp
          ring
        _ = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := heq
    · have hk1 : 1 ≤ k := by omega
      let M : ℕ := (k + 1) * (2 * k + 1)
      have hM : 2 ≤ M := by dsimp [M]; nlinarith
      refine ⟨k + 1, M + 1, M * (M + 1), by omega, ?_, ?_, ?_⟩
      · dsimp [M]; nlinarith
      · nlinarith
      · subst hk
        have hMc : (M : ℚ) = ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) := by
          dsimp [M]; push_cast; ring
        push_cast
        rw [hMc]
        field_simp
        ring

private lemma h3_case_three {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (3 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  by_cases hn3 : n = 3
  · subst hn3
    refine ⟨2, 3, 6, by omega, by omega, by omega, ?_⟩
    norm_num
  · have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · let k : ℕ := n / 3
      have hnk : n = 3 * k := by omega
      have hk2 : 2 ≤ k := by omega
      obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := h3_case_one hk2
      refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
      rw [hnk]
      calc
        (3 / ((3 * k : ℕ) : ℚ)) = (1 / (k : ℚ)) := by
          push_cast
          field_simp
        _ = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := heq
    · rcases Nat.even_or_odd n with ⟨u, hu⟩ | ⟨m, hm⟩
      · have hu2 : 2 ≤ u := by omega
        refine ⟨u, 2 * u + 1, (2 * u) * (2 * u + 1), by omega, by omega, ?_, ?_⟩
        · nlinarith
        · subst hu
          push_cast
          field_simp
          ring
      · let k : ℕ := n / 6
        have hnk : n = 6 * k + 1 := by omega
        have hk1 : 1 ≤ k := by omega
        let x : ℕ := 2 * k + 1
        let y : ℕ := 6 * k ^ 2 + 4 * k + 1
        let M : ℕ := (6 * k + 1) * (2 * k + 1)
        let z : ℕ := y * M
        refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
        · dsimp [x]; omega
        · dsimp [x, y]; nlinarith
        · dsimp [y, M, z]; nlinarith
        · rw [hnk]
          dsimp [x, y, M, z]
          push_cast
          field_simp
          ring
    · let k : ℕ := n / 3
      have hnk : n = 3 * k + 2 := by omega
      let M : ℕ := (k + 1) * (3 * k + 2)
      have hM : 2 ≤ M := by dsimp [M]; nlinarith
      refine ⟨k + 1, M + 1, M * (M + 1), by omega, ?_, ?_, ?_⟩
      · dsimp [M]; nlinarith
      · nlinarith
      · rw [hnk]
        have hMc : (M : ℚ) = ((k : ℚ) + 1) * (3 * (k : ℚ) + 2) := by
          dsimp [M]; push_cast; ring
        push_cast
        rw [hMc]
        field_simp
        ring

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H3 := by
  intro a ha1 ha3 n hn
  have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha with rfl | rfl | rfl
  · simpa using h3_case_one hn
  · simpa using h3_case_two hn
  · simpa using h3_case_three hn
