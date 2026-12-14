import OMAStatements.S_arxiv_2209_13571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  intro q hq a b c d
  have hq0 : 0 < q := by omega
  have big : ∀ x y : ℕ, y < x → 5 * q ^ y ≤ q ^ x := by
    intro x y h
    calc 5 * q ^ y ≤ q * q ^ y := Nat.mul_le_mul_right _ hq
      _ = q ^ (y + 1) := by ring
      _ ≤ q ^ x := Nat.pow_le_pow_right hq0 h
  have inj : ∀ x y : ℕ, q ^ x = q ^ y → x = y :=
    fun x y h => Nat.pow_right_injective (by omega : 2 ≤ q) h
  have pos : ∀ x : ℕ, 0 < q ^ x := fun x => Nat.pow_pos hq0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, inj _ _ (by omega)⟩
    by_cases had : a = d
    · subst had
      exact Or.inr ⟨rfl, inj _ _ (by omega)⟩
    have hbc : b ≠ c := by
      intro hbc
      subst hbc
      exact had (inj _ _ (by omega))
    have hbd : b ≠ d := by
      intro hbd
      subst hbd
      exact hac (inj _ _ (by omega))
    exfalso
    have pa := pos a
    have pb := pos b
    have pc := pos c
    have pd := pos d
    rcases le_total (max a b) (max c d) with hm | hm
    · rcases le_total c d with hcd | hcd
      · have h1 := big d a (by omega)
        have h2 := big d b (by omega)
        omega
      · have h1 := big c a (by omega)
        have h2 := big c b (by omega)
        omega
    · rcases le_total a b with hab | hab
      · have h1 := big b c (by omega)
        have h2 := big b d (by omega)
        omega
      · have h1 := big a c (by omega)
        have h2 := big a d (by omega)
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _
  · intro h
    have pb := pos b
    have pc := pos c
    have pd := pos d
    have hb : b < a := by
      by_contra hn
      have := Nat.pow_le_pow_right hq0 (not_lt.mp hn)
      omega
    have hc : c < a := by
      by_contra hn
      have := Nat.pow_le_pow_right hq0 (not_lt.mp hn)
      omega
    have hd : d < a := by
      by_contra hn
      have := Nat.pow_le_pow_right hq0 (not_lt.mp hn)
      omega
    have h1 := big a b hb
    have h2 := big a c hc
    have h3 := big a d hd
    omega
