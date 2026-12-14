import OMAReductions.R_oeis_a283269_R2
import Mathlib

/-!
Lagrange reduction for discriminant `-35`. If `a` is odd and `a ∣ b² + 35`, we may take `b` odd, so
`4a ∣ b² + 35` and the form `(a, b, c)` with `c = (b² + 35)/(4a)` has discriminant `-35` and
represents `a`. Translations `x ↦ x - k y` and the swap `(A, B, C) ↦ (C, -B, A)` reduce it, by strong
induction on the first coefficient, to `|B| ≤ A ≤ C`, which forces `A ≤ 3`: the reduced forms are
`x² ± xy + 9y²` and `3x² ± xy + 3y²`. The principal form takes only the values `0, 1, 4` mod 5,
so `a ≡ 2, 3 (mod 5)` is represented by `3u² + uv + 3v²`.
-/

namespace OMA.P_oeis_a283269_R2_H1

def Rep (A B C a : ℤ) : Prop := ∃ x y : ℤ, a = A * x ^ 2 + B * x * y + C * y ^ 2

lemma rep_translate {A B C a : ℤ} (k : ℤ) (h : Rep A B C a) :
    Rep A (B + 2 * k * A) (C + k * B + k ^ 2 * A) a := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨x - k * y, y, by ring⟩

lemma rep_swap {A B C a : ℤ} (h : Rep A B C a) : Rep C (-B) A a := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨y, -x, by ring⟩

lemma rep_neg {A B C a : ℤ} (h : Rep A B C a) : Rep A (-B) C a := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨-x, y, by ring⟩

theorem reduce : ∀ (n : ℕ) (A B C a : ℤ), A.toNat = n → 0 < A → B ^ 2 - 4 * A * C = -35 →
    Rep A B C a → Rep 1 1 9 a ∨ Rep 3 1 3 a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B C a hn hA hdisc hrep
    -- translate so that the middle coefficient lies in [-A, A)
    set r := (B + A) % (2 * A) - A with hr
    have h2A : 0 < 2 * A := by omega
    have hr0 : 0 ≤ (B + A) % (2 * A) := Int.emod_nonneg _ (by omega)
    have hr1 : (B + A) % (2 * A) < 2 * A := Int.emod_lt_of_pos _ h2A
    have hdiv : 2 * A * ((B + A) / (2 * A)) + (B + A) % (2 * A) = B + A := Int.mul_ediv_add_emod _ _
    set k := -((B + A) / (2 * A)) with hk
    have hB' : B + 2 * k * A = r := by rw [hr, hk]; linarith
    set C' := C + k * B + k ^ 2 * A with hC'
    have hrep' : Rep A r C' a := hB' ▸ rep_translate k hrep
    have hdisc' : r ^ 2 - 4 * A * C' = -35 := by rw [← hB', hC']; linear_combination hdisc
    have hrA : -A ≤ r ∧ r < A := ⟨by omega, by omega⟩
    have hC'pos : 0 < C' := by nlinarith
    clear_value r C'
    by_cases hAC : A ≤ C'
    · -- reduced: 3 A² ≤ 35
      have hA3 : A ≤ 3 := by nlinarith
      have hr2 : r ^ 2 ≤ A ^ 2 := by nlinarith
      interval_cases A
      · -- A = 1
        have : r = -1 ∨ r = 0 := by omega
        rcases this with h | h
        · subst h
          have : C' = 9 := by linarith
          subst this
          exact Or.inl (by simpa using rep_neg hrep')
        · subst h; omega
      · -- A = 2
        have : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 := by omega
        rcases this with h | h | h | h <;> subst h <;> omega
      · -- A = 3
        have : r = -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with h | h | h | h | h | h <;> subst h
        · omega
        · omega
        · have : C' = 3 := by linarith
          subst this
          exact Or.inr (by simpa using rep_neg hrep')
        · omega
        · have : C' = 3 := by linarith
          subst this
          exact Or.inr hrep'
        · omega
    · -- swap and recurse on the smaller first coefficient
      push Not at hAC
      exact ih C'.toNat (by omega) C' (-r) A a rfl hC'pos (by linear_combination hdisc')
        (rep_swap hrep')

lemma principal_mod5 (x y : ℤ) : ((x ^ 2 + x * y + 9 * y ^ 2 : ℤ) : ZMod 5) ≠ 2 ∧
    ((x ^ 2 + x * y + 9 * y ^ 2 : ℤ) : ZMod 5) ≠ 3 := by
  push_cast
  generalize (x : ZMod 5) = u
  generalize (y : ZMod 5) = v
  revert u v
  decide

end OMA.P_oeis_a283269_R2_H1

open OMA.P_oeis_a283269_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a283269_R2.H1 := by
  intro a ha h5 ⟨b, hb⟩
  -- make b odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, Odd b ∧ (a : ℤ) ∣ b ^ 2 + 35 := by
    rcases Int.even_or_odd b with he | ho
    · refine ⟨b + a, ?_, ?_⟩
      · exact he.add_odd (by exact_mod_cast ha)
      · have : (b + a) ^ 2 + 35 = (b ^ 2 + 35) + a * (2 * b + a) := by ring
        rw [this]
        exact dvd_add hb (dvd_mul_right _ _)
    · exact ⟨b, ho, hb⟩
  have h4 : (4 : ℤ) ∣ b ^ 2 + 35 := by
    obtain ⟨m, rfl⟩ := hbodd
    exact ⟨m ^ 2 + m + 9, by ring⟩
  have hcop : IsCoprime (4 : ℤ) (a : ℤ) := by
    obtain ⟨m, hm⟩ := ha
    refine ⟨-((m : ℤ) ^ 2 + m), (a : ℤ), ?_⟩
    rw [hm]
    push_cast
    ring
  obtain ⟨c, hc⟩ := hcop.mul_dvd h4 hb
  have hapos : (0 : ℤ) < a := by exact_mod_cast ha.pos
  have hrep : Rep (a : ℤ) b c (a : ℤ) := ⟨1, 0, by ring⟩
  rcases reduce (a : ℤ).toNat (a : ℤ) b c (a : ℤ) rfl hapos (by linarith) hrep with h | h
  · exfalso
    obtain ⟨x, y, hxy⟩ := h
    have := principal_mod5 x y
    have e : ((a : ℤ) : ZMod 5) = ((x ^ 2 + x * y + 9 * y ^ 2 : ℤ) : ZMod 5) := by
      rw [hxy]; push_cast; ring
    rcases h5 with h | h
    · apply this.1
      rw [← e]
      have : ((a : ℤ) : ZMod 5) = ((a % 5 : ℕ) : ZMod 5) := by
        push_cast; rw [ZMod.natCast_mod]
      rw [this, h]; rfl
    · apply this.2
      rw [← e]
      have : ((a : ℤ) : ZMod 5) = ((a % 5 : ℕ) : ZMod 5) := by
        push_cast; rw [ZMod.natCast_mod]
      rw [this, h]; rfl
  · obtain ⟨x, y, hxy⟩ := h
    exact ⟨x, y, by rw [hxy]; ring⟩
