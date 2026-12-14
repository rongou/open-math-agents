import OMAReductions.R_oeis_a088072_R1

/-!
# Finiteness of the upper-square branch

Credit: @pRizz

For f(X) = X^2-2 over the integers, Bérczes, Evertse and Győry,
"Effective results for hyper- and superelliptic equations over number
fields" (arXiv:1301.7168), Theorem 2.3 bounds the variable exponent,
and Theorem 2.1 bounds the coordinates at every fixed exponent at least
three. Finiteness does not require classifying the solutions.
-/

namespace OMA.R_oeis_a088072_R1_H3_R1

/-- The Schinzel–Tijdeman bound specialized to X^2-2. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ a b e : ℕ, 1 < a → 3 ≤ e → a^e+2=b^2 → e ≤ E

/-- The coordinate bound for the fixed-exponent superelliptic equation. -/
def H2 : Prop :=
  ∀ e : ℕ, 3 ≤ e → ∃ B : ℕ, ∀ a b : ℕ, 1 < a → a^e+2=b^2 → b ≤ B

/-- These two bounds give finiteness even without the prime-power restrictions. -/
theorem finite_upper_square (h₁ : H1) (h₂ : H2) :
    Set.Finite {n : ℕ | ∃ a b e : ℕ, 1 < a ∧ 3 ≤ e ∧
      n-1=a^e ∧ n+1=b^2} := by
  classical
  obtain ⟨E,hE⟩ := h₁
  have bound (e : ℕ) : ∃ B : ℕ, 3 ≤ e →
      ∀ a b : ℕ, 1 < a → a^e+2=b^2 → b ≤ B := by
    by_cases he : 3 ≤ e
    · obtain ⟨B,hB⟩ := h₂ e he
      exact ⟨B,fun _ => hB⟩
    · exact ⟨0,fun hh => (he hh).elim⟩
  choose C hC using bound
  let M := (Finset.range (E+1)).sup C
  refine (Set.finite_Iic (M^2)).subset ?_
  rintro n ⟨a,b,e,ha,he,hlo,hhi⟩
  have hpos : 0 < a^e := pow_pos (by omega) _
  have heq : a^e+2=b^2 := by omega
  have hbe : b ≤ C e := hC e he a b ha heq
  have hem : e ∈ Finset.range (E+1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hE a b e ha he heq))
  have hBM : b ≤ M := hbe.trans (Finset.le_sup hem)
  have hpow : b^2 ≤ M^2 := Nat.pow_le_pow_left hBM _
  change n ≤ M^2
  omega

theorem main : H1 → H2 → OMA.R_oeis_a088072_R1.H3 := by
  intro h₁ h₂
  refine (finite_upper_square h₁ h₂).subset ?_
  rintro n ⟨a,b,e,ha,_,_,_,_,he,hlo,hhi⟩
  exact ⟨a,b,e,ha,by omega,hlo,hhi⟩

end OMA.R_oeis_a088072_R1_H3_R1
