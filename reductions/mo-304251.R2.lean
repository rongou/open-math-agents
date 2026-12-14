import OMAStatements.S_mo_304251

/-!
Reduction of mo-304251 (nonvanishing of the Racah sums / 6j-symbols {k k k; m/2 m/2 m/2}).
Credit: @bigdegenenergy.

H1 (provable special case): k = 2. Then the sum equals
  (-1)^m [C(m+3,7) - 8 C(m+4,7) + C(m+5,7)], a degree-5 polynomial in m,
which vanishes at m = 3 and at no other integer m ≥ 2.
H2 (open remainder): for every k ≥ 3 and m ≥ k the sum is nonzero.
Combination: for k = 2 use H1; for k ≥ 3 the sum is nonzero by H2, and k = 2 fails,
so both sides of the iff are false.
-/

namespace OMA.R_mo_304251_R2

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (OMA.S_mo_304251.racahSum 2 m = 0 ↔ m = 3)

def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ k → k ≤ m → OMA.S_mo_304251.racahSum k m ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_304251.main := by
  intro h1 h2 k m hk hkm
  rcases Nat.lt_or_ge k 3 with hlt | hge
  · have hk2 : k = 2 := by omega
    subst hk2
    rw [h1 m hkm]
    simp
  · constructor
    · intro h
      exact absurd h (h2 k m hge hkm)
    · rintro ⟨rfl, _⟩
      omega

end OMA.R_mo_304251_R2
