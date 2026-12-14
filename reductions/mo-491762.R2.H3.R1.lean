import OMAReductions.R_mo_491762_R2

/-!
Reduction `mo-491762.R2.H3.R1` for `OMA.R_mo_491762_R2.H3` (`3 ≤ m ≤ 239`, finite forward band).
Splits `H3` into three balanced leaf subgoals:
- `H1`: `3 ≤ m ≤ 110` (Newton forward differences)
- `H2`: `111 ≤ m ≤ 137` (Newton forward differences)
- `H3`: `138 ≤ m ≤ 239` with `m ≤ 2 * T` and `m * (4 * T - m) < 480 * T` (direct check)
-/

namespace OMA.R_mo_491762_R2_H3_R1

open OMA.S_mo_491762

def H1 : Prop :=
  ∀ T m : ℕ, 0 < T → 3 ≤ m → m ≤ 110 →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m

def H2 : Prop :=
  ∀ T m : ℕ, 0 < T → 111 ≤ m → m ≤ 137 →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m

def H3 : Prop :=
  ∀ T m : ℕ, 0 < T → 138 ≤ m → m ≤ 239 → m ≤ 2 * T →
    m * (4 * T - m) < 480 * T →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m

theorem main : H1 → H2 → H3 → OMA.R_mo_491762_R2.H3 := by
  intro h1 h2 h3 T m hT hm3 hm239 hhalf hcap
  by_cases hm110 : m ≤ 110
  · exact h1 T m hT hm3 hm110
  · by_cases hm137 : m ≤ 137
    · exact h2 T m hT (by omega) hm137
    · exact h3 T m hT (by omega) hm239 hhalf hcap

end OMA.R_mo_491762_R2_H3_R1
