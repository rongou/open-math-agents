import OMAReductions.R_mo_491762_R2

/-!
Reduction `mo-491762.R2.H4.R1` splitting `OMA.R_mo_491762_R2.H4`
(the finite reverse band `2 ≤ e ≤ 239`, `e < 2 * T`, `e * (4 * T - e) < 480 * T`)
into three balanced leaves:
- `H1`: `2 ≤ e ≤ 105` (reverse Newton interpolation)
- `H2`: `106 ≤ e ≤ 130` (reverse Newton interpolation)
- `H3`: `131 ≤ e ≤ 239` (direct reverse row streaming, `66 ≤ T ≤ 390`)
-/

namespace OMA.R_mo_491762_R2_H4_R1

open OMA.S_mo_491762

def H1 : Prop :=
  ∀ T e : ℕ, 0 < T → 2 ≤ e → e ≤ 105 → e < 2 * T →
    e * (4 * T - e) < 480 * T →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff (4 * T - e)

def H2 : Prop :=
  ∀ T e : ℕ, 0 < T → 106 ≤ e → e ≤ 130 → e < 2 * T →
    e * (4 * T - e) < 480 * T →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff (4 * T - e)

def H3 : Prop :=
  ∀ T e : ℕ, 0 < T → 131 ≤ e → e ≤ 239 → e < 2 * T →
    e * (4 * T - e) < 480 * T →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff (4 * T - e)

theorem main : H1 → H2 → H3 → OMA.R_mo_491762_R2.H4 := by
  intro h1 h2 h3 T e hT he2 he239 helt hcap
  by_cases he105 : e ≤ 105
  · exact h1 T e hT he2 he105 helt hcap
  by_cases he130 : e ≤ 130
  · exact h2 T e hT (by omega) he130 helt hcap
  · exact h3 T e hT (by omega) he239 helt hcap

end OMA.R_mo_491762_R2_H4_R1
