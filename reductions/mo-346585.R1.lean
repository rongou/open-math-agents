import OMAStatements.S_mo_346585

namespace OMA.R_mo_346585_R1

open OMA.S_mo_346585

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (if Even n then 1 / 2 else 1 / 2 - 1 / (2 * (n : ℝ) ^ 2)) ∈ {t : ℝ | ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ t = H (A x) (A y) - A (fun i => H (x i) (y i))}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m ∈ {t : ℝ | ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ t = H (A x) (A y) - A (fun i => H (x i) (y i))}, m ≤ (if Even n then 1 / 2 else 1 / 2 - 1 / (2 * (n : ℝ) ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_346585.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_mo_346585_R1
