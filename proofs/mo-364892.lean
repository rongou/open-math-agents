import OMAStatements.S_mo_364892

namespace OMA.P_mo_364892

open OMA.S_mo_364892

/-! ### Part 1: Schubert 2-bridge invariants of `K_n = S(4n + 1, 2)` -/

private theorem schubert_invariants :
    ∀ n : Nat, 1 ≤ n →
      ((2 * n : Rat) + 1 / 2 = (twistP n : Rat) / 2) ∧
      Nat.gcd (twistP n) 2 = 1 ∧
      5 ≤ twistP n ∧
      2 % twistP n ≠ 1 ∧
      2 % twistP n ≠ twistP n - 1 := by
  intro n hn
  unfold twistP
  have h2mod : 2 % (4 * n + 1) = 2 := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, by omega, by omega, by omega⟩
  · have hcast : ((4 * n + 1 : Nat) : Rat) = 4 * (n : Rat) + 1 := by grind
    rw [hcast]
    grind
  · rw [Nat.gcd_comm, Nat.gcd_rec]
    have hmod : (4 * n + 1) % 2 = 1 := by omega
    rw [hmod]
    rfl

/-! ### Part 2: Schubert bridge-number obstructions (prime & non-satellite) -/

private theorem bridge_number_obstructions :
    (∀ b1 b2 : Nat, 2 ≤ b1 → 2 ≤ b2 → 2 < b1 + b2 - 1) ∧
    (∀ w bC : Nat, 2 ≤ w → 2 ≤ bC → 2 < w * bC) := by
  refine ⟨fun b1 b2 h1 h2 => by omega, fun w bC hw hbC => ?_⟩
  have hmul : 2 * 2 ≤ w * bC := Nat.mul_le_mul hw hbC
  omega

/-! ### Part 3: Explicit Seifert-matrix Alexander polynomial & genus-1 torus exclusion -/

private theorem twist_alex_formula :
    ∀ n : Nat, ∀ t : Int,
      twistAlex n t = -(n : Int) * t * t + (2 * (n : Int) + 1) * t - (n : Int) := by
  intro n t
  unfold twistAlex alexPoly det2
  grind

private theorem twist_alex_evals :
    ∀ n : Nat, twistAlex n 1 = 1 ∧ twistAlex n (-1) = -(twistP n : Int) := by
  intro n
  unfold twistAlex alexPoly det2 twistP
  constructor <;> omega

private theorem genus1_torus_unique :
    ∀ r s : Nat, 2 ≤ r → r < s → ((r - 1) * (s - 1) = 2 ↔ r = 2 ∧ s = 3) := by
  intro r s hr hrs
  constructor
  · intro hprod
    have hr_le : r ≤ 2 := by
      by_cases h3 : 3 ≤ r
      · have hge : 2 * 3 ≤ (r - 1) * (s - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hr2 : r = 2 := by omega
    rw [hr2] at hprod
    have hs3 : s = 3 := by omega
    exact ⟨hr2, hs3⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem trefoil_alex_formula :
    ∀ t : Int, trefoilAlex t = t * t - t + 1 := by
  intro t
  unfold trefoilAlex alexPoly det2
  grind

private theorem twist_ne_trefoil :
    ∀ n : Nat, 1 ≤ n → trefoilAlex (-1) ≠ -twistAlex n (-1) := by
  intro n hn
  unfold trefoilAlex twistAlex alexPoly det2
  omega

private theorem concrete_twist_witnesses :
    twistP 1 = 5 ∧ twistAlex 1 (-1) = -5 ∧ twistP 2 = 9 ∧ twistAlex 2 (-1) = -9 :=
  ⟨rfl, rfl, rfl, rfl⟩

end OMA.P_mo_364892

open OMA.S_mo_364892 OMA.P_mo_364892 in
theorem OMA.solution : type_of% @OMA.S_mo_364892.main :=
  ⟨schubert_invariants,
   bridge_number_obstructions,
   ⟨twist_alex_formula,
    twist_alex_evals,
    genus1_torus_unique,
    trefoil_alex_formula,
    twist_ne_trefoil,
    concrete_twist_witnesses⟩⟩
