import OMAStatements.S_oeis_a397621
import Mathlib.Algebra.CharP.Lemmas

open Polynomial OMA.S_oeis_a397621

private noncomputable abbrev Base : (ZMod 2)[X] := 1 + X

private theorem base_degree (m : ℕ) : (Base ^ m).natDegree ≤ m := by
  have h : Base.natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  simpa using natDegree_pow_le_of_le m h

private theorem base_constant (m : ℕ) : (Base ^ m).coeff 0 = 1 := by
  change constantCoeff (Base ^ m) = 1
  rw [map_pow]
  simp [Base]

private theorem base_binary_power (k : ℕ) : Base ^ (2 ^ k) = 1 + X ^ (2 ^ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [one_pow] using add_pow_char_pow (1 : (ZMod 2)[X]) X 2 k

theorem OMA.solution : type_of% @OMA.S_oeis_a397621.main := by
  intro n hn
  let M := 2 ^ n.log2
  have hM : M ≤ n := Nat.log2_self_le hn.ne'
  have hdouble : 2 ^ (n.log2 + 1) = 2 * M := pow_succ' 2 _
  have hupper : n < 2 * M := hdouble ▸ Nat.lt_log2_self
  rw [hdouble]
  refine ⟨?_, ?_⟩
  · refine ⟨Base ^ (2 * M - n), base_constant _, base_degree _, fun j hlo hhi => ?_⟩
    change (Base ^ (2 * M - n) * Base ^ n).coeff j = 0
    rw [← pow_add, Nat.sub_add_cancel hupper.le, ← hdouble, base_binary_power, hdouble]
    simp [coeff_one, coeff_X_pow, show j ≠ 0 by omega, show j ≠ 2 * M by omega]
  · rintro L ⟨Q, hQ, hdegree, hrec⟩
    by_contra! hsmall
    let F := Q * Base ^ (n - M)
    have hFdeg : F.natDegree < M := by
      have h := natDegree_mul_le.trans (Nat.add_le_add hdegree (base_degree (n - M)))
      change (Q * Base ^ (n - M)).natDegree < M
      omega
    have hF₀ : F.coeff 0 = 1 := by simp [F, hQ, base_constant]
    have hprod : Q * Base ^ n = F + X ^ M * F := by
      conv_lhs => rw [← Nat.add_sub_of_le hM, pow_add, base_binary_power n.log2]
      change Q * ((1 + X ^ M) * Base ^ (n - M)) = _
      dsimp [F]
      ring
    have hzero := hrec M (by omega) hM
    change (Q * Base ^ n).coeff M = 0 at hzero
    rw [hprod, coeff_add, coeff_eq_zero_of_natDegree_lt hFdeg] at hzero
    simp [coeff_X_pow_mul', hF₀] at hzero
