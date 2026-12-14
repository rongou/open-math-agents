import OMAStatements.S_oeis_a200918

-- With m = 1006003^2 and N = (3^1006003 - 3)/m we have m * N = 3^1006003 - 3, so
-- q^k ∣ N iff m * q^k ∣ 3^1006003 - 3. For each prime q ≤ 757 the kernel checks (GMP
-- arithmetic) that m * q^v(q) divides 3^1006003 - 3 and m * q^(v(q)+1) does not.

namespace OMA.Proof_oeis_a200918

/-- The exponent of `q` in `N`. -/
def vq (q : ℕ) : ℕ :=
  if q = 2 then 3 else if q ∈ ({3, 7, 13, 19, 37, 757} : Finset ℕ) then 1 else 0

lemma hm : 1006003 ^ 2 ∣ 3 ^ 1006003 - 3 :=
  Nat.dvd_of_mod_eq_zero (by decide +kernel)

set_option maxRecDepth 100000 in
lemma table : ∀ q < 758, Nat.Prime q →
    (3 ^ 1006003 - 3) % (1006003 ^ 2 * q ^ vq q) = 0 ∧
    (3 ^ 1006003 - 3) % (1006003 ^ 2 * q ^ (vq q + 1)) ≠ 0 := by
  decide +kernel

lemma key (k : ℕ) : k ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 ↔
    1006003 ^ 2 * k ∣ 3 ^ 1006003 - 3 := by
  have h := Nat.div_mul_cancel hm
  constructor
  · intro hk
    rw [← h, mul_comm _ (1006003 ^ 2)]
    exact Nat.mul_dvd_mul_left _ hk
  · intro hk
    rw [← h, mul_comm _ (1006003 ^ 2)] at hk
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 1006003 ^ 2)).mp hk

theorem main_proof :
    1006003 ^ 2 ∣ 3 ^ 1006003 - 3 ∧
    ∀ q : ℕ, q.Prime → q ≤ 757 → ∀ e : ℕ,
      q ^ e ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 ↔
        e ≤ (if q = 2 then 3 else if q ∈ ({3, 7, 13, 19, 37, 757} : Finset ℕ) then 1 else 0) := by
  refine ⟨hm, fun q hq hq7 e => ?_⟩
  change _ ↔ e ≤ vq q
  obtain ⟨h1, h2⟩ := table q (by omega) hq
  have hv : q ^ vq q ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 :=
    (key _).mpr (Nat.dvd_of_mod_eq_zero h1)
  have hv1 : ¬ q ^ (vq q + 1) ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 := by
    rw [key]
    intro h
    exact h2 (Nat.mod_eq_zero_of_dvd h)
  constructor
  · intro he
    by_contra hlt
    exact hv1 (dvd_trans (Nat.pow_dvd_pow q (by omega)) he)
  · intro he
    exact dvd_trans (Nat.pow_dvd_pow q he) hv

end OMA.Proof_oeis_a200918

theorem OMA.solution : type_of% @OMA.S_oeis_a200918.main := OMA.Proof_oeis_a200918.main_proof
