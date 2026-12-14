import OMAStatements.S_mo_261893
import Mathlib.Data.Nat.Choose.Sum

-- Problem: Truncated matrix exponential on strictly upper-triangular matrices (MathOverflow 261893)
-- Upstream: statements/mo-261893.lean (declaration OMA.S_mo_261893.main)
-- Credit: @yhay81

namespace OMA.P_mo_261893

open Matrix OMA.S_mo_261893

private lemma pow_entry_zero {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : ∀ i j : Fin n, j ≤ i → A i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), (j : ℕ) < (i : ℕ) + k → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp [Matrix.one_apply, hne]
  | succ m ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : (r : ℕ) < (i : ℕ) + m
    · rw [ih i r hr, zero_mul]
    · have hle : j ≤ r := by
        change (j : ℕ) ≤ (r : ℕ)
        omega
      rw [hA r j hle, mul_zero]

private lemma mul_pow_eq_zero {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : ∀ i j : Fin n, j ≤ i → A i j = 0)
    (hB : ∀ i j : Fin n, j ≤ i → B i j = 0)
    {p q : ℕ} (hpq : n ≤ p + q) : A ^ p * B ^ q = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : (r : ℕ) < (i : ℕ) + p
  · rw [pow_entry_zero hA p i r hr, zero_mul]
  · have hlt : (j : ℕ) < (r : ℕ) + q := by omega
    rw [pow_entry_zero hB q r j hlt, mul_zero]

end OMA.P_mo_261893

open Matrix OMA.S_mo_261893 OMA.P_mo_261893 in
theorem OMA.solution : type_of% @OMA.S_mo_261893.main := by
  intro K _ _ n A B hA
  have hnil : A ^ n = 0 := by
    ext i j
    exact pow_entry_zero hA n i j (by omega)
  have hbelow : ∀ i j : Fin n, j < i → expN n A i j = 0 := by
    intro i j hij
    simp only [expN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pow_entry_zero hA k i j (by omega), mul_zero]
  have hdiag : ∀ i : Fin n, expN n A i i = 1 := by
    intro i
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact i.elim0
    simp only [expN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [pow_entry_zero hA k i i (by omega), mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.2 hn) h0
  have hdet : (expN n A).det = 1 := by
    have hut : (expN n A).BlockTriangular id := fun i j hij => hbelow i j hij
    rw [Matrix.det_of_isUpperTriangular hut]
    simp [hdiag]
  refine ⟨hnil, hbelow, hdiag, hdet, fun hB hcomm => ?_⟩
  have hcomm' : Commute A B := hcomm
  have hfact_ne : ∀ k : ℕ, (k.factorial : K) ≠ 0 := fun k =>
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hlhs : expN n (A + B) =
      ∑ k ∈ Finset.range n, ∑ p ∈ Finset.range (k + 1),
        (((p.factorial : K)⁻¹ * ((k - p).factorial : K)⁻¹) • (A ^ p * B ^ (k - p))) := by
    unfold expN
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomm'.add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpk : p ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K, smul_smul]
    congr 1
    have hch : (k.choose p : K) * (p.factorial : K) * ((k - p).factorial : K) = (k.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpk
    have hfp := hfact_ne p
    have hfk := hfact_ne k
    have hfkp := hfact_ne (k - p)
    field_simp [hfp, hfk, hfkp]
    rw [← hch]
  have hrhs : expN n A * expN n B =
      ∑ p ∈ Finset.range n, ∑ q ∈ Finset.range n,
        (((p.factorial : K)⁻¹ * (q.factorial : K)⁻¹) • (A ^ p * B ^ q)) := by
    unfold expN
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hlhs, hrhs]
  have htrunc : ∀ p ∈ Finset.range n,
      (∑ q ∈ Finset.range n,
        (((p.factorial : K)⁻¹ * (q.factorial : K)⁻¹) • (A ^ p * B ^ q))) =
      ∑ q ∈ Finset.range (n - p),
        (((p.factorial : K)⁻¹ * (q.factorial : K)⁻¹) • (A ^ p * B ^ q)) := by
    intro p hp
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le n p)) fun q hqn hqnp => ?_
    have hpq : n ≤ p + q := by
      rw [Finset.mem_range] at hp hqn hqnp
      omega
    rw [mul_pow_eq_zero hA hB hpq, smul_zero]
  rw [Finset.sum_congr rfl htrunc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x : (k : ℕ) × ℕ => (⟨x.2, x.1 - x.2⟩ : (p : ℕ) × ℕ))
    (fun y : (p : ℕ) × ℕ => (⟨y.1 + y.2, y.1⟩ : (k : ℕ) × ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, p⟩ hkp
    simp only [Finset.mem_sigma, Finset.mem_range] at hkp ⊢
    omega
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_sigma, Finset.mem_range] at hpq ⊢
    omega
  · rintro ⟨k, p⟩ hkp
    simp only [Finset.mem_sigma, Finset.mem_range] at hkp
    exact Sigma.ext (by dsimp; omega) (by dsimp; exact heq_of_eq rfl)
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_sigma, Finset.mem_range] at hpq
    exact Sigma.ext rfl (by dsimp; exact heq_of_eq (by omega))
  · rintro ⟨k, p⟩ _
    rfl
