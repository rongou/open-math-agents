import OMAStatements.S_mo_250205
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_250205_pf

open MvPolynomial

abbrev A := MvPolynomial (ℕ →₀ ℕ) ℚ

noncomputable def D (i : ℕ) : Derivation ℚ A A :=
  MvPolynomial.mkDerivation ℚ (fun α => X (α + Finsupp.single i 1))

lemma D_X (i : ℕ) (α : ℕ →₀ ℕ) : D i (X α) = X (α + Finsupp.single i 1) :=
  MvPolynomial.mkDerivation_X _ _ _

lemma D_C (i : ℕ) (r : ℚ) : D i (C r) = 0 := MvPolynomial.derivation_C _ _

lemma comm (i j : ℕ) (p : A) : D i (D j p) = D j (D i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p α hp =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, D_X, hp]
    rw [show α + Finsupp.single j 1 + Finsupp.single i 1
        = α + Finsupp.single i 1 + Finsupp.single j 1 by abel]
    ring

open Classical in
noncomputable def φ (n : ℕ) : A →ₐ[ℚ] A :=
  MvPolynomial.aeval (fun α => if ∃ j < n, α j ≠ 0 then 0 else X α)

open Classical in
lemma φ_X (n : ℕ) (α : ℕ →₀ ℕ) : φ n (X α) = if ∃ j < n, α j ≠ 0 then 0 else X α := by
  simp [φ]

lemma φφ (n : ℕ) (p : A) : φ n (φ n p) = φ n p := by
  have : (φ n).comp (φ n) = φ n := by
    apply MvPolynomial.algHom_ext
    intro α
    simp only [AlgHom.comp_apply, φ_X]
    split_ifs with h <;> simp [φ_X, h]
  exact congrArg (fun f : A →ₐ[ℚ] A => f p) this

lemma φsucc (n : ℕ) (p : A) : φ (n + 1) (φ n p) = φ (n + 1) p := by
  have : (φ (n + 1)).comp (φ n) = φ (n + 1) := by
    apply MvPolynomial.algHom_ext
    intro α
    simp only [AlgHom.comp_apply, φ_X]
    by_cases h : ∃ j < n, α j ≠ 0
    · have h' : ∃ j < n + 1, α j ≠ 0 := by
        obtain ⟨j, hj, hj'⟩ := h; exact ⟨j, by omega, hj'⟩
      rw [if_pos h, map_zero, if_pos h']
    · simp [h, φ_X]
  exact congrArg (fun f : A →ₐ[ℚ] A => f p) this

lemma key (n i : ℕ) (p : A) : φ n (D i (φ n p)) = φ n (D i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p α hp =>
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, φφ]
    rw [hp]
    congr 2
    rw [φ_X]
    by_cases h : ∃ j < n, α j ≠ 0
    · have h' : ∃ j < n, ((α + Finsupp.single i 1 : ℕ →₀ ℕ) j) ≠ 0 := by
        obtain ⟨j, hj, hj'⟩ := h; exact ⟨j, hj, by simp; omega⟩
      rw [if_pos h, map_zero, map_zero, D_X, φ_X, if_pos h']
    · rw [if_neg h]

noncomputable def I (n : ℕ) : Ideal A := RingHom.ker (φ n)

lemma mono (n : ℕ) : I n < I (n + 1) := by
  rw [lt_iff_le_and_ne]
  constructor
  · intro p hp
    simp only [I, RingHom.mem_ker] at hp ⊢
    rw [← φsucc, show φ n p = 0 from hp, map_zero]
  · intro h
    have h1 : (X (Finsupp.single n 1) : A) ∈ I (n + 1) := by
      simp only [I, RingHom.mem_ker]
      rw [φ_X, if_pos ⟨n, by omega, by simp⟩]
    rw [← h] at h1
    simp only [I, RingHom.mem_ker] at h1
    rw [φ_X, if_neg] at h1
    · exact MvPolynomial.X_ne_zero _ h1
    · rintro ⟨j, hj, hj'⟩
      rw [Finsupp.single_apply, if_neg (by omega)] at hj'
      exact hj' rfl

theorem res :
    let J := ℕ →₀ ℕ
    let A := MvPolynomial J ℚ
    ∃ D : ℕ → Derivation ℚ A A,
      (∀ i j p, D i (D j p) = D j (D i p)) ∧
      (∀ i α, D i (MvPolynomial.X α) = MvPolynomial.X (α + Finsupp.single i 1)) ∧
      ∃ I : ℕ → Ideal A,
        StrictMono I ∧ (∀ n, (I n).IsPrime) ∧
        (∀ n i p, p ∈ I n → D i p ∈ I n) := by
  refine ⟨D, comm, D_X, I, strictMono_nat_of_lt_succ mono, fun n => RingHom.ker_isPrime _, ?_⟩
  intro n i p hp
  simp only [I, RingHom.mem_ker] at hp ⊢
  rw [← key, hp, map_zero, map_zero]

end OMA.S_mo_250205_pf

theorem OMA.solution : type_of% @OMA.S_mo_250205.main := OMA.S_mo_250205_pf.res
