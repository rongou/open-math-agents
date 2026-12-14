import OMAStatements.S_mo_315712
import Mathlib

open MvPowerSeries Finsupp

namespace OMA.P315712

noncomputable def mo (a b : Fin 5) : Fin 5 →₀ ℕ := single a 1 + single b 1

lemma xx (a b : Fin 5) : (X a * X b : MvPowerSeries (Fin 5) ℂ) = monomial (mo a b) 1 := by
  rw [X_def, X_def, monomial_mul_monomial, one_mul]; rfl

lemma mo_eq_iff (a b c d : Fin 5) : mo a b = mo c d ↔ ∀ i : Fin 5,
    ((if a = i then 1 else 0) + (if b = i then 1 else 0) : ℕ) =
      (if c = i then 1 else 0) + (if d = i then 1 else 0) := by
  rw [Finsupp.ext_iff]
  simp only [mo, Finsupp.add_apply, Finsupp.single_apply]

lemma cm (a b c d : Fin 5) : coeff (mo a b) (monomial (mo c d) (1 : ℂ)) =
    if (∀ i : Fin 5, ((if a = i then 1 else 0) + (if b = i then 1 else 0) : ℕ) =
      (if c = i then 1 else 0) + (if d = i then 1 else 0)) then 1 else 0 := by
  classical
  rw [coeff_monomial]
  exact if_congr (mo_eq_iff a b c d) rfl rfl

def Low (f : MvPowerSeries (Fin 5) ℂ) : Prop :=
  ∀ n : Fin 5 →₀ ℕ, n.degree ≤ 1 → coeff n f = 0

lemma low_mul (a f : MvPowerSeries (Fin 5) ℂ) (hf : Low f) : Low (a * f) := by
  classical
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : p.2.degree ≤ 1 := by
    have := congrArg degree hp; rw [map_add] at this; omega
  rw [hf _ this, mul_zero]

lemma mul_deg2 (a f : MvPowerSeries (Fin 5) ℂ) (hf : Low f) (n : Fin 5 →₀ ℕ)
    (hn : n.degree = 2) : coeff n (a * f) = constantCoeff a * coeff n f := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · simp
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : p.1 ≠ 0 := by
      intro h; apply hne
      exact Prod.ext h (by rw [h, zero_add] at hp; exact hp)
    have : p.2.degree ≤ 1 := by
      have := congrArg degree hp; rw [map_add] at this
      have : p.1.degree ≠ 0 := by rwa [Ne, degree_eq_zero_iff]
      omega
    rw [hf _ this, mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) h

lemma low_mo (a b : Fin 5) : Low (monomial (mo a b) (1 : ℂ)) := by
  classical
  intro n hn
  rw [coeff_monomial, if_neg]
  rintro rfl
  simp [mo] at hn

lemma low_sub (f g : MvPowerSeries (Fin 5) ℂ) (hf : Low f) (hg : Low g) : Low (f - g) := by
  intro n hn; rw [map_sub, hf n hn, hg n hn, sub_zero]

lemma q_eq : OMA.S_mo_315712.q = (![monomial (mo 0 2) 1 - monomial (mo 1 1) 1,
    monomial (mo 0 3) 1 - monomial (mo 1 2) 1, monomial (mo 0 4) 1 - monomial (mo 1 3) 1,
    monomial (mo 1 3) 1 - monomial (mo 2 2) 1, monomial (mo 1 4) 1 - monomial (mo 2 3) 1,
    monomial (mo 2 4) 1 - monomial (mo 3 3) 1] : Fin 6 → MvPowerSeries (Fin 5) ℂ) := by
  unfold OMA.S_mo_315712.q OMA.S_mo_315712.z
  simp only [pow_two, xx]

lemma low_q (j : Fin 6) : Low (OMA.S_mo_315712.q j) := by
  rw [q_eq]
  fin_cases j <;> exact low_sub _ _ (low_mo _ _) (low_mo _ _)

end OMA.P315712

open OMA.P315712 in
theorem OMA.solution : type_of% @OMA.S_mo_315712.main := by
  classical
  rintro ⟨g, hg⟩
  have hlow : ∀ f ∈ Ideal.span (Set.range OMA.S_mo_315712.q), Low f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact low_q j
    | zero => intro n _; simp
    | add x y _ _ hx hy => intro n hn; rw [map_add, hx n hn, hy n hn, add_zero]
    | smul a x _ hx => exact low_mul a x hx
  have hgl : ∀ i, Low (g i) := fun i => hlow _ (hg ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hc : ∀ j, ∃ c : Fin 5 → MvPowerSeries (Fin 5) ℂ,
      ∑ i, c i * g i = OMA.S_mo_315712.q j := by
    intro j
    have : OMA.S_mo_315712.q j ∈ Ideal.span (Set.range g) := hg ▸ Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.mem_span_range_iff_exists_fun.mp this
  choose c hc using hc
  let M : Fin 6 → (Fin 5 →₀ ℕ) := ![mo 0 2, mo 0 3, mo 0 4, mo 2 2, mo 1 4, mo 2 4]
  have hM : ∀ k, (M k).degree = 2 := by
    intro k; fin_cases k <;> simp [M, mo]
  let A : Matrix (Fin 6) (Fin 5) ℂ := fun j i => constantCoeff (c j i)
  let W : Matrix (Fin 5) (Fin 6) ℂ := fun i k => coeff (M k) (g i)
  have hD : A * W = Matrix.diagonal ![1, 1, 1, -1, 1, 1] := by
    ext j k
    have : (A * W) j k = coeff (M k) (OMA.S_mo_315712.q j) := by
      rw [← hc j, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_deg2 _ _ (hgl i) _ (hM k)]
    rw [this, q_eq]
    fin_cases j <;> fin_cases k <;> simp [M, Matrix.diagonal] <;> (repeat rw [cm]) <;> simp +decide
  have h1 : (A * W).rank = 6 := by
    rw [hD, Matrix.rank_of_isUnit _ ?_]
    · simp
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_six]
      change IsUnit ((1 : ℂ) * 1 * 1 * (-1) * 1 * 1)
      norm_num
  have h2 := (Matrix.rank_mul_le_left A W).trans (Matrix.rank_le_width A)
  omega
