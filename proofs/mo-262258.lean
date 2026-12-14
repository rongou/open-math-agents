import OMAStatements.S_mo_262258
import Mathlib

universe u

namespace OMA.W262

open MeasureTheory ProbabilityTheory

lemma symsum {α : Type*} [Fintype α] [LinearOrder α] (g : α × α → ℝ)
    (hg : ∀ p, g p.swap = g p) :
    ∑ p, g p = ∑ p ∈ (Finset.univ : Finset (α × α)).filter (fun p => p.1 ≤ p.2),
      (if p.1 = p.2 then (1:ℝ) else 2) * g p := by
  have h1 : ∑ p, g p = ∑ p, (if p.1 ≤ p.2 then g p else 0)
      + ∑ p, (if p.2 < p.1 then g p else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : p.1 ≤ p.2
    · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  have h2 : ∑ p : α × α, (if p.2 < p.1 then g p else 0)
      = ∑ p : α × α, (if p.1 < p.2 then g p else 0) := by
    apply Fintype.sum_equiv (Equiv.prodComm α α)
    intro p
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hg]
    by_cases h : p.2 < p.1
    · simp [h]
    · simp [h]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : p.1 ≤ p.2
  · rw [if_pos h, if_pos h]
    by_cases he : p.1 = p.2
    · rw [if_neg (by rw [he]; exact lt_irrefl _), if_pos he]; ring
    · rw [if_pos (lt_of_le_of_ne h he), if_neg he]; ring
  · rw [if_neg h, if_neg h, if_neg (fun h' => h h'.le)]; ring

theorem aux : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (x : Fin n → Fin n → Ω → ℂ),
      (∀ i j ω, x j i ω = star (x i j ω)) →
      (∀ k : ℕ, Even k → (∀ w : Fin k → Fin n, MemLp (OMA.S_mo_262258.walk x w) 2 μ) →
        variance (fun ω => ∑ w : Fin k → Fin n, OMA.S_mo_262258.walk x w ω) μ =
          ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n,
            covariance (OMA.S_mo_262258.walk x a) (OMA.S_mo_262258.walk x b) μ) ∧
      ((∀ p : Fin n × Fin n, MemLp (OMA.S_mo_262258.square x p) 2 μ) →
        (∀ p q : Fin n × Fin n, p.1 ≤ p.2 → q.1 ≤ q.2 → p ≠ q →
          IndepFun (OMA.S_mo_262258.square x p) (OMA.S_mo_262258.square x q) μ) →
        variance (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) μ =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
            (if p.1 = p.2 then 1 else 4) * variance (OMA.S_mo_262258.square x p) μ) := by
  intro Ω _ μ _ n x hsymm
  refine ⟨fun k _ hw => variance_fun_sum hw, ?_⟩
  intro hL2 hind
  set U := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)
  let c : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 1 else 2
  let Z : Fin n × Fin n → Ω → ℝ := fun p ω => c p * OMA.S_mo_262258.square x p ω
  have hre : ∀ i j ω, (x i j ω * x j i ω).re = Complex.normSq (x i j ω) := by
    intro i j ω
    rw [hsymm i j ω, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hfun : (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) = ∑ p ∈ U, Z p := by
    funext ω
    rw [Finset.sum_apply]
    simp only [hre]
    rw [← Fintype.sum_prod_type' (f := fun i j => Complex.normSq (x i j ω))]
    apply symsum (fun p => Complex.normSq (x p.1 p.2 ω))
    intro p
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hsymm, Complex.star_def, Complex.normSq_conj]
  have hvar : variance (∑ p ∈ U, Z p) μ = ∑ p ∈ U, variance (Z p) μ := by
    refine IndepFun.variance_sum (fun p _ => (hL2 p).const_mul _) ?_
    intro p hp q hq hpq
    simp only [U, Finset.coe_filter, Finset.mem_univ, true_and] at hp hq
    have hi := hind p q hp hq hpq
    exact hi.comp (φ := fun t : ℝ => c p * t) (ψ := fun t : ℝ => c q * t)
      (by fun_prop) (by fun_prop)
  rw [hfun, hvar]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have : variance (Z p) μ = c p ^ 2 * variance (OMA.S_mo_262258.square x p) μ :=
    variance_const_mul _ _ μ
  rw [this]
  simp only [c]
  split_ifs <;> norm_num

end OMA.W262

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := OMA.W262.aux
