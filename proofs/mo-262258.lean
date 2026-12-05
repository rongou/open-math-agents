import OMAStatements.S_mo_262258
import Mathlib

open MeasureTheory ProbabilityTheory

lemma OMA.S_mo_262258.aux {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f j i = f i j) :
    ∑ i, ∑ j, f i j =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        (if p.1 = p.2 then (1 : ℝ) else 2) * f p.1 p.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h1 : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) +
      (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h
      simp
    · simp [h, h.ne', not_lt.2 h.le, hf]
  have h2 : ∀ i j, (if i ≤ j then (if i = j then (1 : ℝ) else 2) * f i j else 0) =
      2 * (if i < j then f i j else 0) + (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.le, h.ne]
    · subst h
      simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne']
  have h3 : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) :=
    Finset.sum_comm
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f j i else 0) +
          (if i = j then f i j else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))
    _ = ∑ i, ∑ j, (2 * (if i < j then f i j else 0) + (if i = j then f i j else 0)) := by
        simp only [Finset.sum_add_distrib, h3, ← Finset.mul_sum]
        ring
    _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => (h2 i j).symm))

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hH
  refine ⟨fun k _ hw => variance_fun_sum hw, fun hL hI => ?_⟩
  have hfun : (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        (fun ω => (if p.1 = p.2 then (1 : ℝ) else 2) * OMA.S_mo_262258.square x p ω) := by
    funext ω
    rw [Finset.sum_apply]
    have h := OMA.S_mo_262258.aux (fun i j => Complex.normSq (x i j ω)) (fun i j => by
      show Complex.normSq (x j i ω) = Complex.normSq (x i j ω)
      rw [hH i j ω, Complex.star_def, Complex.normSq_conj])
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    show (x i j ω * x j i ω).re = Complex.normSq (x i j ω)
    rw [hH i j ω, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hfun, IndepFun.variance_sum]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [variance_const_mul]
    split_ifs <;> norm_num
  · intro p _
    exact (hL p).const_mul _
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    exact (hI p q hp' hq' hpq).comp (measurable_id.const_mul _) (measurable_id.const_mul _)
