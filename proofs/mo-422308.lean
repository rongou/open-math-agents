import OMAStatements.S_mo_422308
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_422308.Pf

theorem irr (d : ℝ) (hd : d ^ 2 = d + 1) (h1 : 1 ≤ d) : Irrational d := by
  have : d = Real.goldenRatio := by
    have hpsi := Real.goldenConj_neg
    have h : (d - Real.goldenRatio) * (d - Real.goldenConj) = 0 := by
      have e1 := Real.goldenRatio_add_goldenConj
      have e2 := Real.goldenRatio_mul_goldenConj
      linear_combination hd - d * e1 + e2
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  rw [this]; exact Real.goldenRatio_irrational

theorem fpC (C : FusionData Bool) (hu : C.unit = false) (h1 : C.mul true true false = 1)
    (h2 : C.mul true true true = 1) :
    C.dim true ^ 2 = C.dim true + 1 ∧ FPDim C = 2 + C.dim true := by
  have hf : C.dim false = 1 := hu ▸ C.dim_unit
  have hm := C.dim_mul true true
  rw [Fintype.sum_bool, h1, h2, hf] at hm
  push_cast at hm
  refine ⟨by linear_combination -hm, ?_⟩
  simp only [FPDim, Fintype.sum_bool, hf]
  linear_combination -hm

theorem simple_of {I : Type} [Fintype I] [DecidableEq I] (F : FusionData I) (d : ℝ)
    (hd : d ^ 2 = d + 1) (hd1 : 1 ≤ d) (hF : FPDim F = 2 + d) : Simple F := by
  have hirr := irr d hd hd1
  have hd2 : d < 2 := by nlinarith
  intro S huS hdS hcl
  by_contra hcon
  push Not at hcon
  obtain ⟨hne1, hne2⟩ := hcon
  obtain ⟨a, haS, hau⟩ : ∃ a ∈ S, a ≠ F.unit := by
    by_contra h
    push Not at h
    exact hne1 (Finset.eq_singleton_iff_unique_mem.mpr ⟨huS, h⟩)
  obtain ⟨b, hbS⟩ : ∃ b, b ∉ S := by
    by_contra h
    push Not at h
    exact hne2 (Finset.eq_univ_iff_forall.mpr h)
  have hab : a ≠ b := fun h => hbS (h ▸ haS)
  have hub : F.unit ≠ b := fun h => hbS (h ▸ huS)
  have hU : F.dim F.unit = 1 := F.dim_unit
  have hx1 := F.dim_ge_one a
  have hy1 := F.dim_ge_one b
  have hT : ∑ i ∈ ({F.unit, a, b} : Finset I), F.dim i ^ 2 = 1 + F.dim a ^ 2 + F.dim b ^ 2 := by
    rw [Finset.sum_insert (by simp [hau.symm, hub]), Finset.sum_pair hab, hU]; ring
  have hsub : ∀ k, k = F.unit ∨ k = a ∨ k = b := by
    intro k
    by_contra hk
    push Not at hk
    have hk1 := F.dim_ge_one k
    have hle : ∑ i ∈ insert k ({F.unit, a, b} : Finset I), F.dim i ^ 2 ≤ FPDim F :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => sq_nonneg _)
    rw [Finset.sum_insert (by simp [hk.1, hk.2.1, hk.2.2]), hT, hF] at hle
    nlinarith
  have huniv : (Finset.univ : Finset I) = {F.unit, a, b} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hsub k
  have hsum : 1 + F.dim a ^ 2 + F.dim b ^ 2 = 2 + d := by
    rw [← hT, ← hF, FPDim, huniv]
  have hma := F.dim_mul a a
  rw [huniv, Finset.sum_insert (by simp [hau.symm, hub]), Finset.sum_pair hab, hU] at hma
  have hmab : F.mul a a b = 0 := by
    by_contra h
    exact hbS (hcl a haS a haS b (Nat.pos_of_ne_zero h))
  rw [hmab] at hma
  push_cast at hma
  have hx : F.dim a = 1 := by
    have hm1 : F.mul a a a < 2 := by
      by_contra h
      push Not at h
      have : (2:ℝ) ≤ F.mul a a a := by exact_mod_cast h
      nlinarith
    have hm0 : F.mul a a F.unit < 2 := by
      by_contra h
      push Not at h
      have : (2:ℝ) ≤ F.mul a a F.unit := by exact_mod_cast h
      have : (0:ℝ) ≤ F.mul a a a := by positivity
      nlinarith
    interval_cases h0 : F.mul a a F.unit <;> interval_cases h1 : F.mul a a a <;>
      · push_cast at hma; nlinarith
  have hy : F.dim b ^ 2 = d := by rw [hx] at hsum; linarith
  have hmb := F.dim_mul b b
  rw [huniv, Finset.sum_insert (by simp [hau.symm, hub]), Finset.sum_pair hab, hU, hx] at hmb
  set c : ℕ := F.mul b b F.unit + F.mul b b a with hc
  set m : ℕ := F.mul b b b with hm
  have hdm : d = (c : ℝ) + m * F.dim b := by
    rw [hc]; push_cast; nlinarith
  have key : d * ((m:ℝ) ^ 2 - 1 + 2 * c) = 1 + (c:ℝ) ^ 2 := by
    linear_combination (-(m:ℝ) ^ 2) * hy + hd - ((m:ℝ) * F.dim b + d - c) * hdm
  have hK : ((m:ℝ) ^ 2 - 1 + 2 * c) ≠ 0 := by
    intro h0; rw [h0] at key; nlinarith
  apply hirr.ne_rational (1 + (c:ℤ) ^ 2) ((m:ℤ) ^ 2 - 1 + 2 * c)
  push_cast
  rw [eq_div_iff hK]; exact key

end OMA.S_mo_422308.Pf

theorem OMA.solution : type_of% @OMA.S_mo_422308.main := by
  intro C hu h1 h2 I _ _ F hF
  obtain ⟨hd, hC⟩ := OMA.S_mo_422308.Pf.fpC C hu h1 h2
  exact OMA.S_mo_422308.Pf.simple_of F _ hd (C.dim_ge_one true) (hF.trans hC)
