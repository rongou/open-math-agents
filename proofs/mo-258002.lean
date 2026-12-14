import OMAStatements.S_mo_258002
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-
Crux: For every real inner product space E and every pair of real bases e and b
of E indexed by Fin 2, there exists a real basis c of E indexed by Fin 2 such that
Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b),
|e.det c| = |e.det b|, ‖c 0‖ ≤ ‖c 1‖, and 2 * |⟪c 0, c 1⟫_ℝ| ≤ ‖c 0‖ ^ 2.
-/

open OMA.S_mo_258002
open scoped NumberField nonZeroDivisors InnerProductSpace
open Module

namespace OMA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem det_fin2 (e : Basis (Fin 2) ℝ E) (v : Fin 2 → E) :
    e.det v = e.repr (v 0) 0 * e.repr (v 1) 1 - e.repr (v 1) 0 * e.repr (v 0) 1 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  rfl

private theorem exists_shear (e b : Basis (Fin 2) ℝ E) (k : ℤ) :
    ∃ c : Basis (Fin 2) ℝ E,
      c 0 = b 0 ∧ c 1 = b 1 + (k : ℝ) • b 0 ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      e.det c = e.det b := by
  let v : Fin 2 → E := ![b 0, b 1 + (k : ℝ) • b 0]
  have hdet (a : Basis (Fin 2) ℝ E) : a.det v = a.det b := by
    simp [det_fin2, v, map_add, map_smul]
    ring
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.mpr (by rw [hdet, Basis.det_self]; exact isUnit_one)
  let c := Basis.mk hli hsp.ge
  have hcv : (c : Fin 2 → E) = v := Basis.coe_mk _ _
  have h0 : c 0 = b 0 := congrFun hcv 0
  have h1 : c 1 = b 1 + (k : ℝ) • b 0 := congrFun hcv 1
  refine ⟨c, h0, h1, le_antisymm ?_ ?_, by rw [hcv, hdet]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h0 ▸ Submodule.subset_span (Set.mem_range_self 0)
    · change c 1 ∈ Submodule.span ℤ (Set.range b)
      rw [show c 1 = _ from h1, Int.cast_smul_eq_zsmul]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self 1))
        (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range_self 0)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h0.symm ▸ Submodule.subset_span (Set.mem_range_self 0)
    · have heq : b 1 = c 1 - k • c 0 := by
        rw [h0, h1, Int.cast_smul_eq_zsmul, add_sub_cancel_right]
      change b 1 ∈ Submodule.span ℤ (Set.range c)
      rw [show b 1 = _ from heq]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self 1))
        (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range_self 0)))

private theorem reduced_basis (e b : Basis (Fin 2) ℝ E) :
    ∃ c : Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      |e.det c| = |e.det b| ∧
      ‖c 0‖ ≤ ‖c 1‖ ∧ 2 * |⟪c 0, c 1⟫_ℝ| ≤ ‖c 0‖ ^ 2 := by
  classical
  letI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let L := Submodule.span ℤ (Set.range b)
  let cost (a : Basis (Fin 2) ℝ E) := ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2
  let P (a : Basis (Fin 2) ℝ E) : Prop :=
    Submodule.span ℤ (Set.range a) = L ∧ |e.det a| = |e.det b|
  let S := {a | P a ∧ cost a ≤ cost b}
  let T := Metric.closedBall (0 : E) (Real.sqrt (cost b)) ∩ (L : Set E)
  have hT : T.Finite := ZSpan.setFinite_inter b Metric.isBounded_closedBall
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun a : Basis (Fin 2) ℝ E => (a 0, a 1))
      ((hT.prod hT).subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      have hi (i : Fin 2) : a i ∈ T := by
        refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
        · rw [dist_zero_right, Real.le_sqrt (norm_nonneg _) (by unfold cost; positivity)]
          fin_cases i
          · exact le_trans (le_add_of_nonneg_right (sq_nonneg ‖a 1‖)) ha.2
          · exact le_trans (le_add_of_nonneg_left (sq_nonneg ‖a 0‖)) ha.2
        · rw [← ha.1.1]
          exact Submodule.subset_span (Set.mem_range_self i)
      exact ⟨hi 0, hi 1⟩
    · intro a _ d _ h
      apply DFunLike.ext
      intro i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image cost hS ⟨b, ⟨rfl, rfl⟩, le_rfl⟩
  let s := a.reindex (Equiv.swap (0 : Fin 2) 1)
  have hs0 : s 0 = a 1 := by simp [s]
  have hs1 : s 1 = a 0 := by simp [s]
  have hscost : cost s = cost a := by simp [cost, hs0, hs1, add_comm]
  have hs : P s := by
    refine ⟨?_, ?_⟩
    · simpa only [s, Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using ha.1.1
    · rw [← ha.1.2, det_fin2 e s, det_fin2 e a, hs0, hs1, ← neg_sub, abs_neg]
  have hglobal (d : Basis (Fin 2) ℝ E) (hd : P d) : cost a ≤ cost d := by
    by_cases h : cost d ≤ cost b
    · exact hmin d ⟨hd, h⟩
    · exact ha.2.trans (le_of_lt (lt_of_not_ge h))
  obtain ⟨c, hc, hcost, horder⟩ :
      ∃ c, P c ∧ cost c = cost a ∧ ‖c 0‖ ≤ ‖c 1‖ := by
    by_cases h : ‖a 0‖ ≤ ‖a 1‖
    · exact ⟨a, ha.1, rfl, h⟩
    · exact ⟨s, hs, hscost, by rw [hs0, hs1]; exact le_of_lt (lt_of_not_ge h)⟩
  refine ⟨c, hc.1, hc.2, horder, ?_⟩
  have hstep (k : ℤ) : ‖c 1‖ ^ 2 ≤ ‖c 1 + (k : ℝ) • c 0‖ ^ 2 := by
    obtain ⟨d, hd0, hd1, hspan, hdet⟩ := exists_shear e c k
    have h := hglobal d ⟨hspan.trans hc.1, by rw [hdet, hc.2]⟩
    rw [← hcost] at h
    simpa [cost, hd0, hd1] using h
  have hplus := hstep 1
  have hminus := hstep (-1)
  rw [Int.cast_one, one_smul, norm_add_sq_real, real_inner_comm (c 0) (c 1)] at hplus
  rw [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg, norm_sub_sq_real,
    real_inner_comm (c 0) (c 1)] at hminus
  have hi : |⟪c 0, c 1⟫_ℝ| ≤ ‖c 0‖ ^ 2 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith


private theorem norm_two_sq (u v : E) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * (a*b) * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem int_quad_ge_one (i j : ℤ) (h : i ≠ 0 ∨ j ≠ 0) :
    1 ≤ (i : ℝ)^2 + (j : ℝ)^2 - |(i : ℝ) * (j : ℝ)| := by
  have bound (k : ℤ) (hk : k ≠ 0) : 1 ≤ (k : ℝ)^2 := by
    have h₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (Int.one_le_abs hk)
    nlinarith [sq_abs (k : ℝ)]
  by_cases hi : i = 0
  · simpa [hi] using bound j (h.resolve_left (not_not_intro hi))
  by_cases hj : j = 0
  · simpa [hj] using bound i hi
  rw [abs_mul]
  nlinarith [bound i hi, bound j hj, sq_nonneg (|(i : ℝ)| - |(j : ℝ)|),
    sq_abs (i : ℝ), sq_abs (j : ℝ)]

private theorem reduced_shortest (b : Basis (Fin 2) ℝ E)
    (ho : ‖b 0‖ ≤ ‖b 1‖) (hr : 2 * |⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2)
    (x : E) (hx : x ∈ Submodule.span ℤ (Set.range b)) (hx0 : x ≠ 0) :
    ‖b 0‖ ≤ ‖x‖ := by
  have h := (b.mem_span_iff_repr_mem ℤ x).mp hx
  obtain ⟨i, hi⟩ := h 0
  obtain ⟨j, hj⟩ := h 1
  change (i : ℝ) = b.repr x 0 at hi
  change (j : ℝ) = b.repr x 1 at hj
  have hx' : (i : ℝ) • b 0 + (j : ℝ) • b 1 = x := by
    simpa only [Fin.sum_univ_two, ← hi, ← hj] using b.sum_repr x
  have hij : i ≠ 0 ∨ j ≠ 0 := by
    by_contra! hz
    exact hx0 (by simpa [hz.1, hz.2] using hx'.symm)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
  rw [← hx', norm_two_sq]
  have hcross : -(|(i : ℝ) * (j : ℝ)| * ‖b 0‖ ^ 2) ≤
      2 * ((i : ℝ) * (j : ℝ)) * ⟪b 0, b 1⟫_ℝ := by
    have hh := mul_le_mul_of_nonneg_left hr (abs_nonneg ((i : ℝ) * (j : ℝ)))
    have hn := neg_abs_le (((i : ℝ) * (j : ℝ)) * ⟪b 0, b 1⟫_ℝ)
    rw [abs_mul] at hn
    linarith only [hh, hn]
  have hv := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ho 2) (sq_nonneg (j : ℝ))
  have hq := mul_le_mul_of_nonneg_right (int_quad_ge_one i j hij) (sq_nonneg ‖b 0‖)
  linarith only [hcross, hv, hq]

private theorem gram_fin2 (e : OrthonormalBasis (Fin 2) ℝ E) (v : Fin 2 → E) :
    |e.toBasis.det v| ^ 2 = ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 0, v 1⟫_ℝ ^ 2 := by
  have hinner (x y : E) : ⟪x, y⟫_ℝ =
      e.toBasis.repr x 0 * e.toBasis.repr y 0 + e.toBasis.repr x 1 * e.toBasis.repr y 1 := by
    rw [← e.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  rw [sq_abs, det_fin2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hinner, hinner, hinner]
  ring

private theorem reduced_defect (e : OrthonormalBasis (Fin 2) ℝ E) (b : Basis (Fin 2) ℝ E)
    (ho : ‖b 0‖ ≤ ‖b 1‖) (hr : 2 * |⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2) :
    basisDefect e b ≤ Real.sqrt |e.toBasis.det b| / ‖b 0‖ := by
  let D := |e.toBasis.det b|
  let U := ‖b 0‖
  let V := ‖b 1‖
  let W := ⟪b 0, b 1⟫_ℝ
  have hD : 0 < D := abs_pos.mpr (e.toBasis.isUnit_det b).ne_zero
  have hU : 0 < U := norm_pos_iff.mpr (b.ne_zero 0)
  have hGram : D^2 = U^2 * V^2 - W^2 := gram_fin2 e b
  have hW : 2 * |W| ≤ U^2 := hr
  have hUV : U^2 ≤ V^2 := pow_le_pow_left₀ hU.le ho 2
  have hdiam : Metric.diam (OMA.S_mo_258002.parallelepiped b) ≤ 2 * D / U := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
    let a := p 0 - q 0
    let c := p 1 - q 1
    have habs (i : Fin 2) : |p i - q i| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hp i).1, (hq i).2], by linarith [(hp i).2, (hq i).1]⟩
    have ha : a^2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) (habs 0) 2
    have hc : c^2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) (habs 1) 2
    have hac : |a * c| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (habs 0) (abs_nonneg _) (habs 1)
    have hcross : (a*c)*W ≤ |W| := by
      calc
        (a*c)*W ≤ |(a*c)*W| := le_abs_self _
        _ ≤ |W| := by simpa [abs_mul] using mul_le_mul_of_nonneg_right hac (abs_nonneg W)
    have hdiff :
        (∑ i, p i • b i) - ∑ i, q i • b i = a • b 0 + c • b 1 := by
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_two, sub_smul, sub_smul]
    rw [dist_eq_norm, hdiff]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [norm_two_sq]
    have hnorm : a^2 * U^2 + 2 * (a*c) * W + c^2 * V^2 ≤ 2*U^2 + V^2 := by
      nlinarith only [hcross, hW, mul_le_mul_of_nonneg_right ha (sq_nonneg U),
        mul_le_mul_of_nonneg_right hc (sq_nonneg V)]
    refine hnorm.trans ?_
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hU)]
    have hw2 : (2 * |W|)^2 ≤ (U^2)^2 := pow_le_pow_left₀ (by positivity) hW 2
    nlinarith only [hGram, hw2, sq_abs W, mul_le_mul_of_nonneg_right hUV (sq_nonneg U)]
  unfold basisDefect
  change Metric.diam (OMA.S_mo_258002.parallelepiped b) / (2 * D ^ ((1 : ℝ) / 2)) ≤ Real.sqrt D / U
  rw [← Real.sqrt_eq_rpow]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt D)).2
  refine hdiam.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, show Real.sqrt D * (2 * Real.sqrt D) = 2 * D by
    nlinarith [Real.sq_sqrt hD.le]]

private theorem basis_rank_two (e : OrthonormalBasis (Fin 2) ℝ E) (b : Basis (Fin 2) ℝ E) :
    ∃ c : Basis (Fin 2) ℝ E,
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → ‖c 0‖ ≤ ‖x‖) ∧
      basisDefect e c ≤ Real.sqrt |e.toBasis.det b| / ‖c 0‖ := by
  obtain ⟨c, hspan, hdet, ho, hr⟩ := reduced_basis e.toBasis b
  refine ⟨c, hspan, ?_, ?_⟩
  · rw [← hspan]
    exact reduced_shortest c ho hr
  · rw [← hdet]
    exact reduced_defect e c ho hr


section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem bounded_cell (b : ι → E) : Bornology.IsBounded (OMA.S_mo_258002.parallelepiped b) := by
  apply Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 (∑ i, ‖b i‖))
  rintro _ ⟨a, ha, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha i).2

private theorem cell_diff (b : ι → E) (a c : ι → ℝ) :
    (∑ i, a i • b i) - ∑ i, c i • b i = ∑ i, (a i - c i) • b i := by
  simp only [sub_smul, Finset.sum_sub_distrib]

private theorem signed_sum_large (b : ι → E) (s : Finset ι) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∑ i ∈ s, ‖b i‖^2 ≤ ‖∑ i ∈ s, ε i • b i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ε, hε, hnorm⟩ := ih
    let x := ∑ j ∈ s, ε j • b j
    let a : ℝ := if 0 ≤ ⟪b i, x⟫_ℝ then 1 else -1
    have ha : a = 1 ∨ a = -1 := by unfold a; split <;> simp
    have hpositive : 0 ≤ a * ⟪b i, x⟫_ℝ := by
      dsimp [a]
      split <;> simp_all <;> linarith
    let η := Function.update ε i a
    have hsum : ∑ j ∈ s, η j • b j = x := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [η, Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    refine ⟨η, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst j
        simpa [η] using ha
      · simpa [η, Function.update_of_ne hj] using hε j
    · have heta : η i = a := Function.update_self i a ε
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hsum, heta, norm_add_sq_real,
        real_inner_smul_left, norm_smul, Real.norm_eq_abs]
      have habs : |a| = 1 := by rcases ha with ha | ha <;> simp [ha]
      rw [habs, one_mul]
      change ∑ j ∈ s, ‖b j‖ ^ 2 ≤ ‖x‖ ^ 2 at hnorm
      linarith only [hnorm, hpositive]

private theorem sq_sum_le_diam (b : ι → E) :
    ∑ i, ‖b i‖ ^ 2 ≤ Metric.diam (OMA.S_mo_258002.parallelepiped b) ^ 2 := by
  obtain ⟨ε, hε, hnorm⟩ := signed_sum_large b Finset.univ
  let a (i : ι) := (1 + ε i) / 2
  let c (i : ι) := (1 - ε i) / 2
  have ha : (∑ i, a i • b i) ∈ OMA.S_mo_258002.parallelepiped b := by
    refine ⟨a, fun i => ?_, rfl⟩
    rcases hε i with h | h <;> norm_num [a, h]
  have hc : (∑ i, c i • b i) ∈ OMA.S_mo_258002.parallelepiped b := by
    refine ⟨c, fun i => ?_, rfl⟩
    rcases hε i with h | h <;> norm_num [c, h]
  have hd := Metric.dist_le_diam_of_mem (bounded_cell b) ha hc
  rw [dist_eq_norm, cell_diff] at hd
  have hdiff (i : ι) : a i - c i = ε i := by dsimp [a, c]; ring
  simp_rw [hdiff] at hd
  exact hnorm.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)

private theorem det_fin_le_prod_norm {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ E) (b : Basis (Fin n) ℝ E) :
    |e.toBasis.det b| ≤ ∏ i, ‖b i‖ := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let hb : Module.finrank ℝ E = Fintype.card (Fin n) := Module.finrank_eq_card_basis b
  let f := InnerProductSpace.gramSchmidtOrthonormalBasis hb (b : Fin n → E)
  have hdet : |e.toBasis.det b| = |f.toBasis.det b| := by
    have h : |e.toBasis.det f.toBasis| = 1 := by
      rcases e.det_to_matrix_orthonormalBasis_real f with h | h
      · rw [show e.toBasis.det f.toBasis = 1 from h, abs_one]
      · rw [show e.toBasis.det f.toBasis = -1 from h, abs_neg, abs_one]
    rw [← Basis.det_mul_det e.toBasis f.toBasis b, abs_mul, h, one_mul]
  rw [hdet, show f.toBasis.det b = ∏ i, ⟪f i, b i⟫_ℝ from InnerProductSpace.gramSchmidtOrthonormalBasis_det hb _,
    Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  simpa only [f.norm_eq_one, one_mul] using abs_real_inner_le_norm (f i) (b i)

private theorem det_le_prod_norm (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    |e.toBasis.det b| ≤ ∏ i, ‖b i‖ := by
  let g := Fintype.equivFin ι
  have h := det_fin_le_prod_norm (e.reindex g) (b.reindex g)
  rw [OrthonormalBasis.reindex_toBasis, Basis.det_reindex] at h
  simp only [Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h
  rw [← g.symm.prod_comp (fun i => ‖b i‖)]
  exact h

private theorem arith_geom (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hn : 0 < Fintype.card ι) :
    (Fintype.card ι : ℝ) * (∏ i, q i) ^ (1 / (Fintype.card ι : ℝ)) ≤ ∑ i, q i := by
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ)) q
    (fun _ _ => zero_le_one) (by simpa using hp) (fun i _ => hq i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [one_div, mul_comm]
  exact (le_div_iff₀ hp).mp h

private theorem basis_defect_lower (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    (hn : 0 < Fintype.card ι) : Real.sqrt (Fintype.card ι) / 2 ≤ basisDefect e b := by
  let n : ℝ := Fintype.card ι
  let D := |e.toBasis.det b|
  have hD : 0 < D := abs_pos.mpr (e.toBasis.isUnit_det b).ne_zero
  have hgeom := arith_geom (fun i => ‖b i‖ ^ 2) (fun i => sq_nonneg _) hn
  rw [Finset.prod_pow, ← Real.rpow_natCast_mul (Finset.prod_nonneg fun i _ => norm_nonneg (b i)),
    mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul_natCast (Finset.prod_nonneg fun i _ => norm_nonneg (b i))] at hgeom
  have hdet := Real.rpow_le_rpow hD.le (det_le_prod_norm e b) (by positivity : 0 ≤ 1/n)
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hD.le _) hdet 2)
    (by positivity : 0 ≤ n)
  have hdiam : Real.sqrt n * D ^ (1/n) ≤ Metric.diam (OMA.S_mo_258002.parallelepiped b) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) Metric.diam_nonneg
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ n)]
    exact hsq.trans (hgeom.trans (sq_sum_le_diam b))
  change Real.sqrt n / 2 ≤ Metric.diam (OMA.S_mo_258002.parallelepiped b) / (2 * D ^ (1/n))
  apply (le_div_iff₀ (by positivity : 0 < 2 * D ^ (1/n))).2
  calc
    _ = Real.sqrt n * D ^ (1/n) := by ring
    _ ≤ _ := hdiam

private theorem basis_defect_self (e : OrthonormalBasis ι ℝ E) :
    basisDefect e e.toBasis = Real.sqrt (Fintype.card ι) / 2 := by
  have hsum : ∑ i, ‖e.toBasis i‖ ^ 2 = (Fintype.card ι : ℝ) := by
    simp [e.norm_eq_one]
  have hd : Metric.diam (OMA.S_mo_258002.parallelepiped e.toBasis) = Real.sqrt (Fintype.card ι) := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
      let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => a i - c i)
      have hw := e.sum_repr_symm w
      change (∑ i, (a i - c i) • e i) = e.repr.symm w at hw
      have he : (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) := by simp
      rw [dist_eq_norm, cell_diff, OrthonormalBasis.coe_toBasis, hw,
        e.repr.symm.norm_map, Real.le_sqrt (norm_nonneg _) (by positivity),
        EuclideanSpace.real_norm_sq_eq, he]
      refine Finset.sum_le_sum fun i _ => ?_
      change (a i - c i)^2 ≤ 1
      have hi : |a i - c i| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(ha i).1, (hc i).2], by linarith [(ha i).2, (hc i).1]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    · apply Real.sqrt_le_iff.mpr
      exact ⟨Metric.diam_nonneg, hsum ▸ sq_sum_le_diam e.toBasis⟩
  unfold basisDefect
  rw [hd, Basis.det_self, abs_one, Real.one_rpow, mul_one]

open scoped Pointwise in
private theorem basis_defect_smul (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    (hn : 0 < Fintype.card ι) (c : ℝ) (hc : 0 < c) :
    basisDefect e (b.unitsSMul (fun _ => Units.mk0 c hc.ne')) = basisDefect e b := by
  let d := b.unitsSMul (fun _ => Units.mk0 c hc.ne')
  have hd (i : ι) : d i = c • b i := by simp [d, Basis.unitsSMul_apply]
  have hsum (p : ι → ℝ) : (∑ i, p i • d i) = c • (∑ i, p i • b i) := by
    rw [Finset.smul_sum]
    simp only [hd, smul_comm (p _) c]
  have hcell : OMA.S_mo_258002.parallelepiped d = c • OMA.S_mo_258002.parallelepiped b := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, (hsum p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (hsum p).symm⟩
  have hdet : e.toBasis.det d = e.toBasis.det b * c ^ Fintype.card ι := by
    rw [← Basis.det_mul_det e.toBasis b d]
    simp [d]
  change basisDefect e d = _
  unfold basisDefect
  rw [hcell, diam_smul₀, Real.norm_eq_abs, abs_of_pos hc, hdet, abs_mul, abs_pow,
    abs_of_pos hc, Real.mul_rpow (abs_nonneg _) (pow_nonneg hc.le _),
    ← Real.rpow_natCast_mul hc.le]
  have he : (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) = 1 := by
    have hh : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [he, Real.rpow_one, show 2 * (|e.toBasis.det b| ^ (1 / (Fintype.card ι : ℝ)) * c) =
    c * (2 * |e.toBasis.det b| ^ (1 / (Fintype.card ι : ℝ))) by ring,
    mul_div_mul_left _ _ hc.ne']

private theorem lattice_bdd (e : OrthonormalBasis ι ℝ E) (L : Submodule ℤ E) :
    BddBelow {r : ℝ | ∃ b : Basis ι ℝ E, Submodule.span ℤ (Set.range b) = L ∧
      r = basisDefect e b} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨b, _, rfl⟩
  unfold basisDefect
  positivity

private theorem lattice_rank_two (e : OrthonormalBasis (Fin 2) ℝ E) (b : Basis (Fin 2) ℝ E)
    (m : ℝ) (hm : 0 < m)
    (h : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → m ≤ ‖x‖) :
    latticeDefect e (Submodule.span ℤ (Set.range b)) ≤ Real.sqrt |e.toBasis.det b| / m := by
  obtain ⟨c, hc, _, hd⟩ := basis_rank_two e b
  have hmc : m ≤ ‖c 0‖ := h _ (hc ▸ Submodule.subset_span (Set.mem_range_self 0)) (c.ne_zero 0)
  refine (csInf_le (lattice_bdd e _) ⟨c, hc, rfl⟩).trans (hd.trans ?_)
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hm hmc

private theorem basis_defect_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) (g : ι ≃ κ) :
    basisDefect (e.reindex g) (b.reindex g) = basisDefect e b := by
  have hsum (p : κ → ℝ) : (∑ j, p j • b.reindex g j) = ∑ i, p (g i) • b i := by
    simpa only [Basis.reindex_apply, Equiv.symm_apply_apply, Function.comp_apply] using
      (g.sum_comp (fun j => p j • b.reindex g j)).symm
  have hcell : OMA.S_mo_258002.parallelepiped (b.reindex g) =
      OMA.S_mo_258002.parallelepiped b := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p ∘ g, fun i => hp (g i), hsum p⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p ∘ g.symm, fun j => hp (g.symm j), ?_⟩
      rw [hsum]
      simp
  unfold basisDefect
  rw [hcell, ← Fintype.card_congr g, OrthonormalBasis.reindex_toBasis, Basis.det_reindex]
  simp only [Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

end General

section NumberFields

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical

private theorem index_card (K : Type) [Field K] [NumberField K] :
    Fintype.card (mixedEmbedding.index K) = Module.finrank ℚ K := by
  classical
  rw [← Module.finrank_eq_card_basis (euclidean.stdOrthonormalBasis K).toBasis, euclidean.finrank]

private theorem exists_ideal_basis (K : Type) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Basis (mixedEmbedding.index K) ℝ (euclidean.mixedSpace K),
      Submodule.span ℤ (Set.range b) = idealLatticeEuc K I := by
  classical
  let a := fractionalIdealLatticeBasis K I
  let b := (a.map (euclidean.toMixed K).symm.toLinearEquiv).reindex (a.indexEquiv (stdBasis K))
  refine ⟨b, ?_⟩
  unfold idealLatticeEuc
  rw [← span_idealLatticeBasis, Submodule.map_span]
  congr 1
  simp only [b, Basis.coe_reindex, Basis.coe_map, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  rfl

private theorem class_has_ideal (K : Type) [Field K] [NumberField K] (C : ClassGroup (𝓞 K)) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = C :=
  ClassGroup.induction K (P := fun C =>
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = C) (fun I => ⟨I, rfl⟩) C

private theorem ideal_lattice_lower (K : Type) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Real.sqrt (Module.finrank ℚ K) / 2 ≤
      latticeDefect (euclidean.stdOrthonormalBasis K) (idealLatticeEuc K I) := by
  classical
  obtain ⟨b, hb⟩ := exists_ideal_basis K I
  unfold latticeDefect
  refine le_csInf ⟨basisDefect (euclidean.stdOrthonormalBasis K) b, b, hb, rfl⟩ ?_
  rintro _ ⟨d, _, rfl⟩
  rw [← index_card K]
  exact basis_defect_lower _ d (by rw [index_card K]; exact Module.finrank_pos)

private theorem ideal_class_lower (K : Type) [Field K] [NumberField K] (C : ClassGroup (𝓞 K)) :
    Real.sqrt (Module.finrank ℚ K) / 2 ≤ idealClassRadius K C := by
  classical
  obtain ⟨I, hI⟩ := class_has_ideal K C
  unfold idealClassRadius
  refine le_csInf ⟨_, I, hI, rfl⟩ ?_
  rintro _ ⟨J, _, rfl⟩
  exact ideal_lattice_lower K J

private theorem absNorm_le_norm (K : Type) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) (hx : x ∈ (I : Set K)) (hx0 : x ≠ 0) :
    FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≤ |Algebra.norm ℚ x| := by
  let P := FractionalIdeal.spanSingleton (𝓞 K)⁰ x
  let J : FractionalIdeal (𝓞 K)⁰ K := ↑I⁻¹
  have hI : (I : FractionalIdeal (𝓞 K)⁰ K) * J = 1 := I.val_inv
  have hP : P ≤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hx
  have hle : P * J ≤ 1 := by
    rw [← hI]
    gcongr
  obtain ⟨a, ha⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  change (a : FractionalIdeal (𝓞 K)⁰ K) = P * J at ha
  have heq : (a : FractionalIdeal (𝓞 K)⁰ K) * I.val = P := by
    rw [ha, mul_assoc, mul_comm J _, hI, mul_one]
  have ha0 : a ≠ ⊥ := by
    intro ha0
    have hP0 : P ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0
    apply hP0
    rw [← heq, ha0, FractionalIdeal.coeIdeal_bot, zero_mul]
  have ha1 : (1 : ℚ) ≤ Ideal.absNorm a := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ha0))
  calc
    _ ≤ (Ideal.absNorm a : ℚ) * FractionalIdeal.absNorm I.val :=
      le_mul_of_one_le_left (FractionalIdeal.absNorm_nonneg I.val) ha1
    _ = |Algebra.norm ℚ x| := by
      rw [← FractionalIdeal.coeIdeal_absNorm (K := K) a, ← map_mul, heq]
      exact FractionalIdeal.absNorm_span_singleton (𝓞 K) x

private theorem mixed_norm_bound (K : Type) [Field K] [NumberField K]
    (y : mixedEmbedding.mixedSpace K) :
    Real.sqrt (Module.finrank ℚ K) *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * mixedEmbedding.norm y) ^
        (1 / (Module.finrank ℚ K : ℝ)) ≤ ‖(euclidean.toMixed K).symm y‖ := by
  let R := {w : InfinitePlace K // IsReal w}
  let C := {w : InfinitePlace K // IsComplex w}
  let A : ℝ := (2 : ℝ)⁻¹ ^ nrComplexPlaces K * mixedEmbedding.norm y
  have hA : 0 ≤ A := mul_nonneg (by positivity) (mixedEmbedding.norm_nonneg y)
  let q : mixedEmbedding.index K → ℝ :=
    Sum.elim (fun w : R => ‖y.1 w‖^2) (fun w : C × Fin 2 => ‖y.2 w.1‖^2 / 2)
  have hq (i) : 0 ≤ q i := by
    cases i <;> dsimp [q] <;> positivity
  have hsum : ∑ i, q i = ‖(euclidean.toMixed K).symm y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    simp only [q, Sum.elim_inr, Fin.sum_univ_two]
    change _ = ‖y.2 w‖ ^ 2
    ring
  have hnrm : mixedEmbedding.norm y = (∏ w : R, ‖y.1 w‖) * ∏ w : C, ‖y.2 w‖ ^ 2 := by
    rw [mixedEmbedding.norm_apply, InfinitePlace.prod_eq_prod_mul_prod]
    congr 1
    · apply Finset.prod_congr rfl
      intro w _
      rw [normAtPlace_apply_of_isReal w.2, mult_isReal w, pow_one]
    · apply Finset.prod_congr rfl
      intro w _
      rw [normAtPlace_apply_of_isComplex w.2, mult_isComplex w]
  have hprod : (∏ i, q i) = A ^ 2 := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [q, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, ← pow_two]
    rw [Finset.prod_pow, Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, show Fintype.card C = nrComplexPlaces K from rfl]
    unfold A
    rw [hnrm, div_eq_mul_inv, ← inv_pow]
    ring
  have h := arith_geom q hq (by rw [index_card K]; exact Module.finrank_pos)
  rw [hsum, hprod, index_card K, ← Real.rpow_natCast_mul hA, mul_comm ((2 : ℕ) : ℝ),
    Real.rpow_mul_natCast hA] at h
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h

private theorem ideal_vector_lower (K : Type) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) (hx : x ∈ (I : Set K)) (hx0 : x ≠ 0) :
    Real.sqrt (Module.finrank ℚ K) /
        (|(NumberField.discr K : ℝ)| ^ (1 / (2 * (Module.finrank ℚ K : ℝ)))) *
      (ZLattice.covolume (mixedEmbedding.idealLattice K I)) ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
      ‖(euclidean.toMixed K).symm (mixedEmbedding K x)‖ := by
  let n : ℝ := Module.finrank ℚ K
  let D : ℝ := |(NumberField.discr K : ℝ)|
  let A : ℝ := (FractionalIdeal.absNorm I.val : ℝ) * (2 : ℝ)⁻¹ ^ nrComplexPlaces K
  have hn : 0 < n := by
    change (0 : ℝ) < (Module.finrank ℚ K : ℝ)
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hD : 0 < D := abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)
  have hA : 0 ≤ A := mul_nonneg (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg I.val))
    (by positivity)
  have hcv : ZLattice.covolume (mixedEmbedding.idealLattice K I) = A * Real.sqrt D :=
    mixedEmbedding.covolume_idealLattice K I
  have hnorm : A ≤ (2 : ℝ)⁻¹ ^ nrComplexPlaces K * mixedEmbedding.norm (mixedEmbedding K x) := by
    rw [mixedEmbedding.norm_eq_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast absNorm_le_norm K I x hx hx0) (by positivity)
  change Real.sqrt n / D ^ (1 / (2 * n)) *
    (ZLattice.covolume (mixedEmbedding.idealLattice K I)) ^ (1 / n) ≤ _
  rw [hcv, Real.mul_rpow hA (Real.sqrt_nonneg _), Real.sqrt_eq_rpow D, ← Real.rpow_mul hD.le,
    show (1 / (2 : ℝ)) * (1 / n) = 1 / (2 * n) by ring]
  calc
    _ = Real.sqrt n * A ^ (1 / n) := by
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hD (1 / (2 * n)))]
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hA hnorm (by positivity)) (Real.sqrt_nonneg n)).trans
      (mixed_norm_bound K (mixedEmbedding K x))

open MeasureTheory in
private theorem ideal_basis_det (K : Type) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (b : Basis (mixedEmbedding.index K) ℝ (euclidean.mixedSpace K))
    (hb : Submodule.span ℤ (Set.range b) = idealLatticeEuc K I) :
    |(euclidean.stdOrthonormalBasis K).toBasis.det b| =
      ZLattice.covolume (mixedEmbedding.idealLattice K I) := by
  let f := (euclidean.toMixed K).toLinearEquiv
  let a := b.map f
  have hf : (f.toLinearMap.restrictScalars ℤ).comp (f.symm.toLinearMap.restrictScalars ℤ) =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact f.apply_symm_apply x
  have hr : Set.range a = f.toLinearMap.restrictScalars ℤ '' Set.range b := by
    rw [show (a : mixedEmbedding.index K → mixedEmbedding.mixedSpace K) = f ∘ b from rfl,
      Set.range_comp]
    rfl
  have ha : Submodule.span ℤ (Set.range a) = mixedEmbedding.idealLattice K I := by
    rw [hr, ← Submodule.map_span, hb, idealLatticeEuc, ← Submodule.map_comp]
    change Submodule.map ((f.toLinearMap.restrictScalars ℤ).comp
      (f.symm.toLinearMap.restrictScalars ℤ)) (mixedEmbedding.idealLattice K I) = _
    rw [hf, Submodule.map_id]
  have hfd : IsAddFundamentalDomain (mixedEmbedding.idealLattice K I)
      (ZSpan.fundamentalDomain a) volume := ha ▸ ZSpan.isAddFundamentalDomain a volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hfd,
    ZSpan.measureReal_fundamentalDomain _ _ (stdBasis K)]
  have hv : volume.real (ZSpan.fundamentalDomain (stdBasis K)) = 1 := by
    rw [measureReal_def, volume_fundamentalDomain_stdBasis, ENNReal.toReal_one]
  rw [hv, mul_one, ← euclidean.stdOrthonormalBasis_map_eq, Basis.det_map]
  congr 2

private theorem ideal_class_upper_two (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (C : ClassGroup (𝓞 K)) :
    idealClassRadius K C ≤ |(NumberField.discr K : ℝ)| ^ (1 / (4 : ℝ)) / Real.sqrt 2 := by
  obtain ⟨I, hI⟩ := class_has_ideal K C
  obtain ⟨b, hb⟩ := exists_ideal_basis K I
  let e := euclidean.stdOrthonormalBasis K
  let L := idealLatticeEuc K I
  let D : ℝ := |(NumberField.discr K : ℝ)| ^ (1 / (4 : ℝ))
  let v := ZLattice.covolume (mixedEmbedding.idealLattice K I)
  let m := Real.sqrt 2 / D * Real.sqrt v
  have hD : 0 < D := Real.rpow_pos_of_pos
    (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K)) _
  have hv : 0 < v := ZLattice.covolume_pos (mixedEmbedding.idealLattice K I) _
  have hm : 0 < m := by
    unfold m
    positivity
  have hmin (y : euclidean.mixedSpace K) (hy : y ∈ L) (hy0 : y ≠ 0) : m ≤ ‖y‖ := by
    obtain ⟨z, hz, hz'⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := (mem_idealLattice K I).mp hz
    change (euclidean.toMixed K).symm (mixedEmbedding K x) = y at hz'
    have hx0 : x ≠ 0 := by
      intro h
      apply hy0
      simp [← hz', h]
    have h := ideal_vector_lower K I x hx hx0
    rw [hK, hz'] at h
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num,
      ← Real.sqrt_eq_rpow, D, v, m] using h
  let g : mixedEmbedding.index K ≃ Fin 2 :=
    Fintype.equivOfCardEq (by rw [index_card K, hK, Fintype.card_fin])
  let b₂ := b.reindex g
  let e₂ := e.reindex g
  obtain ⟨c, hc, _, hcd⟩ := basis_rank_two e₂ b₂
  have hL : Submodule.span ℤ (Set.range b₂) = L := by
    simpa only [b₂, Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ] using hb
  have hdet : |e₂.toBasis.det b₂| = v := by
    have h := ideal_basis_det K I b hb
    change |(e.reindex g).toBasis.det (b.reindex g)| = v
    rw [OrthonormalBasis.reindex_toBasis, Basis.det_reindex]
    simpa only [Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] using h
  let d := c.reindex g.symm
  have hd : Submodule.span ℤ (Set.range d) = L := by
    simpa only [d, Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      using hc.trans hL
  have he : (e₂.reindex g.symm).toBasis = e.toBasis := by
    apply DFunLike.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, e₂, OrthonormalBasis.reindex_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply]
  have hde : basisDefect e d = basisDefect e₂ c := by
    have h := basis_defect_reindex e₂ c g.symm
    change basisDefect (e₂.reindex g.symm) d = basisDefect e₂ c at h
    unfold basisDefect at h ⊢
    rwa [he] at h
  have hc0 : c 0 ∈ L := (hc.trans hL) ▸ Submodule.subset_span (Set.mem_range_self 0)
  have hmc := hmin (c 0) hc0 (c.ne_zero 0)
  have hclass : idealClassRadius K C ≤ latticeDefect e L := by
    unfold idealClassRadius
    refine csInf_le ⟨Real.sqrt (Module.finrank ℚ K) / 2, ?_⟩ ⟨I, hI, rfl⟩
    rintro _ ⟨J, _, rfl⟩
    exact ideal_lattice_lower K J
  calc
    idealClassRadius K C ≤ latticeDefect e L := hclass
    _ ≤ basisDefect e d := csInf_le (lattice_bdd e L) ⟨d, hd, rfl⟩
    _ = basisDefect e₂ c := hde
    _ ≤ Real.sqrt v / ‖c 0‖ := hdet ▸ hcd
    _ ≤ Real.sqrt v / m := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hm hmc
    _ = D / Real.sqrt 2 := by
      unfold m
      have hv' := (Real.sqrt_pos.2 hv).ne'
      have htwo := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp

end NumberFields

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_258002.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    refine ⟨?_, ?_, ?_⟩
    · intro b
      simpa using OMA.basis_defect_lower e b (by simpa using hn)
    · exact OMA.basis_defect_smul e (hn := by simpa using hn)
    · simpa using OMA.basis_defect_self e
  · intro b
    exact ⟨OMA.basis_rank_two _ b, OMA.lattice_rank_two _ b⟩
  · intro K _ _
    exact ⟨OMA.ideal_vector_lower K, OMA.ideal_class_lower K⟩
  · intro K _ _ hK C
    refine ⟨?_, OMA.ideal_class_upper_two K hK C⟩
    simpa only [hK, Nat.cast_ofNat] using OMA.ideal_class_lower K C
