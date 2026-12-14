import OMAStatements.S_mo_506155
import Mathlib

open Set Filter
open scoped Topology NNReal

theorem OMA.poComplete (X : Type) [DecidableEq X] [MetricSpace X] (p : X) (d : X → ℝ) (hd0 : d p = 0)
    (hdn : ∀ x, 0 ≤ d x)
    (hm : ∀ x y : X, dist x y = if x = y then 0 else d x + d y) : CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
  by_cases hA : ∃ N, ∀ n ≥ N, u n = u N
  · obtain ⟨N, hN⟩ := hA
    exact ⟨u N, tendsto_atTop_of_eventually_const hN⟩
  · push Not at hA
    refine ⟨p, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, hj, hne⟩ := hA n
    have h1 := hN n hn j (hn.trans hj)
    rw [hm, if_neg (Ne.symm hne)] at h1
    rw [hm]
    split_ifs with h
    · exact hε
    · rw [hd0, add_zero]; linarith [hdn (u j)]

theorem OMA.topLt (X : Type) (m₁ m₂ : MetricSpace X)
    (hle : ∀ x y, @dist X m₂.toDist x y ≤ @dist X m₁.toDist x y) (x : X)
    (h1 : @IsOpen X m₁.toUniformSpace.toTopologicalSpace {x})
    (h2 : ¬ @IsOpen X m₂.toUniformSpace.toTopologicalSpace {x}) :
    m₁.toUniformSpace.toTopologicalSpace < m₂.toUniformSpace.toTopologicalSpace := by
  rw [lt_iff_le_not_ge]
  refine ⟨?_, fun hge => h2 (hge _ h1)⟩
  intro s hs
  rw [@Metric.isOpen_iff X m₂.toPseudoMetricSpace] at hs
  rw [@Metric.isOpen_iff X m₁.toPseudoMetricSpace]
  intro x hx
  obtain ⟨ε, hε, hb⟩ := hs x hx
  refine ⟨ε, hε, fun y hy => hb ?_⟩
  rw [@Metric.mem_ball X m₁.toPseudoMetricSpace] at hy
  rw [@Metric.mem_ball X m₂.toPseudoMetricSpace]
  exact (hle y x).trans_lt hy

theorem OMA.po (X : Type) [DecidableEq X] (d : X → X → ℝ) (d_self : ∀ x, d x x = 0)
    (d_tri : ∀ x y z, d x z ≤ d x y + d y z) (d_comm : ∀ x y, d x y = d y x)
    (d_eq : ∀ x y, d x y = 0 → x = y) (d_nn : ∀ x y, 0 ≤ d x y) (p : X) :
    ∃ m : MetricSpace X,
      (∀ x y, @dist X m.toDist x y = if x = y then 0 else d x p + d y p) ∧
      @CompleteSpace X m.toUniformSpace ∧
      (∀ x, x ≠ p → @IsOpen X m.toUniformSpace.toTopologicalSpace {x}) ∧
      (∀ x y, d x y ≤ @dist X m.toDist x y) := by
  let m : MetricSpace X :=
    { dist := fun x y => if x = y then 0 else d x p + d y p
      dist_self := fun x => if_pos rfl
      dist_comm := fun x y => by
        show (if x = y then 0 else d x p + d y p) = (if y = x then 0 else d y p + d x p)
        by_cases h : x = y
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h), add_comm]
      dist_triangle := fun x y z => by
        show (if x = z then 0 else d x p + d z p)
          ≤ (if x = y then 0 else d x p + d y p) + (if y = z then 0 else d y p + d z p)
        have hx := d_nn x p
        have hy := d_nn y p
        have hz := d_nn z p
        by_cases h1 : x = z
        · rw [if_pos h1]
          split_ifs <;> linarith
        · rw [if_neg h1]
          by_cases h2 : x = y
          · subst h2
            rw [if_pos rfl, if_neg h1]; linarith
          · rw [if_neg h2]
            split_ifs with h3
            · subst h3; linarith
            · linarith
      eq_of_dist_eq_zero := fun {x y} h => by
        by_contra hne
        have h' : d x p + d y p = 0 := by
          have h2 : (if x = y then 0 else d x p + d y p) = 0 := h
          rwa [if_neg hne] at h2
        have hx := d_nn x p
        have hy := d_nn y p
        have e1 : x = p := d_eq x p (by linarith)
        have e2 : y = p := d_eq y p (by linarith)
        exact hne (e1.trans e2.symm) }
  have hm : ∀ x y, @dist X m.toDist x y = if x = y then 0 else d x p + d y p := fun x y => rfl
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · exact @OMA.poComplete X _ m p (fun x => d x p) (d_self p) (fun x => d_nn x p) hm
  · intro y hyp
    rw [@Metric.isOpen_iff X m.toPseudoMetricSpace]
    intro y' hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hpos : 0 < d y' p := lt_of_le_of_ne (d_nn y' p) (fun h => hyp (d_eq y' p h.symm))
    refine ⟨d y' p, hpos, fun z hz => ?_⟩
    rw [@Metric.mem_ball X m.toPseudoMetricSpace, hm] at hz
    by_contra hzy
    rw [Set.mem_singleton_iff] at hzy
    rw [if_neg hzy] at hz
    linarith [d_nn z p]
  · intro x y
    rw [hm]
    split_ifs with h
    · subst h; rw [d_self]
    · have := d_tri x p y
      rw [d_comm p y] at this
      exact this

theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro a b y₀ hab f T k hT hk hlip
  classical
  have hc : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul hlip⟩
  obtain ⟨p, hp⟩ : ∃ p, T p = p := ⟨ContractingWith.fixedPoint T hc, hc.fixedPoint_isFixedPt⟩
  haveI : Nontrivial (OMA.S_mo_506155.Paths a b) := ⟨⟨0, 1, fun h => by
    have := DFunLike.congr_fun h ⟨a, left_mem_Icc.2 hab⟩
    simp at this⟩⟩
  have hiso : ∃ x : OMA.S_mo_506155.Paths a b, x ≠ p ∧ ¬ IsOpen ({x} : Set (OMA.S_mo_506155.Paths a b)) := by
    refine ⟨p + 1, by simp, ?_⟩
    rw [isOpen_singleton_iff_punctured_nhds]
    exact (Module.punctured_nhds_neBot ℝ (OMA.S_mo_506155.Paths a b) (p + 1)).ne
  obtain ⟨x0, hx0p, hx0⟩ := hiso
  have hlip2 : ∀ u : OMA.S_mo_506155.Paths a b, dist (T u) p ≤ k * dist u p := by
    intro u
    have h1 := hlip u p
    rwa [hp] at h1
  have key := fun m₁ => OMA.topLt (OMA.S_mo_506155.Paths a b) m₁ inferInstance
  obtain ⟨m, hm, hcomp, hopen, hle⟩ := OMA.po (OMA.S_mo_506155.Paths a b)
    (fun x y => dist x y) dist_self dist_triangle dist_comm (fun x y h => dist_eq_zero.1 h)
    (fun x y => dist_nonneg) p
  refine ⟨m, hcomp, key m hle x0 (hopen x0 hx0p) hx0, hk, ?_⟩
  apply @LipschitzWith.of_dist_le_mul _ _ m.toPseudoMetricSpace m.toPseudoMetricSpace k T
  intro u v
  rw [hm, hm]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, if_pos rfl, mul_zero]
  · rw [if_neg huv]
    have h1 := hlip2 u
    have h2 := hlip2 v
    have hk0 : (0 : ℝ) ≤ k := k.2
    have n1 := le_trans dist_nonneg h1
    have n2 := le_trans dist_nonneg h2
    split_ifs with h
    · rw [mul_add]; exact add_nonneg n1 n2
    · rw [mul_add]; exact add_le_add h1 h2
