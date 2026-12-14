import OMAStatements.S_mo_436591
import Mathlib

/-!
Proof of the statement for MathOverflow 436591.

Sketch. The derivative is measurable and has absolute value 1 almost everywhere, so it is
interval integrable and the fundamental theorem of calculus for everywhere differentiable
functions gives f b - f a = integral of f' over [a, b]. Let D s be the interior of the set where
f' = s and P the complement of D 1 union D (-1), a closed set. If P is empty the real line is the
union of two disjoint open sets, so one of them is everything. Otherwise apply the Baire category
theorem to P and the closed sets A s n of points all of whose difference quotients at distance
below 1/(n+1), multiplied by the sign s, are at most 1 - 1/(n+1): every point lies in one of them
because the derivative at any point is less than 1 or greater than -1. So some
A s n contains P intersected with a short ball around a point p of P. In that ball f' never
equals s: at points of P by the bound, and at a point x outside P because otherwise f would have
slope s all the way from x to the nearest point q of P towards p, contradicting the bound at q.
Hence f' = -s almost everywhere in the ball, f is affine there, and p lies in D (-s), which is
absurd.
-/

namespace MO436591

open MeasureTheory Set Topology

/-- The hypotheses of the question. -/
def Hyp (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ volume {x : ℝ | deriv f x ∉ ({1, -1} : Set ℝ)} = 0

/-- The open set where the derivative is locally constant equal to `s`. -/
def D (f : ℝ → ℝ) (s : ℝ) : Set ℝ := interior {x | deriv f x = s}

/-- The closed set of points near which the derivative is not locally constant `1` or `-1`. -/
def P (f : ℝ → ℝ) : Set ℝ := (D f 1 ∪ D f (-1))ᶜ

/-- Points where all difference quotients at distance less than `1/(n+1)`, multiplied by the
sign `s`, are at most `1 - 1/(n+1)`. -/
def A (f : ℝ → ℝ) (s : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∀ y : ℝ, |y - x| < 1 / ((n : ℝ) + 1) →
    s * (f y - f x) * (y - x) ≤ (1 - 1 / ((n : ℝ) + 1)) * (y - x) ^ 2}

lemma ae_pm {f : ℝ → ℝ} (hf : Hyp f) : ∀ᵐ x : ℝ, deriv f x = 1 ∨ deriv f x = -1 := by
  have h : ∀ᵐ x : ℝ, deriv f x ∈ ({1, -1} : Set ℝ) := ae_iff.mpr hf.2
  filter_upwards [h] with x hx
  simpa using hx

lemma ftc {f : ℝ → ℝ} (hf : Hyp f) (a b : ℝ) : ∫ x in a..b, deriv f x = f b - f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact (hf.1 x).hasDerivAt
  · rw [intervalIntegrable_iff]
    apply Measure.integrableOn_of_bounded (M := 1)
    · exact measure_Ioc_lt_top.ne
    · exact (measurable_deriv f).aestronglyMeasurable
    · apply ae_restrict_of_ae
      filter_upwards [ae_pm hf] with x hx
      rcases hx with h | h <;> simp [h]

lemma P_closed (f : ℝ → ℝ) : IsClosed (P f) :=
  (isOpen_interior.union isOpen_interior).isClosed_compl

lemma notMem_P_iff {f : ℝ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) {x : ℝ} :
    x ∉ P f ↔ x ∈ D f s ∨ x ∈ D f (-s) := by
  simp only [P, mem_compl_iff, mem_union, not_not]
  rcases hs with rfl | rfl
  · exact Iff.rfl
  · rw [neg_neg]
    exact or_comm

lemma D_sub {f : ℝ → ℝ} {s x : ℝ} (h : x ∈ D f s) : deriv f x = s := by
  have h2 : x ∈ {x | deriv f x = s} := interior_subset h
  exact h2

lemma D_disjoint (f : ℝ → ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) : Disjoint (D f s) (D f (-s)) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have e1 : deriv f z = s := D_sub h1
  have e2 : deriv f z = -s := D_sub h2
  rcases hs with rfl | rfl <;> linarith

lemma A_closed {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) (n : ℕ) : IsClosed (A f s n) := by
  have e : A f s n = ⋂ y : ℝ, {x | |y - x| < 1 / ((n : ℝ) + 1) →
      s * (f y - f x) * (y - x) ≤ (1 - 1 / ((n : ℝ) + 1)) * (y - x) ^ 2} := by
    ext x
    simp [A]
  rw [e]
  apply isClosed_iInter
  intro y
  apply isClosed_imp
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

lemma mem_A {f : ℝ → ℝ} {s d x : ℝ} (_hs : s = 1 ∨ s = -1) (hd : HasDerivAt f d x)
    (hsd : s * d < 1) : ∃ n : ℕ, x ∈ A f s n := by
  classical
  obtain ⟨r, hdr, hr⟩ := exists_between hsd
  have he := (hd.const_mul s).continuousAt_div.eventually (gt_mem_nhds (by simpa using hdr))
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ (sub_pos.mpr hr))
  refine ⟨n, fun y hy => ?_⟩
  by_cases hyx : y = x
  · subst y; simp
  have h := hlocal (y := y) (by
    rw [Real.dist_eq]
    exact (hy.trans hn).trans_le (min_le_left _ _))
  rw [Function.update_of_ne hyx] at h
  have ht : y - x ≠ 0 := sub_ne_zero.mpr hyx
  calc
    s * (f y - f x) * (y - x) =
        ((s * f y - s * f x) / (y - x)) * (y - x) ^ 2 := by field_simp
    _ ≤ r * (y - x) ^ 2 := mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      have := hn.trans_le (min_le_right _ _)
      linarith) (sq_nonneg _)

lemma le_of_mem_A {f : ℝ → ℝ} {s d x : ℝ} {n : ℕ} (_hs : s = 1 ∨ s = -1)
    (hd : HasDerivAt f d x) (hx : x ∈ A f s n) : s * d ≤ 1 - 1 / ((n : ℝ) + 1) := by
  apply le_of_tendsto (hd.tendsto_slope_zero_right.const_mul s)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] with t ht
  have h := hx (x + t) (by simpa [abs_of_pos ht.1] using ht.2)
  simp only [add_sub_cancel_left, pow_two, ← mul_assoc, mul_le_mul_iff_left₀ ht.1] at h
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (div_le_iff₀ ht.1).mpr h

lemma affine_of_ne {f : ℝ → ℝ} (hf : Hyp f) {s : ℝ} (hs : s = 1 ∨ s = -1) {p ε : ℝ}
    (hp : p ∈ Metric.ball p ε) (h : ∀ x ∈ Metric.ball p ε, deriv f x ≠ s) :
    ∀ y ∈ Metric.ball p ε, f y - f p = -s * (y - p) := by
  intro y hy
  rw [← ftc hf p y]
  have e : ∫ x in p..y, deriv f x = ∫ _x in p..y, (-s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_pm hf] with x hx hxI
    have hxb : x ∈ Metric.ball p ε :=
      (convex_ball p ε).ordConnected.uIcc_subset hp hy (uIoc_subset_uIcc hxI)
    have h0 := h x hxb
    rcases hs with rfl | rfl <;> rcases hx with h1 | h1 <;> simp_all
  rw [e, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma deriv_of_affine {f : ℝ → ℝ} {c p ε : ℝ}
    (h : ∀ y ∈ Metric.ball p ε, f y - f p = c * (y - p)) :
    ∀ y ∈ Metric.ball p ε, deriv f y = c := by
  intro y hy
  have e : f =ᶠ[𝓝 y] fun z => f p + c * (z - p) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    linarith [h z hz]
  rw [e.deriv_eq]
  have hd : HasDerivAt (fun z : ℝ => f p + c * (z - p)) c y := by
    simpa using (((hasDerivAt_id y).sub_const p).const_mul c).const_add (f p)
  exact hd.deriv

lemma core {f : ℝ → ℝ} (hf : Hyp f) {s : ℝ} (hs : s = 1 ∨ s = -1) {n : ℕ} {p ε : ℝ}
    (hp : p ∈ P f) (hε : 0 < ε) (hεn : 2 * ε < 1 / ((n : ℝ) + 1))
    (hA : ∀ x ∈ P f, x ∈ Metric.ball p ε → x ∈ A f s n) : False := by
  have hpb : p ∈ Metric.ball p ε := Metric.mem_ball_self hε
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have claim : ∀ x ∈ Metric.ball p ε, deriv f x ≠ s := by
    intro x hx hxs
    by_cases hxP : x ∈ P f
    · have h1 := le_of_mem_A hs (hf.1 x).hasDerivAt (hA x hxP hx)
      rw [hxs, hss] at h1
      linarith
    · have hxD : x ∈ D f s := by
        rcases (notMem_P_iff hs).1 hxP with h1 | h1
        · exact h1
        · have e2 : deriv f x = -s := D_sub h1
          rcases hs with rfl | rfl <;> linarith
      have hcomp : IsCompact (P f ∩ uIcc x p) := isCompact_uIcc.inter_left (P_closed f)
      obtain ⟨q, ⟨hqP, hqI⟩, hqmin⟩ := hcomp.exists_isMinOn ⟨p, hp, right_mem_uIcc⟩
        (f := fun z => |z - x|) (by fun_prop : Continuous fun z : ℝ => |z - x|).continuousOn
      have hqb : q ∈ Metric.ball p ε := (convex_ball p ε).ordConnected.uIcc_subset hx hpb hqI
      have hxq : x ≠ q := fun e => hxP (e ▸ hqP)
      have hsub : uIcc x q \ {q} ⊆ D f s ∪ D f (-s) := by
        intro z hz
        by_contra hzU
        have hzP : z ∈ P f := by
          by_contra hzP
          exact hzU ((notMem_P_iff hs).1 hzP)
        have hzI : z ∈ uIcc x p := uIcc_subset_uIcc_left hqI hz.1
        have hmin : |q - x| ≤ |z - x| := hqmin ⟨hzP, hzI⟩
        have hzq : z ≠ q := hz.2
        have hlt : |z - x| < |q - x| := by
          rcases mem_uIcc.1 hz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            have := lt_of_le_of_ne h2 hzq
            linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            have := lt_of_le_of_ne h1 (Ne.symm hzq)
            linarith
        linarith
      have hpre : IsPreconnected (uIcc x q \ {q}) := by
        rcases le_total x q with h | h
        · rw [uIcc_of_le h, Icc_sdiff_right]
          exact isPreconnected_Ico
        · rw [uIcc_of_ge h, Icc_sdiff_left]
          exact isPreconnected_Ioc
      have hS : uIcc x q \ {q} ⊆ D f s :=
        IsPreconnected.subset_left_of_subset_union isOpen_interior isOpen_interior
          (D_disjoint f hs) hsub ⟨x, ⟨left_mem_uIcc, hxq⟩, hxD⟩ hpre
      have hae : ∀ᵐ z : ℝ, z ≠ q := by simp [ae_iff, measure_singleton]
      have e : ∫ z in x..q, deriv f z = ∫ _z in x..q, s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae] with z hz hzI
        exact D_sub (hS ⟨uIoc_subset_uIcc hzI, hz⟩)
      rw [ftc hf, intervalIntegral.integral_const, smul_eq_mul] at e
      have hdist : |x - q| < 1 / ((n : ℝ) + 1) := by
        have h1 : |x - p| < ε := by simpa [Real.dist_eq] using hx
        have h2 : |q - p| < ε := by simpa [Real.dist_eq] using hqb
        have h3 : |x - q| ≤ |x - p| + |q - p| := by
          have := abs_sub (x - p) (q - p)
          simpa using this
        linarith
      have h4 := hA q hqP hqb x hdist
      have h5 : 0 < 1 / ((n : ℝ) + 1) * (x - q) ^ 2 := by
        have : x - q ≠ 0 := sub_ne_zero.2 hxq
        positivity
      have h6 : s * (f x - f q) * (x - q) = (s * s) * (x - q) ^ 2 := by
        have : f x - f q = -((q - x) * s) := by linarith
        rw [this]
        ring
      rw [h6, hss] at h4
      linarith
  have haff := affine_of_ne hf hs hpb claim
  have hder := deriv_of_affine haff
  have hpD : p ∈ D f (-s) := mem_interior.2 ⟨Metric.ball p ε, hder, Metric.isOpen_ball, hpb⟩
  exact (notMem_P_iff hs).2 (Or.inr hpD) hp

theorem solution_aux (f : ℝ → ℝ) (hf : Hyp f) : ∃ c : ℝ, ∀ x : ℝ, deriv f x = c := by
  by_cases hP : (P f).Nonempty
  · exfalso
    obtain ⟨p0, hp0⟩ := hP
    have hne : Nonempty (P f) := ⟨⟨p0, hp0⟩⟩
    have hcs : CompleteSpace (P f) := (P_closed f).completeSpace_coe
    have hF : ∀ i : Bool × ℕ,
        IsClosed (Subtype.val ⁻¹' A f (if i.1 then 1 else -1) i.2 : Set (P f)) :=
      fun i => (A_closed hf.1.continuous _ _).preimage continuous_subtype_val
    have hU : ⋃ i : Bool × ℕ,
        (Subtype.val ⁻¹' A f (if i.1 then 1 else -1) i.2 : Set (P f)) = univ := by
      rw [eq_univ_iff_forall]
      intro x
      have hd := (hf.1 x.1).hasDerivAt
      rcases lt_or_ge (deriv f x.1) 1 with h | h
      · obtain ⟨n, hn⟩ := mem_A (s := 1) (Or.inl rfl) hd (by linarith)
        exact mem_iUnion.2 ⟨(true, n), hn⟩
      · obtain ⟨n, hn⟩ := mem_A (s := -1) (Or.inr rfl) hd (by linarith)
        exact mem_iUnion.2 ⟨(false, n), hn⟩
    obtain ⟨⟨b, n⟩, ⟨x, hx⟩⟩ := nonempty_interior_of_iUnion_of_closed hF hU
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    have hr : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    refine core hf (s := if b then 1 else -1) (by cases b <;> simp) (n := n) (p := x.1)
      (ε := min ε (1 / (4 * ((n : ℝ) + 1)))) x.2 (lt_min hε hr) ?_ ?_
    · have h1 : min ε (1 / (4 * ((n : ℝ) + 1))) ≤ 1 / (4 * ((n : ℝ) + 1)) := min_le_right _ _
      have h2 : 1 / (4 * ((n : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) / 4 := by
        field_simp
      have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro y hyP hyb
      have hy : (⟨y, hyP⟩ : P f) ∈ Metric.ball x ε :=
        lt_of_lt_of_le (Metric.mem_ball.1 hyb) (min_le_left _ _)
      exact hball hy
  · rw [not_nonempty_iff_eq_empty] at hP
    have hall : ∀ x : ℝ, x ∈ D f 1 ∨ x ∈ D f (-1) := by
      intro x
      have hx : x ∉ P f := by rw [hP]; exact notMem_empty x
      exact (notMem_P_iff (Or.inl rfl)).1 hx
    by_cases h1 : (D f 1).Nonempty
    · obtain ⟨x0, hx0⟩ := h1
      have hsub : (univ : Set ℝ) ⊆ D f 1 :=
        IsPreconnected.subset_left_of_subset_union isOpen_interior isOpen_interior
          (D_disjoint f (Or.inl rfl)) (fun x _ => hall x) ⟨x0, mem_univ _, hx0⟩
          isPreconnected_univ
      exact ⟨1, fun x => D_sub (hsub (mem_univ x))⟩
    · rw [not_nonempty_iff_eq_empty] at h1
      refine ⟨-1, fun x => ?_⟩
      rcases hall x with h | h
      · rw [h1] at h
        exact absurd h (notMem_empty x)
      · exact D_sub h

end MO436591

theorem OMA.solution : type_of% @OMA.S_mo_436591.main :=
  fun f hd hm => MO436591.solution_aux f ⟨hd, hm⟩
