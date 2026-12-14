import OMAStatements.S_arxiv_2512_21154
import Mathlib


namespace OMA.Aux2512
open Set Filter Topology MeasureTheory
open OMA.S_arxiv_2512_21154

def T : Set Plane := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

def Mv (v : Plane) : ℝ := max (max 0 (-v.1)) (-v.2)

noncomputable def F (z : Coordinates) (j : Index) (q : Plane) : ℝ := dot (slope z j) q + Mv (slope z j)

/-- strict interior with margin -/
def Inn (δ : ℝ) (q : Plane) : Prop := δ ≤ q.1 ∧ δ ≤ q.2 ∧ q.1 + q.2 ≤ 1 - δ

end OMA.Aux2512

namespace OMA.Aux2512
open Set Filter Topology MeasureTheory
open OMA.S_arxiv_2512_21154

theorem sSup_T (v q : Plane) : sSup ((fun q' => dot v (q - q')) '' T) = dot v q + Mv v := by
  apply IsGreatest.csSup_eq
  constructor
  · simp only [Set.mem_image]
    unfold Mv
    rcases le_total (max 0 (-v.1)) (-v.2) with h | h
    · rw [max_eq_right h]
      exact ⟨(0, 1), by norm_num [T], by simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring⟩
    · rw [max_eq_left h]
      rcases le_total 0 (-v.1) with h' | h'
      · rw [max_eq_right h']
        exact ⟨(1, 0), by norm_num [T], by simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring⟩
      · rw [max_eq_left h']
        exact ⟨(0, 0), by norm_num [T], by simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring⟩
  · rintro _ ⟨q', ⟨h1, h2, h3⟩, rfl⟩
    have a1 : 0 ≤ Mv v := le_trans (le_max_left _ _) (le_max_left _ _)
    have a2 : -v.1 ≤ Mv v := le_trans (le_max_right _ _) (le_max_left _ _)
    have a3 : -v.2 ≤ Mv v := le_max_right _ _
    have b1 := mul_le_mul_of_nonneg_right a2 h1
    have b2 := mul_le_mul_of_nonneg_right a3 h2
    have b3 := mul_le_mul_of_nonneg_left h3 a1
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    nlinarith

theorem trop_eq (q : Plane) (hq : q ∈ interior T) (z : Coordinates) :
    tropical T z q = ⨅ j : Index, F z j q := by
  unfold tropical
  rw [if_pos hq]
  congr 1
  funext j
  exact sSup_T _ _

theorem trop_out (q : Plane) (hq : q ∉ interior T) (z : Coordinates) : tropical T z q = 0 := by
  unfold tropical
  rw [if_neg hq]

theorem F_meas (j : Index) (q : Plane) : Measurable (fun z : Coordinates => F z j q) := by
  unfold F dot Mv OMA.S_arxiv_2512_21154.slope
  fun_prop

theorem trop_meas (q : Plane) : Measurable (fun z : Coordinates => tropical T z q) := by
  by_cases hq : q ∈ interior T
  · have : (fun z => tropical T z q) = fun z => ⨅ j : Index, F z j q := funext (trop_eq q hq)
    rw [this]
    exact Measurable.iInf (fun j => F_meas j q)
  · have : (fun z => tropical T z q) = fun _ => (0 : ℝ) := funext (trop_out q hq)
    rw [this]
    exact measurable_const

theorem lattice_finite (z : Coordinates) (hz : 0 < z.1) (R : ℝ) :
    {j : Index | |(slope z j).1| ≤ R ∧ |(slope z j).2| ≤ R}.Finite := by
  set y := z.1 with hydef
  set x := z.2.1 with hxdef
  set t := z.2.2 with htdef
  have hy : 0 < Real.sqrt y := Real.sqrt_pos.2 hz
  have hyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hz.le
  set c := (1 - t ^ 2) / (1 + t ^ 2) with hc
  set s := 2 * t / (1 + t ^ 2) with hs
  have ht2 : (0:ℝ) < 1 + t ^ 2 := by positivity
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hs]; field_simp; ring
  have hc1 : |c| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  have hs1 : |s| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c]⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * R / Real.sqrt y + 2 * R * Real.sqrt y +
      2 * R / Real.sqrt y * |x| ≤ N := exists_nat_ge _
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply ((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_Icc (-(N : ℤ)) N)).subset
  rintro _ ⟨j, ⟨h1, h2⟩, rfl⟩
  set a := ((j.1.1 : ℝ) + (j.1.2 : ℝ) * x) / Real.sqrt y with ha
  set b := (j.1.2 : ℝ) * Real.sqrt y with hb
  have hv1 : (slope z j).1 = a * c - b * s := rfl
  have hv2 : (slope z j).2 = a * s + b * c := rfl
  have hR : 0 ≤ R := le_trans (abs_nonneg _) h1
  have ea : a = c * (slope z j).1 + s * (slope z j).2 := by
    rw [hv1, hv2]; linear_combination (-a) * hcs
  have eb : b = -s * (slope z j).1 + c * (slope z j).2 := by
    rw [hv1, hv2]; linear_combination (-b) * hcs
  have bnd : ∀ u w : ℝ, |u| ≤ 1 → |w| ≤ 1 →
      |u * (slope z j).1 + w * (slope z j).2| ≤ 2 * R := by
    intro u w hu hw
    calc |u * (slope z j).1 + w * (slope z j).2|
        ≤ |u| * |(slope z j).1| + |w| * |(slope z j).2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * R + 1 * R := by
          gcongr
      _ = 2 * R := by ring
  have hA : |a| ≤ 2 * R := ea ▸ bnd c s hc1 hs1
  have hB : |b| ≤ 2 * R := eb ▸ bnd (-s) c (by rwa [abs_neg]) hc1
  have hj2 : |(j.1.2 : ℝ)| ≤ 2 * R / Real.sqrt y := by
    rw [le_div_iff₀ hy]
    have : |b| = |(j.1.2 : ℝ)| * Real.sqrt y := by rw [hb, abs_mul, abs_of_pos hy]
    linarith
  have hj1e : (j.1.1 : ℝ) = a * Real.sqrt y - (j.1.2 : ℝ) * x := by
    rw [ha]; field_simp; ring
  have hj1 : |(j.1.1 : ℝ)| ≤ 2 * R * Real.sqrt y + 2 * R / Real.sqrt y * |x| := by
    rw [hj1e]
    calc |a * Real.sqrt y - (j.1.2 : ℝ) * x| ≤ |a| * Real.sqrt y + |(j.1.2 : ℝ)| * |x| := by
          rw [← abs_of_pos hy, ← abs_mul, ← abs_mul, abs_of_pos hy]; exact abs_sub _ _
      _ ≤ 2 * R * Real.sqrt y + 2 * R / Real.sqrt y * |x| := by
          gcongr
  have hpos1 : 0 ≤ 2 * R / Real.sqrt y := by positivity
  have hpos2 : 0 ≤ 2 * R * Real.sqrt y := by positivity
  have hpos3 : 0 ≤ 2 * R / Real.sqrt y * |x| := by positivity
  have k1 : |(j.1.1 : ℝ)| ≤ N := by linarith
  have k2 : |(j.1.2 : ℝ)| ≤ N := by linarith
  rw [abs_le] at k1 k2
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> [exact_mod_cast k1.1; exact_mod_cast k1.2;
    exact_mod_cast k2.1; exact_mod_cast k2.2]

theorem interior_T (q : Plane) : q ∈ interior T ↔ (0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1) := by
  constructor
  · intro hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨r, hr, hball⟩ := hq
    have mem : ∀ u : Plane, dist u q < r → u ∈ T := fun u hu => hball hu
    have d1 : dist (q.1 - r / 2, q.2) q < r := by
      rw [Prod.dist_eq]; simp [Real.dist_eq, abs_of_pos hr]; linarith
    have d2 : dist (q.1, q.2 - r / 2) q < r := by
      rw [Prod.dist_eq]; simp [Real.dist_eq, abs_of_pos hr]; linarith
    have d3 : dist (q.1 + r / 2, q.2) q < r := by
      rw [Prod.dist_eq]; simp [Real.dist_eq, abs_of_pos hr]; linarith
    obtain ⟨e1, _, _⟩ := mem _ d1
    obtain ⟨_, e2, _⟩ := mem _ d2
    obtain ⟨_, _, e3⟩ := mem _ d3
    simp only at e1 e2 e3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hopen : IsOpen {q : Plane | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1} := by
      apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
      apply IsOpen.inter (isOpen_lt continuous_const continuous_snd)
      exact isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    apply interior_maximal _ hopen ⟨h1, h2, h3⟩
    rintro u ⟨u1, u2, u3⟩
    exact ⟨u1.le, u2.le, u3.le⟩

end OMA.Aux2512





namespace OMA.Aux2512
open Set MeasureTheory
open OMA.S_arxiv_2512_21154

def alp (j1 j2 j1' j2' : ℝ) (a a' : Plane) (y x : ℝ) : ℝ :=
  ((j1 + j2 * x) * a.1 + j2 * y * a.2) - ((j1' + j2' * x) * a'.1 + j2' * y * a'.2)

def bet (j1 j2 j1' j2' : ℝ) (a a' : Plane) (y x : ℝ) : ℝ :=
  ((j1 + j2 * x) * a.2 - j2 * y * a.1) - ((j1' + j2' * x) * a'.2 - j2' * y * a'.1)

def Qf (j1 j2 j1' j2' : ℝ) (a a' : Plane) (y x t : ℝ) : ℝ :=
  (1 - t ^ 2) * alp j1 j2 j1' j2' a a' y x + 2 * t * bet j1 j2 j1' j2' a a' y x

lemma finite_roots (α β : ℝ) (h : ¬ (α = 0 ∧ β = 0)) :
    {t : ℝ | (1 - t ^ 2) * α + 2 * t * β = 0}.Finite := by
  set P : Polynomial ℝ := Polynomial.C (-α) * Polynomial.X ^ 2 + Polynomial.C (2 * β) * Polynomial.X
    + Polynomial.C α with hPdef
  have hev : ∀ t, P.eval t = (1 - t ^ 2) * α + 2 * t * β := by
    intro t
    simp only [hPdef, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hP : P ≠ 0 := by
    intro hP
    apply h
    have e0 := hev 0
    have e1 := hev 1
    rw [hP, Polynomial.eval_zero] at e0 e1
    constructor <;> nlinarith
  apply (Polynomial.finite_setOf_isRoot hP).subset
  intro t ht
  simp only [mem_setOf_eq] at ht ⊢
  rw [Polynomial.IsRoot.def, hev]
  exact ht

lemma sub_x (j1 j2 j1' j2' : ℝ) (a a' : Plane) (y : ℝ)
    (hc : ¬ (j1 * a.1 = j1' * a'.1 ∧ j1 * a.2 = j1' * a'.2 ∧ j2 * a.1 = j2' * a'.1 ∧
      j2 * a.2 = j2' * a'.2)) :
    {x | alp j1 j2 j1' j2' a a' y x = 0 ∧ bet j1 j2 j1' j2' a a' y x = 0}.Subsingleton := by
  intro x hx x' hx'
  by_contra hne
  have hd : x - x' ≠ 0 := sub_ne_zero.2 hne
  simp only [mem_setOf_eq, alp, bet] at hx hx'
  have c1 : j2 * a.1 = j2' * a'.1 := by
    have h0 : (x - x') * (j2 * a.1 - j2' * a'.1) = 0 := by linear_combination hx.1 - hx'.1
    have := (mul_eq_zero.1 h0).resolve_left hd
    linarith
  have c2 : j2 * a.2 = j2' * a'.2 := by
    have h0 : (x - x') * (j2 * a.2 - j2' * a'.2) = 0 := by linear_combination hx.2 - hx'.2
    have := (mul_eq_zero.1 h0).resolve_left hd
    linarith
  apply hc
  refine ⟨?_, ?_, c1, c2⟩
  · linear_combination hx.1 - x * c1 - y * c2
  · linear_combination hx.2 - x * c2 + y * c1

lemma null_Q (j1 j2 j1' j2' : ℝ) (a a' : Plane)
    (hc : ¬ (j1 * a.1 = j1' * a'.1 ∧ j1 * a.2 = j1' * a'.2 ∧ j2 * a.1 = j2' * a'.1 ∧
      j2 * a.2 = j2' * a'.2)) :
    volume {z : Coordinates | 0 < z.1 ∧ Qf j1 j2 j1' j2' a a' z.1 z.2.1 z.2.2 = 0} = 0 := by
  have hmeas3 : Measurable (fun z : Coordinates => Qf j1 j2 j1' j2' a a' z.1 z.2.1 z.2.2) := by
    unfold Qf alp bet; fun_prop
  have hmeas : ∀ y : ℝ, Measurable (fun w : ℝ × ℝ => Qf j1 j2 j1' j2' a a' y w.1 w.2) := by
    intro y; unfold Qf alp bet; fun_prop
  rw [Measure.volume_eq_prod, Measure.measure_prod_null]
  · refine Filter.Eventually.of_forall (fun y => ?_)
    show volume (Prod.mk y ⁻¹' {z : Coordinates | 0 < z.1 ∧
      Qf j1 j2 j1' j2' a a' z.1 z.2.1 z.2.2 = 0}) = 0
    by_cases hy : 0 < y
    · have hpre : Prod.mk y ⁻¹' {z : Coordinates | 0 < z.1 ∧
          Qf j1 j2 j1' j2' a a' z.1 z.2.1 z.2.2 = 0} =
          {w : ℝ × ℝ | Qf j1 j2 j1' j2' a a' y w.1 w.2 = 0} := by
        ext w; simp [hy]
      rw [hpre, Measure.volume_eq_prod, Measure.measure_prod_null]
      · rw [Filter.EventuallyEq, ae_iff]
        apply measure_mono_null _ ((sub_x j1 j2 j1' j2' a a' y hc).measure_zero volume)
        intro x hx
        simp only [mem_setOf_eq, Pi.zero_apply] at hx
        by_contra hab
        apply hx
        have hpre2 : Prod.mk x ⁻¹' {w : ℝ × ℝ | Qf j1 j2 j1' j2' a a' y w.1 w.2 = 0} =
            {t : ℝ | (1 - t ^ 2) * alp j1 j2 j1' j2' a a' y x +
              2 * t * bet j1 j2 j1' j2' a a' y x = 0} := by
          ext t; simp [Qf]
        rw [hpre2]
        exact (finite_roots _ _ hab).measure_zero volume
      · exact measurableSet_eq_fun (hmeas y) measurable_const
    · have hpre : Prod.mk y ⁻¹' {z : Coordinates | 0 < z.1 ∧
          Qf j1 j2 j1' j2' a a' z.1 z.2.1 z.2.2 = 0} = ∅ := by
        ext w; simp [hy]
      rw [hpre]; simp
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_eq_fun hmeas3 measurable_const)

lemma key (z : Coordinates) (j : Index) (a : Plane) (hy : 0 < z.1) :
    Real.sqrt z.1 * (1 + z.2.2 ^ 2) * dot (slope z j) a =
      (1 - z.2.2 ^ 2) * (((j.1.1 : ℝ) + (j.1.2 : ℝ) * z.2.1) * a.1 + (j.1.2 : ℝ) * z.1 * a.2) +
      2 * z.2.2 * (((j.1.1 : ℝ) + (j.1.2 : ℝ) * z.2.1) * a.2 - (j.1.2 : ℝ) * z.1 * a.1) := by
  have hs : 0 < Real.sqrt z.1 := Real.sqrt_pos.2 hy
  have hss : Real.sqrt z.1 * Real.sqrt z.1 = z.1 := Real.mul_self_sqrt hy.le
  have ht : 0 < 1 + z.2.2 ^ 2 := by positivity
  simp only [OMA.S_arxiv_2512_21154.slope, OMA.S_arxiv_2512_21154.dot]
  generalize hS : Real.sqrt z.1 = s at hs hss ⊢
  rw [← hss]
  field_simp
  ring

def av (p : Plane) : Fin 3 → Plane := ![p, (p.1 - 1, p.2), (p.1, p.2 - 1)]

lemma F_mem (z : Coordinates) (j : Index) (p : Plane) :
    ∃ k : Fin 3, F z j p = OMA.S_arxiv_2512_21154.dot (OMA.S_arxiv_2512_21154.slope z j) (av p k) := by
  simp only [F, Mv]
  rcases max_choice (max 0 (-(OMA.S_arxiv_2512_21154.slope z j).1))
      (-(OMA.S_arxiv_2512_21154.slope z j).2) with h | h <;> rw [h]
  · rcases max_choice 0 (-(OMA.S_arxiv_2512_21154.slope z j).1) with h' | h' <;> rw [h']
    · exact ⟨0, by simp [av]⟩
    · exact ⟨1, by simp [av, OMA.S_arxiv_2512_21154.dot]; ring⟩
  · exact ⟨2, by simp [av, OMA.S_arxiv_2512_21154.dot]; ring⟩

lemma lin_det (a a' : Plane) (u u' : ℝ) (e1 : u * a.1 = u' * a'.1) (e2 : u * a.2 = u' * a'.2)
    (hd : a.1 * a'.2 - a.2 * a'.1 ≠ 0) : u = 0 ∧ u' = 0 := by
  constructor
  · have h0 : u * (a.1 * a'.2 - a.2 * a'.1) = 0 := by linear_combination a'.2 * e1 - a'.1 * e2
    exact (mul_eq_zero.1 h0).resolve_right hd
  · have h0 : u' * (a.1 * a'.2 - a.2 * a'.1) = 0 := by linear_combination a.2 * e1 - a.1 * e2
    exact (mul_eq_zero.1 h0).resolve_right hd

lemma lin_same (a : Plane) (ha : a ≠ 0) (u u' : ℝ) (e1 : u * a.1 = u' * a.1)
    (e2 : u * a.2 = u' * a.2) : u = u' := by
  by_cases h1 : a.1 = 0
  · have h2 : a.2 ≠ 0 := by
      intro h2; exact ha (Prod.ext h1 h2)
    have h0 : (u - u') * a.2 = 0 := by linear_combination e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right h2)
  · have h0 : (u - u') * a.1 = 0 := by linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right h1)

lemma av_ne (p : Plane) (h1 : 0 < p.1) (h2 : 0 < p.2) (k : Fin 3) : av p k ≠ 0 := by
  intro h
  fin_cases k
  · have := congrArg Prod.fst h; simp [av] at this; linarith
  · have := congrArg Prod.snd h; simp [av] at this; linarith
  · have := congrArg Prod.fst h; simp [av] at this; linarith

lemma av_det (p : Plane) (h1 : 0 < p.1) (h2 : 0 < p.2) (h3 : p.1 + p.2 < 1) (k l : Fin 3)
    (hkl : k ≠ l) : (av p k).1 * (av p l).2 - (av p k).2 * (av p l).1 ≠ 0 := by
  fin_cases k <;> fin_cases l <;> simp [av] at hkl ⊢ <;> intro h <;> nlinarith

lemma cond (p : Plane) (h1 : 0 < p.1) (h2 : 0 < p.2) (h3 : p.1 + p.2 < 1) (j j' : Index)
    (hjj : j ≠ j') (k l : Fin 3) :
    ¬ ((j.1.1 : ℝ) * (av p k).1 = (j'.1.1 : ℝ) * (av p l).1 ∧
      (j.1.1 : ℝ) * (av p k).2 = (j'.1.1 : ℝ) * (av p l).2 ∧
      (j.1.2 : ℝ) * (av p k).1 = (j'.1.2 : ℝ) * (av p l).1 ∧
      (j.1.2 : ℝ) * (av p k).2 = (j'.1.2 : ℝ) * (av p l).2) := by
  rintro ⟨e1, e2, e3, e4⟩
  by_cases hkl : k = l
  · subst hkl
    have a1 := lin_same _ (av_ne p h1 h2 k) _ _ e1 e2
    have a2 := lin_same _ (av_ne p h1 h2 k) _ _ e3 e4
    apply hjj
    apply Subtype.ext
    exact Prod.ext (by exact_mod_cast a1) (by exact_mod_cast a2)
  · have hd := av_det p h1 h2 h3 k l hkl
    obtain ⟨b1, _⟩ := lin_det _ _ _ _ e1 e2 hd
    obtain ⟨b2, _⟩ := lin_det _ _ _ _ e3 e4 hd
    apply j.2
    exact Prod.ext (by exact_mod_cast b1) (by exact_mod_cast b2)

theorem tie_null (p : Plane) (h1 : 0 < p.1) (h2 : 0 < p.2) (h3 : p.1 + p.2 < 1) :
    latticeMeasure {z | ∃ j j' : Index, j ≠ j' ∧ F z j p = F z j' p} = 0 := by
  have hsub : {z | ∃ j j' : Index, j ≠ j' ∧ F z j p = F z j' p} ⊆
      ⋃ (j : Index) (j' : Index) (k : Fin 3) (l : Fin 3),
        {z : Coordinates | j ≠ j' ∧
          OMA.S_arxiv_2512_21154.dot (OMA.S_arxiv_2512_21154.slope z j) (av p k) =
          OMA.S_arxiv_2512_21154.dot (OMA.S_arxiv_2512_21154.slope z j') (av p l)} := by
    rintro z ⟨j, j', hne, he⟩
    obtain ⟨k, hk⟩ := F_mem z j p
    obtain ⟨l, hl⟩ := F_mem z j' p
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨j, j', k, l, hne, hk ▸ hl ▸ he⟩
  apply measure_mono_null hsub
  refine measure_iUnion_null (fun j => measure_iUnion_null (fun j' =>
    measure_iUnion_null (fun k => measure_iUnion_null (fun l => ?_))))
  by_cases hjj : j = j'
  · have : {z : Coordinates | j ≠ j' ∧
          OMA.S_arxiv_2512_21154.dot (OMA.S_arxiv_2512_21154.slope z j) (av p k) =
          OMA.S_arxiv_2512_21154.dot (OMA.S_arxiv_2512_21154.slope z j') (av p l)} = ∅ := by
      ext z; simp [hjj]
    rw [this]; simp
  apply withDensity_absolutelyContinuous
  have hdom : OMA.S_arxiv_2512_21154.domain ⊆ {z : Coordinates | 0 < z.1} := fun z hz => hz.2.1
  have hmo : MeasurableSet {z : Coordinates | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
  refine nonpos_iff_eq_zero.1 (le_trans (Measure.le_iff'.1 (Measure.restrict_mono_set volume hdom) _) ?_)
  rw [Measure.restrict_apply' hmo]
  refine le_of_eq (measure_mono_null ?_ (null_Q _ _ _ _ (av p k) (av p l) (cond p h1 h2 h3 j j' hjj k l)))
  rintro z ⟨⟨_, he⟩, hy⟩
  simp only [mem_ofPred_eq] at hy ⊢
  refine ⟨hy, ?_⟩
  have k1 := key z j (av p k) hy
  have k2 := key z j' (av p l) hy
  simp only [Qf, alp, bet]
  linear_combination -k1 + k2 + (Real.sqrt z.1 * (1 + z.2.2 ^ 2)) * he

end OMA.Aux2512


namespace OMA.Aux2512
open Set Filter Topology MeasureTheory
open OMA.S_arxiv_2512_21154

instance idxNonempty : Nonempty Index := ⟨⟨(1, 0), by simp⟩⟩

lemma F_eq (z : Coordinates) (j : Index) (q : Plane) :
    F z j q = dot (slope z j) q + Mv (slope z j) := rfl

lemma lb_core (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q v : Plane) (hq : Inn δ q) :
    δ * (|v.1| + |v.2|) ≤ 4 * (dot v q + Mv v) := by
  obtain ⟨hq1, hq2, hq3⟩ := hq
  set a0 := v.1 * q.1 + v.2 * q.2 with ha0
  have hM : dot v q + Mv v = max (max a0 (a0 - v.1)) (a0 - v.2) := by
    simp only [dot, Mv, ha0]
    rw [← max_add_add_left, ← max_add_add_left, add_zero, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [hM]
  set M := max (max a0 (a0 - v.1)) (a0 - v.2)
  have h0 : a0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1 : a0 - v.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : a0 - v.2 ≤ M := le_max_right _ _
  have hid : (1 - q.1 - q.2) * a0 + q.1 * (a0 - v.1) + q.2 * (a0 - v.2) = 0 := by
    rw [ha0]; ring
  have hMpos : 0 ≤ M := by nlinarith
  have l0 : -M ≤ δ * a0 := by nlinarith
  have l1 : -M ≤ δ * (a0 - v.1) := by nlinarith
  have l2 : -M ≤ δ * (a0 - v.2) := by nlinarith
  have e1 : δ * |v.1| ≤ 2 * M := by
    rcases abs_cases v.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have e2 : δ * |v.2| ≤ 2 * M := by
    rcases abs_cases v.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  nlinarith

lemma inn_mono {δ δ' : ℝ} (h : δ' ≤ δ) {q : Plane} (hq : Inn δ q) : Inn δ' q := by
  obtain ⟨a, b, c⟩ := hq; exact ⟨by linarith, by linarith, by linarith⟩

lemma F_nonneg (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : Coordinates) (j : Index) (q : Plane)
    (hq : Inn δ q) : 0 ≤ F z j q := by
  have := lb_core δ hδ0 hδ1 q (slope z j) hq
  have : 0 ≤ δ * (|(slope z j).1| + |(slope z j).2|) := by positivity
  rw [F_eq]; linarith

lemma F_cmp (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : Coordinates) (j : Index) (q q' : Plane)
    (hq' : Inn δ q') (D : ℝ) (hD1 : |q.1 - q'.1| ≤ D) (hD2 : |q.2 - q'.2| ≤ D) :
    F z j q ≤ (1 + 4 * D / δ) * F z j q' := by
  set v := slope z j
  have hlb := lb_core δ hδ0 hδ1 q' v hq'
  have hdiff : F z j q = F z j q' + (v.1 * (q.1 - q'.1) + v.2 * (q.2 - q'.2)) := by
    simp only [F_eq, dot, v]; ring
  have hb : v.1 * (q.1 - q'.1) + v.2 * (q.2 - q'.2) ≤ (|v.1| + |v.2|) * D := by
    have a1 : v.1 * (q.1 - q'.1) ≤ |v.1| * D := by
      calc v.1 * (q.1 - q'.1) ≤ |v.1 * (q.1 - q'.1)| := le_abs_self _
        _ = |v.1| * |q.1 - q'.1| := abs_mul _ _
        _ ≤ |v.1| * D := mul_le_mul_of_nonneg_left hD1 (abs_nonneg _)
    have a2 : v.2 * (q.2 - q'.2) ≤ |v.2| * D := by
      calc v.2 * (q.2 - q'.2) ≤ |v.2 * (q.2 - q'.2)| := le_abs_self _
        _ = |v.2| * |q.2 - q'.2| := abs_mul _ _
        _ ≤ |v.2| * D := mul_le_mul_of_nonneg_left hD2 (abs_nonneg _)
    nlinarith
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hD1
  have hF' : F z j q' = dot v q' + Mv v := rfl
  have key : (|v.1| + |v.2|) * D ≤ 4 * D / δ * F z j q' := by
    rw [hF', div_mul_eq_mul_div, le_div_iff₀ hδ0]
    nlinarith
  rw [hdiff]; nlinarith

/-- the infimum, as a function -/
noncomputable def tr (z : Coordinates) (q : Plane) : ℝ := ⨅ j : Index, F z j q

lemma tr_bdd (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : Coordinates) (q : Plane) (hq : Inn δ q) :
    BddBelow (Set.range fun j : Index => F z j q) :=
  ⟨0, by rintro _ ⟨j, rfl⟩; exact F_nonneg δ hδ0 hδ1 z j q hq⟩

lemma tr_nonneg (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : Coordinates) (q : Plane) (hq : Inn δ q) :
    0 ≤ tr z q :=
  le_ciInf (fun j => F_nonneg δ hδ0 hδ1 z j q hq)

lemma tr_cmp (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : Coordinates) (q q' : Plane)
    (hq : Inn δ q) (hq' : Inn δ q') (D : ℝ) (hD1 : |q.1 - q'.1| ≤ D) (hD2 : |q.2 - q'.2| ≤ D) :
    tr z q ≤ (1 + 4 * D / δ) * tr z q' := by
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hD1
  have hc : 0 ≤ 1 + 4 * D / δ := by positivity
  unfold tr
  rw [Real.mul_iInf_of_nonneg hc]
  apply le_ciInf
  intro j
  exact le_trans (ciInf_le (tr_bdd δ hδ0 hδ1 z q hq) j) (F_cmp δ hδ0 hδ1 z j q q' hq' D hD1 hD2)


def j1 : Index := ⟨(1, 0), by simp⟩

lemma local_affine (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : Coordinates) (p : Plane) (hp : Inn δ p)
    (hfin : ∀ R, {j : Index | |(slope z j).1| ≤ R ∧ |(slope z j).2| ≤ R}.Finite)
    (hnt : ∀ j j' : Index, j ≠ j' → F z j p ≠ F z j' p) :
    ∃ j0 : Index, ∃ r > 0, ∀ q : Plane, Inn (δ / 2) q → |q.1 - p.1| ≤ r → |q.2 - p.2| ≤ r →
      tr z q = F z j0 q := by
  set C := F z j1 p with hC
  set R := 4 * (C + 1) / δ with hR
  have hS := hfin R
  set S := {j : Index | |(slope z j).1| ≤ R ∧ |(slope z j).2| ≤ R}
  have hCnn : 0 ≤ C := F_nonneg δ hδ0 hδ1 z j1 p hp
  have hout : ∀ j, j ∉ S → C + 1 < F z j p := by
    intro j hj
    have hlb := lb_core δ hδ0 hδ1 p (slope z j) hp
    have : R < |(slope z j).1| + |(slope z j).2| := by
      simp only [S, Set.mem_setOf_eq, not_and_or, not_le] at hj
      rcases hj with h | h
      · linarith [abs_nonneg (slope z j).2]
      · linarith [abs_nonneg (slope z j).1]
    have h2 : 4 * (C + 1) < δ * (|(slope z j).1| + |(slope z j).2|) := by
      rw [hR, div_lt_iff₀ hδ0] at this; linarith
    rw [F_eq]; linarith
  have hj1 : j1 ∈ S := by
    have hlb := lb_core δ hδ0 hδ1 p (slope z j1) hp
    have hF : F z j1 p = dot (slope z j1) p + Mv (slope z j1) := rfl
    have : |(slope z j1).1| + |(slope z j1).2| ≤ R := by
      rw [hR, le_div_iff₀ hδ0]; rw [← hF, ← hC] at hlb; linarith
    exact ⟨by linarith [abs_nonneg (slope z j1).2], by linarith [abs_nonneg (slope z j1).1]⟩
  obtain ⟨j0, hj0S, hj0min⟩ := hS.toFinset.exists_min_image (fun j => F z j p)
    ⟨j1, hS.mem_toFinset.2 hj1⟩
  have hj0S' : j0 ∈ S := hS.mem_toFinset.1 hj0S
  have hj0C : F z j0 p ≤ C := hj0min j1 (hS.mem_toFinset.2 hj1)
  -- gap
  obtain ⟨g, hg0, hg1, hg⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ j, j ≠ j0 → F z j0 p + g ≤ F z j p := by
    set I := (hS.toFinset.erase j0).image (fun j => F z j p - F z j0 p)
    have hIpos : ∀ x ∈ I, 0 < x := by
      intro x hx
      simp only [I, Finset.mem_image, Finset.mem_erase] at hx
      obtain ⟨j, ⟨hne, hjS⟩, rfl⟩ := hx
      have h1 := hj0min j hjS
      have h2 := hnt j j0 hne
      have : F z j0 p < F z j p := lt_of_le_of_ne h1 (Ne.symm h2)
      linarith
    by_cases hI : I.Nonempty
    · refine ⟨min (I.min' hI) 1, lt_min ((Finset.lt_min'_iff _ _).2 hIpos) one_pos, min_le_right _ _, ?_⟩
      intro j hj
      by_cases hjS : j ∈ S
      · have hm : F z j p - F z j0 p ∈ I := by
          simp only [I, Finset.mem_image, Finset.mem_erase]
          exact ⟨j, ⟨hj, hS.mem_toFinset.2 hjS⟩, rfl⟩
        have := Finset.min'_le I _ hm
        have := min_le_left (I.min' hI) 1
        linarith
      · have := hout j hjS
        have := min_le_right (I.min' hI) 1
        linarith
    · refine ⟨1, one_pos, le_rfl, ?_⟩
      intro j hj
      by_cases hjS : j ∈ S
      · exfalso; apply hI
        refine ⟨F z j p - F z j0 p, ?_⟩
        simp only [I, Finset.mem_image, Finset.mem_erase]
        exact ⟨j, ⟨hj, hS.mem_toFinset.2 hjS⟩, rfl⟩
      · have := hout j hjS; linarith
  set F0 := F z j0 p with hF0
  have hF0nn : 0 ≤ F0 := F_nonneg δ hδ0 hδ1 z j0 p hp
  set c := min 1 (g / (3 * F0 + 3)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c * (3 * F0 + 3) ≤ g := by
    have := min_le_right 1 (g / (3 * F0 + 3))
    rw [← hc, le_div_iff₀ (by positivity)] at this; exact this
  refine ⟨j0, c * δ / 8, by positivity, ?_⟩
  intro q hq hq1 hq2
  have hδ2 : 0 < δ / 2 := by linarith
  have hδ2' : δ / 2 ≤ 1 := by linarith
  have hpi : Inn (δ / 2) p := inn_mono (by linarith) hp
  have hcc : 4 * (c * δ / 8) / (δ / 2) = c := by field_simp; ring
  have hjq : ∀ j, F z j0 q ≤ F z j q := by
    intro j
    by_cases hj : j = j0
    · rw [hj]
    have A := F_cmp (δ / 2) hδ2 hδ2' z j p q hq (c * δ / 8)
      (by rw [abs_sub_comm]; exact hq1) (by rw [abs_sub_comm]; exact hq2)
    have B := F_cmp (δ / 2) hδ2 hδ2' z j0 q p hpi (c * δ / 8) hq1 hq2
    rw [hcc] at A B
    have G := hg j hj
    have hFq : 0 ≤ F z j q := F_nonneg (δ / 2) hδ2 hδ2' z j q hq
    -- (1+c) F j q ≥ F0 + g, F j0 q ≤ (1+c) F0
    have key : (1 + c) * ((1 + c) * F0) ≤ F0 + g := by nlinarith
    have : (1 + c) * F z j0 q ≤ (1 + c) * F z j q := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  unfold tr
  exact le_antisymm (ciInf_le (tr_bdd (δ / 2) hδ2 hδ2' z q hq) j0) (le_ciInf hjq)

end OMA.Aux2512


namespace OMA.Aux2512
open Set Filter Topology MeasureTheory
open OMA.S_arxiv_2512_21154

lemma inn_interior (δ : ℝ) (hδ : 0 < δ) (q : Plane) (h : Inn δ q) : q ∈ interior T := by
  obtain ⟨a, b, c⟩ := h
  exact (interior_T q).2 ⟨by linarith, by linarith, by linarith⟩

lemma mass_eq (q : Plane) (hq : q ∈ interior T) :
    mass T 1 q = ∫⁻ z, ENNReal.ofReal (tr z q) ∂latticeMeasure := by
  unfold mass
  congr 1
  funext z
  rw [trop_eq q hq z, Real.rpow_one]
  rfl

lemma mass_out (q : Plane) (hq : q ∉ interior T) : mass T 1 q = 0 := by
  unfold mass
  simp [trop_out q hq]

lemma tr_meas (q : Plane) (hq : q ∈ interior T) : Measurable (fun z => tr z q) := by
  have := trop_meas q
  convert this using 1
  funext z
  rw [trop_eq q hq z]
  rfl

lemma mass_cmp (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q q' : Plane)
    (hq : Inn δ q) (hq' : Inn δ q') (D : ℝ) (hD1 : |q.1 - q'.1| ≤ D) (hD2 : |q.2 - q'.2| ≤ D) :
    mass T 1 q ≤ ENNReal.ofReal (1 + 4 * D / δ) * mass T 1 q' := by
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hD1
  rw [mass_eq q (inn_interior δ hδ0 q hq), mass_eq q' (inn_interior δ hδ0 q' hq'),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (tr_cmp δ hδ0 hδ1 z q q' hq hq' D hD1 hD2)

lemma A_cmp (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q q' : Plane)
    (hq : Inn δ q) (hq' : Inn δ q') (D : ℝ) (hD1 : |q.1 - q'.1| ≤ D) (hD2 : |q.2 - q'.2| ≤ D)
    (hfin : mass T 1 q' ≠ ⊤) :
    (mass T 1 q).toReal ≤ (1 + 4 * D / δ) * (mass T 1 q').toReal := by
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hD1
  have h := mass_cmp δ hδ0 hδ1 q q' hq hq' D hD1 hD2
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this

lemma integrable_tr (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : Plane) (hq : Inn δ q)
    (hfin : mass T 1 q ≠ ⊤) : Integrable (fun z => tr z q) latticeMeasure := by
  have hi := inn_interior δ hδ0 q hq
  have h0 : 0 ≤ᵐ[latticeMeasure] (fun z => tr z q) :=
    Eventually.of_forall (fun z => tr_nonneg δ hδ0 hδ1 z q hq)
  refine ⟨(tr_meas q hi).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h0, ← mass_eq q hi]
  exact lt_top_iff_ne_top.2 hfin

lemma A_eq (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : Plane) (hq : Inn δ q) :
    (mass T 1 q).toReal = ∫ z, tr z q ∂latticeMeasure := by
  have hi := inn_interior δ hδ0 q hq
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun z => tr_nonneg δ hδ0 hδ1 z q hq))
    (tr_meas q hi).aestronglyMeasurable, mass_eq q hi]

end OMA.Aux2512


namespace OMA.Aux2512
open Set Filter Topology MeasureTheory
open OMA.S_arxiv_2512_21154

def pp (p : Plane) (s : ℝ) : Plane := (p.1 + s, p.2)

lemma pp_inn (δ : ℝ) (p : Plane) (hp : Inn δ p) (s : ℝ) (hs : |s| ≤ δ / 2) : Inn (δ / 2) (pp p s) := by
  obtain ⟨a, b, c⟩ := hp
  have h1 := neg_abs_le s
  have h2 := le_abs_self s
  exact ⟨by simp only [pp]; linarith, by simp only [pp]; linarith, by simp only [pp]; linarith⟩

lemma domain_meas : MeasurableSet domain := by
  have : domain = {z : Coordinates | |z.2.1| ≤ 1 / 2} ∩ ({z | 0 < z.1} ∩
      ({z | 1 ≤ z.2.1 ^ 2 + z.1 ^ 2} ∩ {z | 0 ≤ z.2.2})) := by
    ext z; simp only [domain, mem_setOf_eq, mem_inter_iff]
  rw [this]
  refine MeasurableSet.inter (measurableSet_le (by fun_prop) (by fun_prop))
    (MeasurableSet.inter (measurableSet_lt (by fun_prop) (by fun_prop))
      (MeasurableSet.inter (measurableSet_le (by fun_prop) (by fun_prop))
        (measurableSet_le (by fun_prop) (by fun_prop))))

lemma ae_pos : ∀ᵐ z ∂latticeMeasure, 0 < z.1 := by
  have h1 : ∀ᵐ z ∂(volume.restrict domain), z ∈ domain := ae_restrict_mem domain_meas
  have h2 := (withDensity_absolutelyContinuous (volume.restrict domain)
    (fun z : Coordinates => ENNReal.ofReal (6 / (Real.pi ^ 2 * z.1 ^ 2 * (1 + z.2.2 ^ 2))))).ae_le h1
  unfold latticeMeasure
  filter_upwards [h2] with z hz
  exact hz.2.1

lemma little_o (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p : Plane) (hp : Inn δ p)
    (hfin : mass T 1 p ≠ ⊤)
    (htie : latticeMeasure {z | ∃ j j' : Index, j ≠ j' ∧ F z j p = F z j' p} = 0) :
    Tendsto (fun s => ∫ z, (2 * tr z p - tr z (pp p s) - tr z (pp p (-s))) / s ∂latticeMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have hδ2 : 0 < δ / 2 := by linarith
  have hδ2' : δ / 2 ≤ 1 := by linarith
  have hpi : Inn (δ / 2) p := inn_mono (by linarith) hp
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (δ / 2) := Ioo_mem_nhdsGT hδ2
  have hint := integrable_tr δ hδ0 hδ1 p hp hfin
  have hnt : ∀ᵐ z ∂latticeMeasure, ¬ ∃ j j' : Index, j ≠ j' ∧ F z j p = F z j' p := by
    rw [ae_iff]; simpa using htie
  have := tendsto_integral_filter_of_dominated_convergence (μ := latticeMeasure) (l := 𝓝[>] (0 : ℝ))
    (F := fun s z => (2 * tr z p - tr z (pp p s) - tr z (pp p (-s))) / s) (f := fun _ => (0 : ℝ))
    (fun z => 80 / δ * tr z p) ?_ ?_ (hint.const_mul _) ?_
  · simpa using this
  · filter_upwards [hev] with s hs
    have hs1 : |s| ≤ δ / 2 := by rw [abs_of_pos hs.1]; exact hs.2.le
    have hs2 : |-s| ≤ δ / 2 := by rw [abs_neg]; exact hs1
    have m1 := tr_meas (pp p s) (inn_interior _ hδ2 _ (pp_inn δ p hp s hs1))
    have m2 := tr_meas (pp p (-s)) (inn_interior _ hδ2 _ (pp_inn δ p hp (-s) hs2))
    have m0 := tr_meas p (inn_interior _ hδ0 _ hp)
    exact (((m0.const_mul 2).sub m1).sub m2).div_const s |>.aestronglyMeasurable
  · filter_upwards [hev] with s hs
    refine Eventually.of_forall (fun z => ?_)
    have hs0 := hs.1
    have hs1 : |s| ≤ δ / 2 := by rw [abs_of_pos hs.1]; exact hs.2.le
    have hs2 : |-s| ≤ δ / 2 := by rw [abs_neg]; exact hs1
    have i1 := pp_inn δ p hp s hs1
    have i2 := pp_inn δ p hp (-s) hs2
    have e1 : |(pp p s).1 - p.1| ≤ s := by simp only [pp]; rw [add_sub_cancel_left, abs_of_pos hs0]
    have e2 : |(pp p s).2 - p.2| ≤ s := by simp only [pp, sub_self, abs_zero]; exact hs0.le
    have e3 : |(pp p (-s)).1 - p.1| ≤ s := by
      simp only [pp]; rw [add_sub_cancel_left, abs_neg, abs_of_pos hs0]
    have e4 : |(pp p (-s)).2 - p.2| ≤ s := by simp only [pp, sub_self, abs_zero]; exact hs0.le
    have f1 := e1; have f2 := e2; have f3 := e3; have f4 := e4
    rw [abs_sub_comm] at f1 f2 f3 f4
    have hc : 4 * s / (δ / 2) = 8 * s / δ := by field_simp; ring
    have a1 := tr_cmp (δ / 2) hδ2 hδ2' z _ _ i1 hpi s e1 e2
    have a2 := tr_cmp (δ / 2) hδ2 hδ2' z _ _ hpi i1 s f1 f2
    have a3 := tr_cmp (δ / 2) hδ2 hδ2' z _ _ i2 hpi s e3 e4
    have a4 := tr_cmp (δ / 2) hδ2 hδ2' z _ _ hpi i2 s f3 f4
    rw [hc] at a1 a2 a3 a4
    have t0 := tr_nonneg (δ / 2) hδ2 hδ2' z p hpi
    have t1 := tr_nonneg (δ / 2) hδ2 hδ2' z _ i1
    have t2 := tr_nonneg (δ / 2) hδ2 hδ2' z _ i2
    set c := 8 * s / δ with hcdef
    have hc0 : 0 ≤ c := by positivity
    have hc4 : c ≤ 4 := by rw [hcdef, div_le_iff₀ hδ0]; linarith [hs.2]
    set a := tr z (pp p s)
    set b := tr z (pp p (-s))
    set u := tr z p
    have up : 2 * u - a - b ≤ 10 * c * u := by nlinarith
    have lo : -(2 * c * u) ≤ 2 * u - a - b := by nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_le]
    have : 10 * c * u = 80 / δ * u * s := by rw [hcdef]; field_simp; ring
    constructor <;> nlinarith
  · filter_upwards [ae_pos, hnt] with z hz hnz
    push Not at hnz
    obtain ⟨j0, r, hr, hloc⟩ := local_affine δ hδ0 hδ1 z p hp (lattice_finite z hz)
      (fun j j' hjj => hnz j j' hjj)
    apply tendsto_const_nhds.congr'
    have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min r (δ / 2)) := Ioo_mem_nhdsGT (lt_min hr hδ2)
    filter_upwards [hev2] with s hs
    have hs0 := hs.1
    have hsr : s ≤ r := le_trans hs.2.le (min_le_left _ _)
    have hsd : s ≤ δ / 2 := le_trans hs.2.le (min_le_right _ _)
    have hs1 : |s| ≤ δ / 2 := by rw [abs_of_pos hs0]; exact hsd
    have hs2 : |-s| ≤ δ / 2 := by rw [abs_neg]; exact hs1
    have q1 := hloc (pp p s) (pp_inn δ p hp s hs1)
      (by simp only [pp]; rw [add_sub_cancel_left, abs_of_pos hs0]; exact hsr)
      (by simp only [pp, sub_self, abs_zero]; exact hr.le)
    have q2 := hloc (pp p (-s)) (pp_inn δ p hp (-s) hs2)
      (by simp only [pp]; rw [add_sub_cancel_left, abs_neg, abs_of_pos hs0]; exact hsr)
      (by simp only [pp, sub_self, abs_zero]; exact hr.le)
    have q0 := hloc p hpi (by simp [hr.le]) (by simp [hr.le])
    rw [q1, q2, q0]
    simp only [F, dot, pp]
    ring_nf

end OMA.Aux2512



namespace OMA.Aux2512
open Set Filter Topology MeasureTheory
open OMA.S_arxiv_2512_21154

lemma inn_T (δ : ℝ) (hδ : 0 < δ) (q : Plane) (h : Inn δ q) : q ∈ T := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

lemma T_compact : IsCompact T := by
  have hb : T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro q ⟨a, b, c⟩
    exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hb
  have : T = {q : Plane | 0 ≤ q.1} ∩ ({q | 0 ≤ q.2} ∩ {q | q.1 + q.2 ≤ 1}) := rfl
  rw [this]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

lemma T_convex : Convex ℝ T := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith

lemma T_int : (interior T).Nonempty :=
  ⟨((1 : ℝ) / 4, (1 : ℝ) / 4), (interior_T _).2 ⟨by norm_num, by norm_num, by norm_num⟩⟩

lemma ellipse_bdd (E : Set Plane) (hE : IsEllipse E) : ∃ R : ℝ, ∀ e ∈ E, ‖e‖ ≤ R := by
  obtain ⟨p, a, b, _, rfl⟩ := hE
  refine ⟨‖p‖ + ‖a‖ + ‖b‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
  have h1 : |z.1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.2, sq_nonneg (z.1 + 1), sq_nonneg (z.1 - 1)]
  have h2 : |z.2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg (z.2 + 1), sq_nonneg (z.2 - 1)]
  calc ‖p + z.1 • a + z.2 • b‖ ≤ ‖p‖ + ‖z.1 • a‖ + ‖z.2 • b‖ := norm_add₃_le
    _ ≤ ‖p‖ + ‖a‖ + ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_of_le_one_left (norm_nonneg a) h1
      have := mul_le_of_le_one_left (norm_nonneg b) h2
      linarith

theorem final (H : ∀ (Ω : Set Plane) (h : ℝ), IsCompact Ω → Convex ℝ Ω →
    (interior Ω).Nonempty → 0 < h →
    ∃ p ∈ Ω, mass Ω h p ≠ ⊤ ∧ (∀ q ∈ Ω, mass Ω h q ≤ mass Ω h p) ∧
      (∀ q ∈ Ω, average Ω h q = average Ω h p → q = p) ∧
      ∃ E : Set Plane, IsEllipse E ∧
        Tendsto (fun t =>
          Metric.hausdorffEDist (rescaledLevel Ω h p (average Ω h p) t) E)
          (𝓝[<] (average Ω h p)) (𝓝 0)) : False := by
  obtain ⟨p, hpT, hfin, hmax, huniq, E, hE, hlim⟩ := H T 1 T_compact T_convex T_int one_pos
  have avg_eq : ∀ q, average T 1 q = (mass T 1 q).toReal := by
    intro q; simp [OMA.S_arxiv_2512_21154.average]
  -- p is interior
  have hpi : p ∈ interior T := by
    by_contra hpi
    have h0 : mass T 1 p = 0 := mass_out p hpi
    have hz : ∀ q ∈ T, q = p := by
      intro q hq
      apply huniq q hq
      have : mass T 1 q = 0 := le_antisymm (h0 ▸ hmax q hq) bot_le
      rw [avg_eq, avg_eq, this, h0]
    have e1 := hz ((0 : ℝ), (0 : ℝ)) ⟨le_rfl, le_rfl, by norm_num⟩
    have e2 := hz ((1 : ℝ), (0 : ℝ)) ⟨by norm_num, le_rfl, by norm_num⟩
    have := congrArg Prod.fst (e1.trans e2.symm)
    norm_num at this
  obtain ⟨hp1, hp2, hp3⟩ := (interior_T p).1 hpi
  set δ := min (min p.1 p.2) (1 - p.1 - p.2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hp1 hp2) (by linarith)
  have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
  have hp : Inn δ p := ⟨le_trans (min_le_left _ _) (min_le_left _ _),
    le_trans (min_le_left _ _) (min_le_right _ _), by linarith [min_le_right (min p.1 p.2) (1 - p.1 - p.2)]⟩
  have hδ2 : 0 < δ / 2 := by linarith
  have hδ2' : δ / 2 ≤ 1 := by linarith
  set A : Plane → ℝ := fun q => (mass T 1 q).toReal with hA
  have hAle : ∀ q ∈ T, A q ≤ A p := fun q hq => ENNReal.toReal_mono hfin (hmax q hq)
  have hqfin : ∀ q ∈ T, mass T 1 q ≠ ⊤ := fun q hq => ne_top_of_le_ne_top hfin (hmax q hq)
  have hpp0 : pp p 0 = p := by simp [pp]
  have ppin : ∀ s, |s| ≤ δ / 2 → Inn (δ / 2) (pp p s) := fun s hs => pp_inn δ p hp s hs
  -- little o
  have lo := little_o δ hδ0 hδ1 p hp hfin (tie_null p hp1 hp2 hp3)
  have hg : Tendsto (fun s => (2 * A p - A (pp p s) - A (pp p (-s))) / s) (𝓝[>] 0) (𝓝 0) := by
    apply lo.congr'
    filter_upwards [Ioo_mem_nhdsGT hδ2] with s hs
    have hs1 : |s| ≤ δ / 2 := by rw [abs_of_pos hs.1]; exact hs.2.le
    have hs2 : |-s| ≤ δ / 2 := by rw [abs_neg]; exact hs1
    have i1 := ppin s hs1
    have i2 := ppin (-s) hs2
    have I0 := integrable_tr δ hδ0 hδ1 p hp hfin
    have I1 := integrable_tr (δ / 2) hδ2 hδ2' _ i1 (hqfin _ (inn_T _ hδ2 _ i1))
    have I2 := integrable_tr (δ / 2) hδ2 hδ2' _ i2 (hqfin _ (inn_T _ hδ2 _ i2))
    rw [integral_div, integral_sub (f := fun z => 2 * tr z p - tr z (pp p s))
      (g := fun z => tr z (pp p (-s))) ((I0.const_mul 2).sub I1) I2,
      integral_sub (f := fun z => 2 * tr z p) (g := fun z => tr z (pp p s)) (I0.const_mul 2) I1,
      integral_const_mul]
    simp only [hA]
    rw [A_eq δ hδ0 hδ1 p hp, A_eq (δ / 2) hδ2 hδ2' _ i1, A_eq (δ / 2) hδ2 hδ2' _ i2]
  -- Lipschitz continuity along the ray
  have hlip : ∀ s s', s ∈ Icc (0 : ℝ) (δ / 2) → s' ∈ Icc (0 : ℝ) (δ / 2) →
      |A (pp p s) - A (pp p s')| ≤ 8 * A p / δ * |s - s'| := by
    have one : ∀ s s', s ∈ Icc (0 : ℝ) (δ / 2) → s' ∈ Icc (0 : ℝ) (δ / 2) →
        A (pp p s) - A (pp p s') ≤ 8 * A p / δ * |s - s'| := by
      intro s s' hs hs'
      have hs1 : |s| ≤ δ / 2 := by rw [abs_of_nonneg hs.1]; exact hs.2
      have hs1' : |s'| ≤ δ / 2 := by rw [abs_of_nonneg hs'.1]; exact hs'.2
      have i1 := ppin s hs1
      have i2 := ppin s' hs1'
      have c := A_cmp (δ / 2) hδ2 hδ2' _ _ i1 i2 |s - s'|
        (by simp only [pp]; rw [add_sub_add_left_eq_sub]) (by simp [pp])
        (hqfin _ (inn_T _ hδ2 _ i2))
      have hle := hAle _ (inn_T _ hδ2 _ i2)
      have hnn : 0 ≤ A (pp p s') := ENNReal.toReal_nonneg
      have : 4 * |s - s'| / (δ / 2) = 8 * |s - s'| / δ := by field_simp; ring
      rw [this] at c
      have h8 : 8 * |s - s'| / δ * A (pp p s') ≤ 8 * |s - s'| / δ * A p :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have : 8 * A p / δ * |s - s'| = 8 * |s - s'| / δ * A p := by ring
      simp only [hA] at c h8 this ⊢
      nlinarith
    intro s s' hs hs'
    rw [abs_le]
    constructor
    · have := one s' s hs' hs; rw [abs_sub_comm] at this; linarith
    · exact one s s' hs hs'
  have hcont : ContinuousOn (fun s => A (pp p s)) (Icc 0 (δ / 2)) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / (8 * A p / δ + 1), by positivity, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    have hL : 0 ≤ 8 * A p / δ := by have : 0 ≤ A p := ENNReal.toReal_nonneg; positivity
    calc |A (pp p a) - A (pp p b)| ≤ 8 * A p / δ * |a - b| := hlip a b ha hb
      _ ≤ (8 * A p / δ + 1) * |a - b| := by nlinarith [abs_nonneg (a - b)]
      _ < (8 * A p / δ + 1) * (ε / (8 * A p / δ + 1)) := by gcongr
      _ = ε := by rw [mul_comm, div_mul_cancel₀]; positivity
  -- bounds
  obtain ⟨R, hR⟩ := ellipse_bdd E hE
  set K := |p.1| + |R| + 2 with hK
  have hK0 : 0 < K := by positivity
  have hev := hg.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / K by positivity))
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and (Ioo_mem_nhdsGT hδ2))
  have hu0 : 0 < u := hu
  set s1 := u / 2 with hs1
  have hs1u : s1 ∈ Ioo 0 u := ⟨by positivity, by linarith⟩
  have hs1d : s1 < δ / 2 := ((hus hs1u).2).2
  have hs1abs : |s1| ≤ δ / 2 := by rw [abs_of_pos hs1u.1]; exact hs1d.le
  set m := average T 1 p with hm
  have hmA : m = A p := avg_eq p
  have ht1 : A (pp p s1) < m := by
    rw [hmA]
    refine lt_of_le_of_ne (hAle _ (inn_T _ hδ2 _ (ppin s1 hs1abs))) (fun h => ?_)
    have := huniq _ (inn_T _ hδ2 _ (ppin s1 hs1abs)) (by rw [avg_eq, hmA]; exact h)
    have := congrArg Prod.fst this
    simp only [pp] at this
    linarith [hs1u.1]
  have hbig : ∀ᶠ t in 𝓝[<] m,
      1 ≤ Metric.hausdorffEDist (rescaledLevel T 1 p m t) E := by
    filter_upwards [Ioo_mem_nhdsLT ht1] with t ht
    have hcont' : ContinuousOn (fun s => A (pp p s)) (Icc 0 s1) :=
      hcont.mono (Icc_subset_Icc le_rfl hs1d.le)
    have hmem : t ∈ Icc (A (pp p s1)) (A (pp p 0)) := by
      rw [hpp0, ← hmA]; exact ⟨ht.1.le, ht.2.le⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc' hs1u.1.le hcont' hmem
    have hs0 : 0 < s := by
      rcases hs.1.lt_or_eq with h | h
      · exact h
      · exfalso; simp only at hst; rw [← h, hpp0] at hst; rw [hmA] at ht; linarith [ht.2]
    have hsu : s ∈ Ioo 0 u := ⟨hs0, lt_of_le_of_lt hs.2 hs1u.2⟩
    have hgs := ((hus hsu).1)
    have hsabs : |s| ≤ δ / 2 := by rw [abs_of_pos hs0]; linarith [hs.2]
    have hsabs' : |-s| ≤ δ / 2 := by rw [abs_neg]; exact hsabs
    have hneg := hAle _ (inn_T _ hδ2 _ (ppin (-s) hsabs'))
    have hmt : 0 < m - t := by linarith [ht.2]
    -- (m - t)/s < 1/K
    have hratio : (m - t) / s < 1 / K := by
      have : (m - t) / s ≤ (2 * A p - A (pp p s) - A (pp p (-s))) / s := by
        apply div_le_div_of_nonneg_right _ hs0.le
        rw [hmA] at ⊢; simp only at hst; rw [hst]; linarith
      linarith
    have hK2 : K < s / (m - t) := by
      rw [div_lt_div_iff₀ hs0 hK0] at hratio
      rw [lt_div_iff₀ hmt]; linarith
    set x : Plane := (m - t)⁻¹ • (pp p s - p) + p with hx
    have hxmem : x ∈ rescaledLevel T 1 p m t := by
      refine ⟨pp p s, ⟨inn_T _ hδ2 _ (ppin s hsabs), ?_⟩, rfl⟩
      rw [avg_eq]; exact hst
    have hx1 : x.1 = s / (m - t) + p.1 := by
      simp only [hx, pp, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp; ring
    refine le_trans ?_ (Metric.infEDist_le_hausdorffEDist_of_mem hxmem)
    rw [Metric.le_infEDist]
    intro e he
    rw [edist_dist, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have he1 : |e.1| ≤ |R| := by
      have := le_trans (norm_fst_le e) (hR e he)
      rw [Real.norm_eq_abs] at this; linarith [le_abs_self R]
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_left _ _)
    rw [Real.dist_eq, hx1]
    have := abs_sub_abs_le_abs_sub (s / (m - t) + p.1) e.1
    have h3 : s / (m - t) - |p.1| ≤ |s / (m - t) + p.1| := by
      have := neg_abs_le p.1
      calc s / (m - t) - |p.1| ≤ s / (m - t) + p.1 := by linarith
        _ ≤ _ := le_abs_self _
    linarith
  have hsmall : ∀ᶠ t in 𝓝[<] m, Metric.hausdorffEDist (rescaledLevel T 1 p m t) E < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨t, h1, h2⟩ := (hbig.and hsmall).exists
  exact absurd h2 (not_lt.2 h1)

end OMA.Aux2512

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_21154.main) := fun H => OMA.Aux2512.final H
