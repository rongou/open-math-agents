import OMAStatements.S_oeis_a399714
import Mathlib

/-!
The change of letters z=x+y identifies admissible words with nonempty
compositions. The derivation becomes insertion of a part in every position
minus merging that part with each existing part. Prefix deletion gives a
locally nilpotent operator with scalar commutators, proving regularity of
successive singleton operators. Computing their graded quotient dimensions
and removing the unique singleton from each positive degree yields the
stated Euler-product coefficients.

The harmonic-product setting goes back to Hoffman and Tanaka. All the
operator identities and dimension counts used here are proved below.
-/


namespace OMA.A399714Composition

abbrev q0 := List ℕ →₀ ℚ

noncomputable abbrev q1 (w : List ℕ) : q0 := Finsupp.single w 1

noncomputable def q2 (f : List ℕ → q0) : q0 →ₗ[ℚ] q0 :=
  Finsupp.lsum ℚ (fun w => (LinearMap.id (R := ℚ) (M := ℚ)).smulRight (f w))

noncomputable def q3 (a : ℕ) : q0 →ₗ[ℚ] q0 :=
  Finsupp.lmapDomain ℚ ℚ (List.cons a)

noncomputable def q4 (r : ℕ) : List ℕ → q0
  | [] => -q1 [r]
  | a :: w => q3 a (q4 r w) + q1 ((a + r + 1) :: w) - q1 (r :: a :: w)

noncomputable def q5 (r : ℕ) : q0 →ₗ[ℚ] q0 := q2 (q4 r)

@[simp]
theorem q6 (f : List ℕ → q0) (w : List ℕ) : q2 f (q1 w) = f w := by
  simp [q2]

@[simp]
theorem q7 (a : ℕ) (w : List ℕ) : q3 a (q1 w) = q1 (a :: w) := by
  simp [q3]

@[simp]
theorem q8 (r : ℕ) (w : List ℕ) : q5 r (Finsupp.single w 1) = q4 r w :=
  q6 _ _

theorem q9 {f g : q0 →ₗ[ℚ] q0} (h : ∀ w, f (q1 w) = g (q1 w)) : f = g := by
  apply Finsupp.lhom_ext
  intro w c
  have he : Finsupp.single w c = c • q1 w := by simp [Finsupp.smul_single]
  rw [he, map_smul, map_smul, h]

noncomputable def q10 (d : ℕ) : ℕ → List ℕ → q0
  | 0, w => if d = 0 then q1 w else 0
  | _ + 1, [] => 0
  | k + 1, a :: w => if a + 1 ≤ d then q10 (d - (a + 1)) k w else 0

noncomputable def q11 (d k : ℕ) : q0 →ₗ[ℚ] q0 := q2 (q10 d k)

theorem q12 (d k : ℕ) (w : List ℕ) : q11 d k (q1 w) = q10 d k w :=
  q6 _ _

theorem q13 (d : ℕ) (x : q0) : q11 d 0 x = if d = 0 then x else 0 := by
  by_cases h : d = 0
  · have hc : q11 d 0 = LinearMap.id := q9 (by simp [q12, q10, h])
    rw [hc, if_pos h]
    rfl
  · have hc : q11 d 0 = 0 := q9 (by simp [q12, q10, h])
    simp [hc, h]

theorem q14 (d k a : ℕ) (x : q0) :
    q11 d (k+1) (q3 a x) = if a + 1 ≤ d then q11 (d - (a+1)) k x else 0 := by
  by_cases h : a+1 ≤ d
  · have hc : (q11 d (k+1)).comp (q3 a) = q11 (d - (a+1)) k :=
      q9 (by simp [q12, q10, h])
    simpa [h] using LinearMap.congr_fun hc x
  · have hc : (q11 d (k+1)).comp (q3 a) = 0 :=
      q9 (by simp [q12, q10, h])
    simpa [h] using LinearMap.congr_fun hc x

@[simp] theorem cut_nil (d k : ℕ) : q11 d (k+1) (q1 []) = 0 := by
  rw [q12, q10]

theorem q15 (d k a : ℕ) (w : List ℕ) :
    q11 d (k+1) (q1 (a :: w)) =
      if a+1 ≤ d then q11 (d - (a+1)) k (q1 w) else 0 := by
  rw [← q7, q14]

theorem q16 (d k r : ℕ) (w : List ℕ) :
    q11 d k (q5 r (q1 w)) - q5 r (q11 d k (q1 w)) =
      (if r + 1 ≤ d then (k : ℚ) •
        (q11 (d - (r + 1)) k (q1 w) - q11 (d - (r + 1)) (k - 1) (q1 w)) else 0) := by
  induction k generalizing d w with
  | zero => by_cases hd : d = 0 <;> simp [q13, hd]
  | succ k ih =>
    cases w with
    | nil =>
      rw [q8, q4, map_neg, q15, cut_nil, map_zero, sub_zero]
      cases k with
      | zero => by_cases h : r+1 ≤ d <;> simp [h]
      | succ k => by_cases h : r+1 ≤ d <;> simp [h]
    | cons a w =>
      have expand :
          q11 d (k+1) (q5 r (q1 (a :: w))) - q5 r (q11 d (k+1) (q1 (a :: w))) =
          (if a+1 ≤ d then
            q11 (d-(a+1)) k (q5 r (q1 w)) - q5 r (q11 (d-(a+1)) k (q1 w))
            else 0) +
          q11 d (k+1) (q1 ((a+r+1) :: w)) -
          q11 d (k+1) (q1 (r :: a :: w)) := by
        rw [q8, q4, map_sub, map_add, q14, q15 d k a w, ← q8]
        by_cases h : a+1 ≤ d <;> simp only [h, if_true, if_false, map_zero, zero_sub, sub_zero] <;> abel
      rw [expand, ih, q15 d k (a+r+1), q15 d k r]
      by_cases hr : r+1 ≤ d
      · rw [if_pos hr, if_pos hr, q15 (d-(r+1)) k a w]
        by_cases hm : a+r+1+1 ≤ d
        · have ha : a+1 ≤ d := by omega
          have hr' : r+1 ≤ d-(a+1) := by omega
          have ha' : a+1 ≤ d-(r+1) := by omega
          have he : d-(a+r+1+1) = d-(r+1)-(a+1) := by omega
          have he' : d-(a+1)-(r+1) = d-(r+1)-(a+1) := by omega
          rw [if_pos ha, if_pos hr', if_pos hm, if_pos ha', he, he']
          cases k with
          | zero => simp
          | succ k =>
            simp only [q15 (d-(r+1)) k a w, if_pos ha', Nat.add_sub_cancel, Nat.cast_succ]
            module
        · have hr' : ¬r+1 ≤ d-(a+1) := by omega
          have ha' : ¬a+1 ≤ d-(r+1) := by omega
          rw [if_neg hr', if_neg hm, if_neg ha']
          simp only [ite_self, zero_add]
          cases k with
          | zero => simp
          | succ k => simp [q15, ha']
      · have hr' : ¬r+1 ≤ d-(a+1) := by omega
        have hm : ¬a+r+1+1 ≤ d := by omega
        simp [hr, hr', hm]

theorem q17 (d k r : ℕ) (x : q0) :
    q11 d k (q5 r x) - q5 r (q11 d k x) =
      (if r + 1 ≤ d then (k : ℚ) •
        (q11 (d - (r + 1)) k x - q11 (d - (r + 1)) (k - 1) x) else 0) := by
  have he : (q11 d k).comp (q5 r) - (q5 r).comp (q11 d k) =
      if r + 1 ≤ d then (k : ℚ) •
        (q11 (d - (r + 1)) k - q11 (d - (r + 1)) (k - 1)) else 0 := by
    apply q9
    intro w
    by_cases h : r+1 ≤ d <;>
      simpa [h, LinearMap.sub_apply] using q16 d k r w
  by_cases h : r+1 ≤ d <;>
    simpa [h, LinearMap.sub_apply] using LinearMap.congr_fun he x

theorem q18 {d k : ℕ} (h : d < k) (x : q0) : q11 d k x = 0 := by
  suffices q11 d k = 0 by simp [this]
  apply q9
  intro w
  induction k generalizing d w with
  | zero => omega
  | succ k ih =>
    cases w with
    | nil => simp
    | cons a w =>
      rw [q15]
      by_cases ha : a+1 ≤ d
      · rw [if_pos ha, ih (by omega)] <;> simp
      · simp [ha]

noncomputable def q19 (d : ℕ) : q0 →ₗ[ℚ] q0 :=
  -∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℚ)⁻¹ • q11 d (k + 1)

theorem q20 (d r : ℕ) (x : q0) :
    q19 d (q5 r x) - q5 r (q19 d x) = if d = r + 1 then x else 0 := by
  have hcalc :
      q19 d (q5 r x) - q5 r (q19 d x) =
        -∑ k ∈ Finset.range d, ((k+1 : ℕ) : ℚ)⁻¹ •
          (q11 d (k+1) (q5 r x) - q5 r (q11 d (k+1) x)) := by
    simp only [q19, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_neg, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hcalc]
  by_cases h : r+1 ≤ d
  · have he : d - (r+1) < d := by omega
    simp only [q17, h, if_true, Nat.add_sub_cancel, ← mul_smul]
    have hh (k : ℕ) : (((k+1 : ℕ) : ℚ)⁻¹ * ((k+1 : ℕ) : ℚ)) = 1 := by
      exact inv_mul_cancel₀ (by positivity)
    simp only [hh, one_smul]
    rw [Finset.sum_range_sub (fun k => q11 (d - (r + 1)) k x) d,
      q18 he, zero_sub, neg_neg, q13]
    by_cases hEq : d = r + 1
    · simp [hEq]
    · have hNe : d - (r+1) ≠ 0 := by omega
      simp [hEq, hNe]
  · have hn : d ≠ r+1 := by omega
    simp [q17, h, hn]

theorem q21 (r a : ℕ) (x : q0) :
    q5 r (q3 a x) = q3 a (q5 r x) + q3 (a+r+1) x - q3 r (q3 a x) := by
  have h : (q5 r).comp (q3 a) =
      (q3 a).comp (q5 r) + q3 (a+r+1) - (q3 r).comp (q3 a) := by
    apply q9
    intro w
    simp [LinearMap.add_apply, LinearMap.sub_apply, q4]
  exact LinearMap.congr_fun h x

theorem q22 (r s : ℕ) (x : q0) : q5 r (q5 s x) = q5 s (q5 r x) := by
  have h : (q5 r).comp (q5 s) = (q5 s).comp (q5 r) := by
    apply q9
    intro w
    change q5 r (q5 s (q1 w)) = q5 s (q5 r (q1 w))
    induction w with
    | nil =>
      simp only [q8, q4, map_neg, map_sub, map_add, q7]
      rw [show s+r+1=r+s+1 by omega]
      abel
    | cons a w ih =>
      rw [← q7]
      simp only [q21, map_sub, map_add]
      rw [ih, show a+s+1+r+1 = a+r+1+s+1 by omega, show s+r+1=r+s+1 by omega]
      abel
  exact LinearMap.congr_fun h x

def q23 : List ℕ → ℕ
  | [] => 0
  | a::w => a+1+q23 w

noncomputable def q24 (m : ℕ) : Submodule ℚ q0 :=
  Submodule.span ℚ (q1 '' {w | q23 w = m})

theorem q25 (w : List ℕ) : q1 w ∈ q24 (q23 w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

theorem q26 (a m : ℕ) (x : q0) (hx : x ∈ q24 m) :
    q3 a x ∈ q24 (a+1+m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change q23 w = m at hw
    rw [q7, ← hw, ← q23]
    exact q25 _
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | smul c u hu ihu =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ihu

theorem q27 (r : ℕ) (w : List ℕ) :
    q4 r w ∈ q24 (q23 w + (r+1)) := by
  induction w with
  | nil => simpa [q4, q23] using (Submodule.neg_mem _ (q25 [r]))
  | cons a w ih =>
    rw [q4, q23]
    have h1 := q26 a _ _ ih
    have h2 := q25 ((a+r+1)::w)
    have h3 := q25 (r::a::w)
    simp only [q23] at h2 h3
    rw [show a+1+(q23 w+(r+1)) = a+1+q23 w+(r+1) by omega] at h1
    rw [show a+r+1+1+q23 w = a+1+q23 w+(r+1) by omega] at h2
    rw [show r+1+(a+1+q23 w) = a+1+q23 w+(r+1) by omega] at h3
    exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3

theorem q28 (r m : ℕ) (x : q0) (hx : x ∈ q24 m) :
    q5 r x ∈ q24 (m+(r+1)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change q23 w = m at hw
    rw [q8, ← hw]
    exact q27 r w
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | smul c u hu ihu =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ihu

theorem q29 (d k : ℕ) (w : List ℕ) :
    q11 d k (q1 w) ∈ q24 (q23 w - d) ∧
      (q23 w < d → q11 d k (q1 w) = 0) := by
  induction k generalizing d w with
  | zero =>
    rw [q13]
    by_cases h : d = 0
    · subst d
      simp [q25]
    · simp [h]
  | succ k ih =>
    cases w with
    | nil => simp
    | cons a w =>
      rw [q15]
      by_cases ha : a+1 ≤ d
      · rw [if_pos ha]
        have hw : q23 (a::w) - d = q23 w - (d - (a+1)) := by simp [q23]; omega
        rw [hw]
        refine ⟨(ih _ _).1, fun h => (ih _ _).2 ?_⟩
        simp only [q23] at h
        omega
      · simp [ha]

theorem q30 (d k m : ℕ) (x : q0) (hx : x ∈ q24 m) :
    q11 d k x ∈ q24 (m - d) ∧ (m < d → q11 d k x = 0) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change q23 w = m at hw
    simpa [hw] using q29 d k w
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ ihu.1 ihv.1, fun h => by rw [ihu.2 h, ihv.2 h, add_zero]⟩
  | smul c u hu ihu =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ ihu.1, fun h => by rw [ihu.2 h, smul_zero]⟩

theorem q31 (d m : ℕ) (x : q0) (hx : x ∈ q24 m) :
    q19 d x ∈ q24 (m - d) ∧ (m < d → q19 d x = 0) := by
  simp only [q19, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact ⟨(q24 _).neg_mem ((q24 _).sum_mem fun k _ =>
    (q24 _).smul_mem _ (q30 d (k+1) m x hx).1), fun h => by
      simp [(q30 d _ m x hx).2 h]⟩

theorem q32 {d m : ℕ} (hd : 0 < d) {x : q0} (hx : x ∈ q24 m) :
    (q19 d)^[m+1] x = 0 := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    cases m with
    | zero =>
      simpa using (q31 d 0 x hx).2 hd
    | succ m =>
      rw [Function.iterate_succ_apply]
      have hg := q31 d (m+1) x hx
      by_cases hh : m+1 < d
      · rw [hg.2 hh]
        simp
      · have H := ih ((m+1)-d) (by omega) hg.1
        have he : m+1 = (m+1-((m+1)-d+1))+((m+1)-d+1) := by omega
        rw [he, Function.iterate_add_apply, H]
        simp

theorem q33 {q76 T : q0 →ₗ[ℚ] q0} (h : ∀ x, q76 (T x) = T (q76 x) + x) (k : ℕ) (x : q0) :
    q76^[k+1] (T x) = T (q76^[k+1] x) + ((k+1 : ℕ) : ℚ) • q76^[k] x := by
  induction k with
  | zero => simpa using h x
  | succ k ih =>
    calc
      q76^[k+1+1] (T x) = q76 (q76^[k+1] (T x)) := Function.iterate_succ_apply' ..
      _ = q76 (T (q76^[k+1] x) + ((k+1 : ℕ) : ℚ) • q76^[k] x) := by rw [ih]
      _ = T (q76^[k+1+1] x) + ((k+1+1 : ℕ) : ℚ) • q76^[k+1] x := by
        rw [map_add, map_smul, h,
          Function.iterate_succ_apply' q76 (k+1) x,
          Function.iterate_succ_apply' q76 k x]
        push_cast
        module

theorem q34 (W : Submodule ℚ q0) (q76 : q0 →ₗ[ℚ] q0)
    (hD : ∀ x ∈ W, q76 x ∈ W) (k : ℕ) {x : q0} (hx : x ∈ W) : q76^[k] x ∈ W := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hD _ ih

theorem q35 (W : Submodule ℚ q0) {q76 T : q0 →ₗ[ℚ] q0}
    (hD : ∀ x ∈ W, q76 x ∈ W) (hT : ∀ x ∈ W, T x ∈ W)
    (h : ∀ x, q76 (T x) = T (q76 x) + x) {x : q0} (hex : ∃ k, q76^[k] x ∈ W)
    (hx : T x ∈ W) : x ∈ W := by
  classical
  match hk : Nat.find hex with
  | 0 =>
    have hm := Nat.find_spec hex
    simpa [hk] using hm
  | k+1 =>
    have hm : q76^[k+1] x ∈ W := by simpa only [hk] using Nat.find_spec hex
    have ha : q76^[k+1] (T x) ∈ W := q34 W q76 hD _ hx
    have hb := W.sub_mem ha (hT _ hm)
    rw [q33 h, add_sub_cancel_left] at hb
    have hne : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hc := W.smul_mem (((k+1 : ℕ) : ℚ)⁻¹) hb
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hc
    exact (Nat.find_min hex (by omega : k < Nat.find hex) hc).elim

noncomputable def q36 (j : ℕ) : Submodule ℚ q0 :=
  ⨆ r : Fin j, LinearMap.range (q5 r)

theorem q37 (j s : ℕ) (x : q0) (hx : x ∈ q36 j) : q5 s x ∈ q36 j := by
  refine Submodule.iSup_induction (motive := fun u => q5 s u ∈ q36 j) _ hx ?_ ?_ ?_
  · intro r y hy
    obtain ⟨z, rfl⟩ := hy
    rw [q22]
    exact (le_iSup (fun r : Fin j => LinearMap.range (q5 r)) r) ⟨q5 s z, rfl⟩
  · simp
  · intro y z hy hz
    rw [map_add]
    exact (q36 j).add_mem hy hz

theorem q38 (j : ℕ) (x : q0) (hx : x ∈ q36 j) : q19 (j+1) x ∈ q36 j := by
  refine Submodule.iSup_induction (motive := fun u => q19 (j+1) u ∈ q36 j) _ hx ?_ ?_ ?_
  · intro r y hy
    obtain ⟨z, rfl⟩ := hy
    have hne : j+1 ≠ (r : ℕ)+1 := by have := r.isLt; omega
    have he := q20 (j+1) r z
    rw [if_neg hne, sub_eq_zero] at he
    rw [he]
    exact (le_iSup (fun r : Fin j => LinearMap.range (q5 r)) r) ⟨q19 (j+1) z, rfl⟩
  · simp
  · intro y z hy hz
    rw [map_add]
    exact (q36 j).add_mem hy hz

theorem q39 {j m : ℕ} {x : q0} (hw : x ∈ q24 m)
    (hx : q5 j x ∈ q36 j) : x ∈ q36 j := by
  apply q35 (q36 j) (q76 := q19 (j+1)) (T := q5 j)
    (q38 j) (q37 j j) _ _ hx
  · intro y
    have h := q20 (j+1) j y
    rw [if_pos rfl, sub_eq_iff_eq_add] at h
    simpa only [add_comm] using h
  · use m+1
    rw [q32 (d := j+1) (Nat.succ_pos j) hw]
    exact (q36 j).zero_mem

theorem q40 (w : List ℕ) :
    q23 w = (w.map (·+1)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [q23, ih]

noncomputable def q41 (m : ℕ) : {w : List ℕ // q23 w = m} ≃ Composition m where
  toFun w :=
    ⟨w.val.map (·+1),
     by
       intro a ha
       obtain ⟨b, _, hb⟩ := List.mem_map.mp ha
       omega,
     (q40 w.val).symm.trans w.property⟩
  invFun c :=
    ⟨c.blocks.map (·-1), by
     have he : (c.blocks.map (·-1)).map (·+1) = c.blocks := by
       rw [List.map_map]
       conv_rhs => rw [← List.map_id (l := c.blocks)]
       apply List.map_congr_left
       intro a ha
       have hp := c.blocks_pos ha
       simp [Function.comp_def]
       omega
     rw [q40, he, c.blocks_sum]⟩
  left_inv w := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]
  right_inv c := by
    apply Composition.ext
    dsimp
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (l := c.blocks)]
    apply List.map_congr_left
    intro a ha
    have hp := c.blocks_pos ha
    simp [Function.comp_def]
    omega

noncomputable instance (m : ℕ) : Fintype {w : List ℕ // q23 w = m} :=
  Fintype.ofEquiv (Composition m) (q41 m).symm

noncomputable def q42 (m : ℕ) : q24 m ≃ₗ[ℚ] ({w : List ℕ // q23 w = m} →₀ ℚ) := by
  rw [q24, ← Finsupp.supported_eq_span_single]
  exact Finsupp.supportedEquivFinsupp _

noncomputable instance (m : ℕ) : FiniteDimensional ℚ (q24 m) :=
  FiniteDimensional.of_injective (q42 m).toLinearMap (q42 m).injective

theorem q43 (m : ℕ) : Module.finrank ℚ (q24 m) = 2^(m-1) := by
  rw [(q42 m).finrank_eq, Module.finrank_finsupp_self]
  exact (Fintype.card_congr (q41 m)).trans (composition_card m)

noncomputable def q44 (m : ℕ) : q0 →ₗ[ℚ] q0 :=
  q2 (fun w => if q23 w = m then q1 w else 0)

theorem q45 (m : ℕ) (x : q0) : q44 m x ∈ q24 m := by
  refine Finsupp.induction_linear x ?_ ?_ ?_
  · simp
  · intro u v hu hv
    rw [map_add]
    exact (q24 m).add_mem hu hv
  · intro w c
    have he : Finsupp.single w c = c • q1 w := by simp [Finsupp.smul_single]
    rw [he, map_smul, q44, q6]
    apply (q24 m).smul_mem
    by_cases h : q23 w = m
    · rw [if_pos h, ← h]
      exact q25 w
    · simp [h]

theorem q46 (n m : ℕ) (x : q0) (hx : x ∈ q24 n) :
    q44 m x = if n=m then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change q23 w = n at hw
    rw [q44, q6, hw]
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add, ihu, ihv]
    by_cases h : n=m <;> simp [h]
  | smul c u hu ihu =>
    rw [map_smul, ihu]
    by_cases h : n=m <;> simp [h]

theorem q47 (m r : ℕ) (x : q0) :
    q44 m (q5 r x) = if r+1 ≤ m then q5 r (q44 (m-(r+1)) x) else 0 := by
  have hlin : (q44 m).comp (q5 r) =
      if r+1 ≤ m then (q5 r).comp (q44 (m-(r+1))) else 0 := by
    apply q9
    intro w
    simp only [LinearMap.comp_apply]
    rw [q46 _ _ _ (q28 r _ _ (q25 w))]
    by_cases hr : r+1 ≤ m
    · have hiff : q23 w+(r+1)=m ↔ q23 w=m-(r+1) := by omega
      simp only [hr, if_true, LinearMap.comp_apply, q44, q6, hiff]
      by_cases h : q23 w = m-(r+1) <;> simp [h]
    · have hne : q23 w+(r+1) ≠ m := by omega
      simp [hr, hne]
  by_cases h : r+1 ≤ m <;> simpa [h] using LinearMap.congr_fun hlin x

theorem q48 (j : ℕ) : q36 (j+1) = q36 j ⊔ LinearMap.range (q5 j) := by
  apply le_antisymm
  · refine iSup_le fun r => ?_
    by_cases h : (r : ℕ) < j
    · exact (le_iSup (fun k : Fin j => LinearMap.range (q5 k)) ⟨r, h⟩).trans le_sup_left
    · have hEq : (r : ℕ) = j := by have := r.isLt; omega
      simp [hEq]
  · apply sup_le
    · exact iSup_le fun r => le_iSup_of_le (⟨r, by have := r.isLt; omega⟩ : Fin (j+1)) le_rfl
    · exact le_iSup_of_le (⟨j, by omega⟩ : Fin (j+1)) le_rfl

noncomputable def q49 (j m : ℕ) : Submodule ℚ q0 := q24 m ⊓ q36 j

noncomputable def q50 (j m : ℕ) : Submodule ℚ q0 :=
  ⨆ r : Fin j, if (r : ℕ)+1 ≤ m then (q24 (m-((r : ℕ)+1))).map (q5 r) else ⊥

theorem q51 (j m : ℕ) : q49 j m = q50 j m := by
  apply le_antisymm
  · intro x hx
    change x ∈ q24 m ∧ x ∈ q36 j at hx
    have hi : q44 m x ∈ q50 j m := by
      refine Submodule.iSup_induction (motive := fun u => q44 m u ∈ q50 j m) _ hx.2 ?_ ?_ ?_
      · intro r y hy
        obtain ⟨z, rfl⟩ := hy
        rw [q47]
        apply le_iSup (fun r : Fin j => if (r : ℕ)+1 ≤ m then (q24 (m-((r : ℕ)+1))).map (q5 r) else ⊥) r
        by_cases h : (r : ℕ)+1 ≤ m
        · rw [if_pos h, if_pos h]
          exact ⟨q44 _ z, q45 _ z, rfl⟩
        · simp [h]
      · simp
      · intro y z hy hz
        rw [map_add]
        exact (q50 j m).add_mem hy hz
    simpa [q46 _ _ _ hx.1] using hi
  · apply iSup_le
    intro r
    by_cases h : (r : ℕ)+1 ≤ m
    · rw [if_pos h]
      intro x hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hgrade := q28 r _ _ hz
      rw [Nat.sub_add_cancel h] at hgrade
      exact ⟨hgrade, (le_iSup (fun r : Fin j => LinearMap.range (q5 r)) r) ⟨z, rfl⟩⟩
    · simp [h]

theorem q52 {j m : ℕ} (h : j ≤ m) :
    q49 j m = ⨆ r : Fin j, (q24 (m-((r : ℕ)+1))).map (q5 r) := by
  rw [q51, q50]
  congr 1
  funext r
  rw [if_pos (by have := r.isLt; omega)]

theorem q53 (j m : ℕ) :
    q49 (j+1) m = q49 j m ⊔
      if j+1 ≤ m then (q24 (m-(j+1))).map (q5 j) else ⊥ := by
  simp only [q51, q50]
  apply le_antisymm
  · refine iSup_le fun r => ?_
    by_cases h : (r : ℕ) < j
    · exact (le_iSup
        (fun k : Fin j => if (k : ℕ)+1 ≤ m then (q24 (m-((k : ℕ)+1))).map (q5 k) else ⊥)
        ⟨r, h⟩).trans le_sup_left
    · have hEq : (r : ℕ) = j := by have := r.isLt; omega
      simp only [hEq]
      exact le_sup_right
  · apply sup_le
    · exact iSup_le fun r => le_iSup_of_le (⟨r, by have := r.isLt; omega⟩ : Fin (j+1)) le_rfl
    · exact le_iSup_of_le (⟨j, by omega⟩ : Fin (j+1)) le_rfl

theorem q54 (j m : ℕ) (hm : j+1 ≤ m) :
    q49 j m ⊓ (q24 (m-(j+1))).map (q5 j) =
      (q49 j (m-(j+1))).map (q5 j) := by
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    exact ⟨z, ⟨hz, q39 hz hx.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hg := q28 j _ _ hz.1
    rw [Nat.sub_add_cancel hm] at hg
    exact ⟨⟨hg, q37 j j _ hz.2⟩, ⟨z, hz.1, rfl⟩⟩

theorem q55 {j m : ℕ} {x : q0} (hw : x ∈ q24 m) (hx : q5 j x = 0) :
    x = 0 := by
  have h : x ∈ (⊥ : Submodule ℚ q0) := by
    apply q35 ⊥ (q76 := q19 (j+1)) (T := q5 j) _ _ _ _ (by simp [hx])
    · intro y hy
      have he : y = 0 := hy
      simp [he]
    · intro y hy
      have he : y = 0 := hy
      simp [he]
    · intro y
      have he := q20 (j+1) j y
      rw [if_pos rfl, sub_eq_iff_eq_add] at he
      simpa only [add_comm] using he
    · exact ⟨m+1, by simp [q32 (Nat.succ_pos j) hw]⟩
  exact h

theorem q56 (j m : ℕ) (A : Submodule ℚ q0) (hA : A ≤ q24 m) :
    Module.finrank ℚ (A.map (q5 j)) = Module.finrank ℚ A := by
  let f := (q5 j).domRestrict A
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply Subtype.ext
    change (x : q0) = 0
    exact q55 (hA x.property) hx
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective f hinj).finrank_eq.symm

noncomputable instance (j m : ℕ) : FiniteDimensional ℚ (q49 j m) :=
  FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left : q49 j m ≤ q24 m))
    (Submodule.inclusion_injective _)

noncomputable def q57 (j m : ℕ) : ℤ :=
  (Module.finrank ℚ (q24 m) : ℤ) - Module.finrank ℚ (q49 j m)

theorem q58 (m : ℕ) : q57 0 m = (2 : ℤ)^(m-1) := by
  have he : q49 0 m = ⊥ := by
    rw [q51]
    apply le_antisymm ?_ bot_le
    exact iSup_le fun r : Fin 0 => Fin.elim0 r
  have hf := congrArg (fun A : Submodule ℚ q0 => Module.finrank ℚ A) he
  simp [q57, hf, q43]

theorem q59 (j : ℕ) : q57 j 0 = 1 := by
  simp [q57, q51, q50, q43]

theorem q60 (j m : ℕ) :
    q57 (j+1) m = q57 j m - (if j+1 ≤ m then q57 j (m-(j+1)) else 0) := by
  have he := q53 j m
  by_cases h : j+1 ≤ m
  · rw [if_pos h] at he
    have hp := congrArg (fun A : Submodule ℚ q0 => Module.finrank ℚ A) he
    simp only [q57, h, if_true, hp]
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (q49 j m)
      ((q24 (m-(j+1))).map (q5 j))
    rw [q54 j m h,
      q56 j (m-(j+1)) (q49 j (m-(j+1))) inf_le_left,
      q56 j (m-(j+1)) (q24 (m-(j+1))) le_rfl] at hr
    omega
  · rw [if_neg h, sup_bot_eq] at he
    have hp := congrArg (fun A : Submodule ℚ q0 => Module.finrank ℚ A) he
    simp [q57, h, hp]

theorem q61 (m : ℕ) (hm : 0 < m) : q57 (m-1) m = q57 m m + 1 := by
  have hr := q60 (m-1) m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), if_pos le_rfl, Nat.sub_self, q59] at hr
  omega

end OMA.A399714Composition

namespace DerivationRanks
noncomputable section
open OMA.S_oeis_a399714

theorem q62 (u v : List Bool) : word (u ++ v) = word u * word v := by
  unfold word
  rw [← map_mul]
  rfl

theorem q63 : word [] = 1 := by
  unfold word
  exact map_one _

def q64 (r : ℕ) (b : Bool) : Words := if b then -imageOfX r else imageOfX r

theorem q65 (r : ℕ) (b : Bool) (w : List Bool) :
    derivation r (b :: w) = q64 r b * word w + word [b] * derivation r w := by
  unfold derivation
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.take_zero, q63, one_mul, List.getElem!_cons_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem!_cons_succ]
  rw [show b :: w.take i = [b] ++ w.take i from rfl, q62]
  simp [mul_assoc]

abbrev q66 : Words := word [false]
abbrev q67 : Words := word [true]
abbrev q68 : Words := q66 + q67
abbrev q69 := TrivSqZeroExt Words Words

def q70 {A : Type*} [Semiring A] [Algebra ℚ A] (f : Bool → A) : Words →ₐ[ℚ] A :=
  MonoidAlgebra.lift ℚ A (FreeMonoid Bool) (FreeMonoid.lift f)

theorem q71 {A : Type*} [Semiring A] [Algebra ℚ A] (f : Bool → A) (w : List Bool) :
    q70 f (word w) = (w.map f).prod := by
  unfold q70 word
  rw [MonoidAlgebra.lift_of, FreeMonoid.lift_ofList]

def q72 (r : ℕ) (b : Bool) : q69 := TrivSqZeroExt.inl (word [b]) + TrivSqZeroExt.inr (q64 r b)

def q73 (r : ℕ) : Words →ₐ[ℚ] q69 :=
  q70 (q72 r)

theorem q74 (r : ℕ) (w : List Bool) :
    (q73 r (word w)).fst = word w ∧ (q73 r (word w)).snd = derivation r w := by
  induction w with
  | nil => simp [q73, q71, q63, derivation]
  | cons b w ih =>
    rw [show b :: w = [b] ++ w from rfl, q62, map_mul]
    have hb : q73 r (word [b]) = q72 r b := by unfold q73; rw [q71]; simp
    simp only [hb, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ih.1, ih.2]
    constructor
    · simp [q72]
    · change _ = derivation r (b :: w)
      rw [q65]
      simp [q72, add_comm, MulOpposite.smul_eq_mul_unop, smul_eq_mul]

theorem q75 (r : ℕ) (u : Words) : (q73 r u).fst = u := by
  refine MonoidAlgebra.induction_on (motive := fun t => (q73 r t).fst = t) u ?_ ?_ ?_
  · intro g
    exact (q74 r g.toList).1
  · intro a b ha hb
    simpa only [map_add, TrivSqZeroExt.fst_add, ha, hb]
  · intro a b hb
    simpa only [map_smul, TrivSqZeroExt.fst_smul, hb]

def q76 (r : ℕ) : Words →ₗ[ℚ] Words :=
  { toFun := fun u => (q73 r u).snd
    map_add' := by simp
    map_smul' := by simp }

theorem q77 (r : ℕ) (u v : Words) :
    q76 r (u*v) = q76 r u * v + u * q76 r v := by
  change (q73 r (u * v)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, q75, q75]
  exact add_comm _ _

theorem q78 (r : ℕ) : q76 r q66 = imageOfX r := by
  change (q73 r (word [false])).snd = _
  unfold q73
  rw [q71]
  simp [q72, q64]

theorem q79 (r : ℕ) : q76 r q67 = -imageOfX r := by
  change (q73 r (word [true])).snd = _
  unfold q73
  rw [q71]
  simp [q72, q64]

theorem q80 (r : ℕ) : q76 r q68 = 0 := by rw [map_add,q78,q79,add_neg_cancel]

theorem q81 (r a : ℕ) : q76 r (q68 ^ a) = 0 := by
  induction a with
  | zero => change (q73 r (q68 ^ 0)).snd = 0; simp
  | succ a ih => rw [pow_succ,q77,ih,q80,zero_mul,mul_zero,zero_add]

open OMA.A399714Composition

def q82 (a : ℕ) : Words := q68 ^ a * q67

def q83 : List ℕ → Words
  | [] => 1
  | a :: w => q82 a * q83 w

def q84 : q0 →ₗ[ℚ] Words :=
  Finsupp.lsum ℚ (fun w => (LinearMap.id (R := ℚ) (M := ℚ)).smulRight (q83 w))

@[simp] theorem evalTail_basis (w : List ℕ) : q84 (q1 w) = q83 w := by simp [q84]

theorem q85 (a : ℕ) (v : q0) :
    q84 (q3 a v) = q82 a * q84 v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single w q =>
    rw [show Finsupp.single w q = q • q1 w by simp [q1]]
    simp only [map_smul, q7, evalTail_basis, q83, mul_smul_comm]

theorem q86 (r a : ℕ) :
    q76 (r+1) (q82 a) = q82 a * q82 r - q82 (a+r+1) := by
  rw [q82, q77, q81, q79]
  simp only [zero_mul, zero_add, imageOfX, Nat.add_one_sub_one]
  change q68^a * -(q66 * q68^r * q67) = (q68^a * q67) * (q68^r * q67) - q68^(a+r+1) * q67
  rw [show a+r+1 = a+1+r by omega, pow_add, pow_succ]
  change _ = _ - (q68 ^ a * (q66 + q67) * q68 ^ r) * q67
  noncomm_ring

theorem q87 (r : ℕ) (w : List ℕ) :
    q76 (r+1) (q83 w) + q82 r * q83 w = -q84 (q4 r w) := by
  induction w with
  | nil =>
    have h : q76 (r+1) 1 = 0 := by change (q73 _ 1).snd = 0; simp
    simp [q83, q4, h]
  | cons a w ih =>
    simp only [q83, q77, q86, q4, map_sub, map_add, evalTail_basis,
      q85, q83]
    rw [show q84 (q4 r w) = -(q76 (r+1) (q83 w) + q82 r * q83 w) by rw [ih, neg_neg]]
    noncomm_ring

def q88 : q0 →ₗ[ℚ] Words := (LinearMap.mulLeft ℚ q66).comp q84

theorem q89 (v : q0) : q88 v = q66 * q84 v := rfl

theorem q90 (r : ℕ) (w : List ℕ) :
    q76 (r+1) (q88 (q1 w)) = -q88 (q4 r w) := by
  rw [q89, q89, evalTail_basis, q77, q78]
  have h := q87 r w
  rw [show q84 (q4 r w) = -(q76 (r+1) (q83 w) + q82 r * q83 w) by rw [h, neg_neg]]
  simp only [imageOfX, Nat.add_one_sub_one, q82]
  noncomm_ring

def q91 : List ℕ → List Bool
  | [] => []
  | a :: w => List.replicate a false ++ true :: q91 w

def q92 : List Bool → ℕ → List ℕ
  | [], _ => []
  | false :: w, k => q92 w (k+1)
  | true :: w, k => k :: q92 w 0

theorem q93 (a k : ℕ) (w : List Bool) :
    q92 (List.replicate a false ++ true :: w) k = (k+a) :: q92 w 0 := by
  induction a generalizing k with
  | zero => simp [q92]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    change q92 (List.replicate a false ++ true :: w) (k+1) = _
    rw [ih]
    congr 1
    omega

theorem q94 (w : List ℕ) : q92 (q91 w) 0 = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [q91,q93,ih]

theorem q95 : Function.Injective q91 := by
  intro u v h
  simpa only [q94] using congrArg (fun l => q92 l 0) h

def q96 (b : Bool) : Words := if b then q67 else q68
def q97 (b : Bool) : Words := if b then q67 else q66-q67

theorem q98 (u : Words) : q70 q97 (q70 q96 u) = u := by
  refine MonoidAlgebra.induction_on (motive := fun t => q70 q97 (q70 q96 t) = t) u ?_ ?_ ?_
  · intro g
    change q70 q97 (q70 q96 (word g.toList)) = word g.toList
    generalize g.toList = w
    induction w with
    | nil => simp [q63]
    | cons b w ih =>
      rw [show b::w = [b] ++ w from rfl, q62, map_mul, map_mul, ih]
      congr 1
      rw [q71]
      cases b <;> simp [q96, q68, q66, q67, q71, q97]
  · intro a b ha hb
    simp [map_add, ha, hb]
  · intro c b hb
    simp [map_smul, hb]

theorem q99 (w : List ℕ) : q70 q96 (word (q91 w)) = q83 w := by
  induction w with
  | nil => simp [q91, q83,q63]
  | cons a w ih =>
    simp only [q91, q62, map_mul, q83]
    rw [show true :: q91 w = [true] ++ q91 w from rfl, q62, map_mul, ih]
    simp [q71, q96, q82, mul_assoc, List.prod_replicate]

def q100 : q0 →ₗ[ℚ] Words :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap.comp
    (Finsupp.lmapDomain ℚ ℚ (fun w => FreeMonoid.ofList (q91 w)))

@[simp] theorem rawLinear_basis (w : List ℕ) : q100 (q1 w) = word (q91 w) := by
  simp [q100, q1, word, MonoidAlgebra.of]

theorem q101 : Function.Injective q100 := by
  apply (MonoidAlgebra.coeffLinearEquiv ℚ).symm.injective.comp
  apply Finsupp.mapDomain_injective
  intro u v h
  exact q95 (congrArg FreeMonoid.toList h)

theorem q102 : Function.Injective q84 := by
  have ht : q84 = (q70 q96).toLinearMap.comp q100 := by
    apply Finsupp.lhom_ext
    intro w q
    change q84 (Finsupp.single w q) = q70 q96 (q100 (Finsupp.single w q))
    rw [show Finsupp.single w q = q • q1 w by simp [q1]]
    simp only [map_smul, evalTail_basis, rawLinear_basis, q99]
  rw [ht]
  exact (Function.LeftInverse.injective q98).comp q101

theorem q103 : Function.Injective (fun z : Words => q66 * z) := by
  let pref := fun g : FreeMonoid Bool => FreeMonoid.of false * g
  have hp : Function.Injective pref := by intro u v h; exact mul_left_cancel h
  have hf (z : Words) : MonoidAlgebra.mapDomainLinearMap ℚ ℚ pref z = q66 * z := by
    refine MonoidAlgebra.induction_on (motive := fun t => MonoidAlgebra.mapDomainLinearMap ℚ ℚ pref t = q66 * t) z ?_ ?_ ?_
    · intro g
      change _ = MonoidAlgebra.of ℚ (FreeMonoid Bool) (FreeMonoid.of false) * _
      rw [← map_mul]
      simp [pref, MonoidAlgebra.of, MonoidAlgebra.mapDomainLinearMap]
    · intro a b ha hb
      simp [map_add, mul_add, ha, hb]
    · intro c b hb
      simp [map_smul, mul_smul_comm, hb]
  intro u v h
  change q66 * u = q66 * v at h
  rw [← hf, ← hf] at h
  exact MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective hp (congrArg MonoidAlgebra.coeff h))

theorem q104 : Function.Injective q88 := q103.comp q102

def q105 (letters : Bool → Words) (w : List Bool) : Words := (w.map letters).prod

theorem q106 (f g : Bool → Words)
    (hg : ∀ b, g b ∈ Submodule.span ℚ (Set.range f))
    (T : Words →ₗ[ℚ] Words) (P : Submodule ℚ Words) (w : List Bool)
    (A : Words) (h : ∀ v : List Bool, v.length = w.length →
       T (A * q105 f v * q67) ∈ P) :
    T (A * q105 g w * q67) ∈ P := by
  induction w generalizing A with
  | nil => exact h [] rfl
  | cons b w ih =>
    have gen : ∀ v : List Bool, v.length = w.length →
        T ((A * g b) * q105 f v * q67) ∈ P := by
      intro v hv
      refine Submodule.span_induction (p := fun t _ => T ((A*t)*q105 f v*q67) ∈ P)
        ?_ ?_ ?_ ?_ (hg b)
      · rintro _ ⟨b', rfl⟩
        simpa [q105, mul_assoc] using h (b'::v) (by simp [hv])
      · simp
      · intro u v _ _ hu hv
        simpa only [mul_add, add_mul, map_add] using P.add_mem hu hv
      · intro q u _ hu
        simpa only [mul_smul_comm,smul_mul_assoc,map_smul] using P.smul_mem q hu
    simpa [q105,mul_assoc] using ih (A*g b) gen

theorem q107 (w : List Bool) (k : ℕ) :
    q91 (q92 (w ++ [true]) k) = List.replicate k false ++ w ++ [true] := by
  induction w generalizing k with
  | nil => simp [q92, q91]
  | cons b w ih =>
    cases b with
    | false =>
      change q91 (q92 (w ++ [true]) (k+1)) = _
      rw [ih, List.replicate_succ']
      simp [List.append_assoc]
    | true =>
      change List.replicate k false ++ true :: q91 (q92 (w ++ [true]) 0) = _
      simp [ih, List.append_assoc]

theorem q108 (w : List ℕ) (h : w ≠ []) : ∃ u, q91 w = u ++ [true] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases he : w = []
    · subst w
      exact ⟨List.replicate a false,rfl⟩
    · obtain ⟨v,hv⟩ := ih he
      exact ⟨List.replicate a false ++ true :: v, by simp [q91,hv,List.append_assoc]⟩

def q109 (b : Bool) : Words := word [b]

theorem q110 (w : List Bool) : q105 q109 w = word w := by
  induction w with
  | nil => simp [q105,q63]
  | cons b w ih =>
    rw [show b::w = [b] ++ w from rfl, q62, ← ih]
    simp [q105, q109]

theorem q111 (b : Bool) :
    q96 b ∈ Submodule.span ℚ (Set.range q109) := by
  have mem (i : Bool) : q109 i ∈ Submodule.span ℚ (Set.range q109) :=
    Submodule.subset_span ⟨i,rfl⟩
  cases b
  · exact Submodule.add_mem _ (mem false) (mem true)
  · exact mem true

theorem q112 (b : Bool) :
    q109 b ∈ Submodule.span ℚ (Set.range q96) := by
  have mem (i : Bool) : q96 i ∈ Submodule.span ℚ (Set.range q96) :=
    Submodule.subset_span ⟨i,rfl⟩
  cases b
  · have h := Submodule.sub_mem _ (mem false) (mem true)
    simpa [q96,q109,q68] using h
  · exact mem true

def q113 (n : ℕ) : Submodule ℚ q0 := Submodule.span ℚ {v |
  ∃ (r : ℕ) (w : List ℕ), w ≠ [] ∧ r + 1 + (q91 w).length + 1 = n ∧ v = q4 r w}

theorem q114 (n : ℕ) (P : Submodule ℚ Words) :
    relations n ≤ P ↔ ∀ (r : ℕ) (mid : List Bool), r+1+mid.length+2=n →
      q76 (r+1) (q66 * q105 q96 mid * q67) ∈ P := by
  rw [relations, Submodule.span_le]
  constructor
  · intro h r mid hr
    apply q106 q109 q96 q111
    intro v hv
    have hh := h (show derivation (r+1) ([false] ++ v ++ [true]) ∈ _ from
      ⟨r+1,v,by omega,by omega,rfl⟩)
    rw [← (q74 (r+1) _).2] at hh
    change q76 (r+1) (word ([false] ++ v ++ [true])) ∈ P at hh
    simpa only [q62,q110] using hh
  · intro h _ hh
    obtain ⟨s,v,hs,hn,rfl⟩ := hh
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hx := q106 q96 q109 q112 (q76 (r+1)) P v q66
      (fun u hu => h r u (by omega))
    rw [← (q74 (r+1) _).2]
    change q76 (r+1) (word ([false] ++ v ++ [true])) ∈ P
    simpa only [q62,q110] using hx

theorem q115 (w : List ℕ) (mid : List Bool) (hm : q91 w = mid ++ [true]) :
    q88 (q1 w) = q66 * q105 q96 mid * q67 := by
  rw [q89,evalTail_basis,←q99,hm,q62,map_mul,q71,q71]
  simp [q96,q105,mul_assoc]

theorem q116 (n : ℕ) : relations n = (q113 n).map q88 := by
  have eqv (P : Submodule ℚ Words) : relations n ≤ P ↔ (q113 n).map q88 ≤ P := by
    rw [q114, Submodule.map_le_iff_le_comap, q113, Submodule.span_le]
    constructor
    · rintro h _ ⟨r,w,hw,hn,rfl⟩
      obtain ⟨mid,hm⟩ := q108 w hw
      have hl := congrArg List.length hm
      simp only [List.length_append,List.length_singleton] at hl
      have hm' := h r mid (by omega)
      rw [← q115 w mid hm, q90] at hm'
      exact P.neg_mem_iff.mp hm'
    · intro h r mid hn
      let w := q92 (mid ++ [true]) 0
      have hw : q91 w = mid ++ [true] := by simpa [w] using q107 mid 0
      have hne : w ≠ [] := by
        intro he
        rw [he] at hw
        simpa [q91] using hw
      have hl := congrArg List.length hw
      simp only [List.length_append,List.length_singleton] at hl
      have hy := h (show q4 r w ∈ _ from ⟨r,w,hne,by omega,rfl⟩)
      rw [← q115 w mid hw, q90]
      exact P.neg_mem hy
  exact le_antisymm ((eqv _).2 le_rfl) ((eqv _).1 le_rfl)

theorem q117 (n : ℕ) : Module.finrank ℚ (relations n) = Module.finrank ℚ (q113 n) := by
  rw [q116]
  exact (Submodule.equivMapOfInjective q88 q104 (q113 n)).symm.finrank_eq

end
end DerivationRanks

namespace DerivationRanks
open OMA.S_oeis_a399714
open Finset

def q118 : ℕ → ℤ
  | 0 => 1
  | k+1 => 2^k

def q119 (m : ℕ) (s : Finset ℕ) : ℤ :=
  if s.sum id ≤ m then (-1)^s.card * q118 (m - s.sum id) else 0

def q120 (j m : ℕ) : ℤ := ∑ s ∈ (Icc 1 j).powerset, q119 m s

theorem q121 (m : ℕ) : q120 0 m = q118 m := by
  simp [q120,q119]

theorem q122 (j m : ℕ) :
    q120 (j+1) m = q120 j m - if j+1 ≤ m then q120 j (m-(j+1)) else 0 := by
  have hj : j+1 ∉ Icc 1 j := by simp
  have hset : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
    ext i
    simp
    omega
  simp only [q120, hset, sum_powerset_insert hj]
  by_cases h : j+1 ≤ m
  · simp only [if_pos h]
    rw [sub_eq_add_neg,←sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro s hs
    have hx : j+1 ∉ s := fun hz => hj (mem_powerset.mp hs hz)
    simp only [q119,sum_insert hx,id_eq,card_insert_of_notMem hx,pow_succ]
    rw [← Nat.sub_sub]
    split_ifs <;> first | omega | ring
  · simp only [if_neg h, sub_zero]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro s hs
    have hx : j+1 ∉ s := fun hz => hj (mem_powerset.mp hs hz)
    simp only [q119, sum_insert hx,id_eq]
    rw [if_neg (by omega)]

theorem q123 (q : ℕ → ℕ → ℤ)
    (base : ∀ m, q 0 m = q118 m)
    (next : ∀ j m, q (j+1) m = q j m - if j+1 ≤ m then q j (m-(j+1)) else 0) :
    ∀ j m, q j m = q120 j m := by
  intro j
  induction j with
  | zero => intro m; rw [base,q121]
  | succ j ih => intro m; simp only [next,q122,ih]

theorem q124 (m k : ℕ) (hk : k ≤ m) :
    ((Icc 1 m).powerset.filter fun s => s.sum id = k) =
      ((Icc 1 k).powerset.filter fun s => s.sum id = k) := by
  ext s
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (h hi)).1,?_⟩,hs⟩
    have bound := single_le_sum (f := id) (fun t (_ : t ∈ s) => Nat.zero_le t) hi
    change i ≤ s.sum id at bound
    exact hs ▸ bound
  · rintro ⟨h,hs⟩
    exact ⟨fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (h hi)).1,le_trans (mem_Icc.mp (h hi)).2 hk⟩,hs⟩

theorem q125 (m : ℕ) :
    q120 m m = ∑ k ∈ range (m+1), eulerCoeff k * q118 (m-k) := by
  change (∑ s ∈ (Icc 1 m).powerset, q119 m s) = _
  calc
    _ = ∑ s ∈ (Icc 1 m).powerset, ∑ k ∈ range (m+1),
        if s.sum id = k then (-1 : ℤ)^s.card * q118 (m-k) else 0 := by
          apply sum_congr rfl
          intro s _
          classical
          simp [q119, Nat.lt_succ_iff]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, q124 m k (by simpa using hk), eulerCoeff, sum_mul]

theorem q126 : eulerCoeff 0 = 1 := by decide

theorem q127 (m : ℕ) (hm : 0 < m) :
    q118 m - q120 m m - 1 =
       -1 - eulerCoeff m - ∑ k ∈ Icc 1 (m-1), eulerCoeff k * (2 : ℤ)^(m-1-k) := by
  rw [q125, sum_range_succ, Nat.sub_self]
  have hs : range m = insert 0 (Icc 1 (m-1)) := by
    ext i
    simp
    omega
  have hzero : 0 ∉ Icc 1 (m-1) := by simp
  rw [hs,sum_insert hzero,q126, Nat.sub_zero]
  have hsum : ∀ k ∈ Icc 1 (m-1), q118 (m-k) = (2 : ℤ)^(m-1-k) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    rw [show m-k=(m-1-k)+1 by omega,q118]
  simp_rw [sum_congr rfl (fun k hk => congrArg (fun v => eulerCoeff k * v) (hsum k hk))]
  simp only [q118,one_mul,mul_one]
  ring
end DerivationRanks

namespace DerivationRanks
open OMA.A399714Composition
open OMA.S_oeis_a399714

theorem q128 (w : List ℕ) : (q91 w).length = q23 w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [q91,q23,ih]; omega

theorem q129 (w : List ℕ) (hw : w ≠ []) : 0 < q23 w := by
  cases w with
  | nil => contradiction
  | cons a w => simp [q23]

theorem q130 (m : ℕ) (hm : 2 ≤ m) : q113 (m+1) = q49 (m-1) m := by
  rw [q52 (by omega : m-1 ≤ m)]
  apply le_antisymm
  · rw [q113,Submodule.span_le]
    rintro _ ⟨r,w,hw,hn,rfl⟩
    rw [q128] at hn
    have hp := q129 w hw
    let i : Fin (m-1) := ⟨r,by omega⟩
    apply (le_iSup (fun t : Fin (m-1) => (q24 (m-(t.val+1))).map (q5 t.val)) i)
    refine ⟨q1 w,?_,q8 r w⟩
    change q1 w ∈ q24 (m-(r+1))
    rw [show m-(r+1)=q23 w by omega]
    exact q25 w
  · apply iSup_le
    intro i
    rw [Submodule.map_le_iff_le_comap,OMA.A399714Composition.q24,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    change q23 w = m-(i.val+1) at hw
    change q5 i.val (q1 w) ∈ q113 (m+1)
    rw [q8]
    apply Submodule.subset_span
    have hi := i.isLt
    refine ⟨i.val,w,?_,?_,rfl⟩
    · intro h
      subst w
      change 0 = m-(i.val+1) at hw
      omega
    · rw [q128,hw]
      omega

theorem q131 (n : ℕ) (hn : 3 ≤ n) :
    (Module.finrank ℚ (relations n) : ℤ) = -1 - eulerCoeff (n-1) -
      ∑ k ∈ Finset.Icc 1 (n-2), eulerCoeff k * (2 : ℤ)^(n-2-k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hb (a : ℕ) : q57 0 a = q118 a := by
    rw [q58]
    cases a <;> simp [q118]
  have hf := q123 q57 hb q60 m m
  have he := q127 m (by omega)
  have hs := q61 m (by omega)
  have hg : (Module.finrank ℚ (q24 m) : ℤ) = q118 m := by
    rw [q43]
    cases m <;> simp [q118]
  have hp : (Module.finrank ℚ (q49 (m-1) m) : ℤ) = q118 m - q120 m m - 1 := by
    change (Module.finrank ℚ (q24 m) : ℤ) - (Module.finrank ℚ (q49 (m-1) m) : ℤ) = _ at hs
    rw [hg,hf] at hs
    omega
  rw [q117,q130 m (by omega),hp,he]
  congr 2

end DerivationRanks

theorem OMA.solution : type_of% @OMA.S_oeis_a399714.main := DerivationRanks.q131
