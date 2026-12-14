import OMAStatements.S_mo_371718
import Mathlib
open OMA.S_mo_371718 MeasureTheory Set
open scoped InnerProductSpace
private lemma grad_sub {n : ℕ} {u v : H n} {g h} (hu : Grad u g) (hv : Grad v h) : Grad (u-v) (fun i => g i - h i) := by
  intro p hp hc i q r hq hr
  dsimp only
  rw [inner_sub_left, inner_sub_left, hu p hp hc i q r hq hr, hv p hp hc i q r hq hr]
  ring
private lemma scalar {e a L M x y b c j k : ℝ} (he : 0 < e) (hf : b-c ≤ L*x*y)
    (hh : -(abs (e-a)*(M*y)) ≤ (e-a)*k) (hk : j-k = y^2) :
    2*((b-e*j)-(c-a*k)) ≤ L^2/e*x^2 + (e-a)^2*M^2/e := by
  field_simp
  nlinarith only [sq_nonneg (e*y-L*x), sq_nonneg (e*y-abs (e-a)*M), mul_nonneg he.le (sub_nonneg.mpr hf), mul_nonneg he.le (sub_nonneg.mpr hh), congrArg (fun z : ℝ => e^2*z) hk, congrArg (fun z : ℝ => z*M^2) (sq_abs (e-a))]

private lemma estimate {A B T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 < T) (E : ℝ → ℝ) (h0 : E 0 = 0)
    (energy : ∀ s ∈ Icc 0 T, ∃ d, HasDerivWithinAt E d (Icc 0 T) s ∧ d ≤ A * E s + B) {t} (ht : t ∈ Icc 0 T) : E t ≤ t*Real.exp (A*t)*B := by
  let G := fun s => Real.exp (-A*s)*E s - B*s
  have derivG (s) (hs : s ∈ Icc 0 T) : ∃ z ≤ 0, HasDerivWithinAt G z (Icc 0 T) s := by
    obtain ⟨d,hd,hle⟩ := energy s hs
    have hg := (((((hasDerivAt_id s).const_mul (-A)).exp.hasDerivWithinAt).mul hd).sub ((hasDerivAt_id s).const_mul B).hasDerivWithinAt)
    refine ⟨_, ?_, hg⟩
    simp only [id_eq, mul_one]
    have hex := Real.exp_le_one_iff.mpr (show -A*s ≤ 0 by nlinarith [mul_nonneg hA hs.1])
    nlinarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (-A*s)).le, mul_le_mul_of_nonneg_right hex hB]
  have dec : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · intro s hs; obtain ⟨d,_,hd⟩ := derivG s hs; exact hd.continuousWithinAt
    · intro s hs; obtain ⟨d,_,hd⟩ := derivG s (interior_subset hs); exact hd.differentiableWithinAt.mono interior_subset
    · intro s hs; obtain ⟨d,hle,hd⟩ := derivG s (interior_subset hs); rwa [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  have bound := dec (left_mem_Icc.mpr hT.le) ht ht.1
  have hb : Real.exp (-A*t)*E t ≤ B*t := by simpa [G,h0,sub_nonpos] using bound
  have eqn : Real.exp (A*t)*Real.exp (-A*t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  nlinarith only [mul_le_mul_of_nonneg_left hb (Real.exp_pos (A*t)).le, congrArg (fun z : ℝ => z*E t) eqn]

theorem OMA.solution : type_of% @OMA.S_mo_371718.main := by
  intro n hn ε η T L M he heta hT hL hM f F hF hLip u du v dv g h hu hv h0 hgrad t ht
  let A := (n:ℝ)*L^2/ε
  let B := (n:ℝ)*(ε-η)^2*M^2/ε
  let E := fun s => ‖u s-v s‖^2
  apply estimate (A := A) (B := B) (by dsimp [A]; positivity) (by dsimp [B]; positivity) hT E (by simp [E,h0]) _ ht
  intro s hs
  obtain ⟨ut, ug, ue⟩ := hu s hs
  obtain ⟨vt, vg, ve⟩ := hv s hs
  let w := u s-v s
  let k := fun i => g s i - h s i
  have wk : Grad w k := grad_sub ug vg
  refine ⟨2*⟪du s-dv s,w⟫_ℝ, ?_, ?_⟩
  · simpa [E,w, real_inner_self_eq_norm_sq, real_inner_comm (u s - v s), two_mul] using (ut.sub vt).inner ℝ (ut.sub vt)
  rw [inner_sub_left, ue w k wk, ve w k wk, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have loc (i : Fin n) : 2*((⟪F i (u s), k i⟫_ℝ - ε*⟪g s i,k i⟫_ℝ) - (⟪F i (v s),k i⟫_ℝ - η*⟪h s i,k i⟫_ℝ)) ≤ L^2/ε*E s + (ε-η)^2*M^2/ε := by
    have hf := (real_inner_le_norm (F i (u s)-F i (v s)) (k i)).trans (mul_le_mul_of_nonneg_right (hLip i _ _) (norm_nonneg _))
    rw [inner_sub_left] at hf
    have hh := abs_real_inner_le_norm (h s i) (k i)
    have hh' := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (hgrad s hs i) (norm_nonneg _))) (abs_nonneg (ε-η))
    rw [← abs_mul] at hh'
    apply scalar he hf (abs_le.mp hh').1
    rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq _
  calc _ ≤ ∑ i : Fin n, (L^2/ε*E s + (ε-η)^2*M^2/ε) := Finset.sum_le_sum fun i _ => loc i
       _ = _ := by simp [A,B]; ring
