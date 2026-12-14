import OMAStatements.S_mo_485417
import Mathlib
-- Credit: @pankajarm

namespace OMA.X485417

open OMA.S_mo_485417

lemma compCos_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : c ≤ a + b)
    (h2 : a ≤ b + c) (h3 : b ≤ a + c) :
    -1 ≤ compCos a b c ∧ compCos a b c ≤ 1 := by
  unfold compCos
  have hab : 0 < 2 * a * b := by positivity
  have hc : 0 ≤ c := by linarith
  constructor
  · rw [le_div_iff₀ hab]
    nlinarith
  · rw [div_le_one hab]
    nlinarith

lemma part1 (X : Type) [MetricSpace X] (x y z : X) (hxy : x ≠ y) (hxz : x ≠ z) :
    -1 ≤ compCos (dist x y) (dist x z) (dist y z) ∧
    compCos (dist x y) (dist x z) (dist y z) ≤ 1 ∧
    0 ≤ compAngle (dist x y) (dist x z) (dist y z) ∧
    compAngle (dist x y) (dist x z) (dist y z) ≤ Real.pi ∧
    ∃ P Q : ℝ × ℝ,
      euclidDist2 (0, 0) P = dist x y ∧
      euclidDist2 (0, 0) Q = dist x z ∧
      euclidDist2 P Q = dist y z := by
  have ha : 0 < dist x y := dist_pos.mpr hxy
  have hb : 0 < dist x z := dist_pos.mpr hxz
  have hc : 0 ≤ dist y z := dist_nonneg
  have t1 : dist y z ≤ dist x y + dist x z := by
    have := dist_triangle y x z; rw [dist_comm y x] at this; linarith
  have t2 : dist x y ≤ dist x z + dist y z := by
    have := dist_triangle x z y; rw [dist_comm z y] at this; linarith
  have t3 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  obtain ⟨k1, k2⟩ := compCos_bounds ha hb t1 t2 t3
  refine ⟨k1, k2, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  set a := dist x y
  set b := dist x z
  set c := dist y z
  set k := compCos a b c with hk
  have hk' : 2 * a * b * k = a ^ 2 + b ^ 2 - c ^ 2 := by
    rw [hk]; unfold compCos; field_simp
  have hs : 0 ≤ 1 - k ^ 2 := by nlinarith
  refine ⟨(a, 0), (b * k, b * Real.sqrt (1 - k ^ 2)), ?_, ?_, ?_⟩
  · unfold euclidDist2
    simp only
    rw [show (0 - a) ^ 2 + (0 - 0 : ℝ) ^ 2 = a ^ 2 by ring]
    exact Real.sqrt_sq ha.le
  · unfold euclidDist2
    simp only
    have hsq := Real.sq_sqrt hs
    rw [show (0 - b * k) ^ 2 + (0 - b * Real.sqrt (1 - k ^ 2)) ^ 2
        = b ^ 2 * k ^ 2 + b ^ 2 * (Real.sqrt (1 - k ^ 2)) ^ 2 by ring, hsq,
      show b ^ 2 * k ^ 2 + b ^ 2 * (1 - k ^ 2) = b ^ 2 by ring]
    exact Real.sqrt_sq hb.le
  · unfold euclidDist2
    simp only
    have hsq := Real.sq_sqrt hs
    rw [show (a - b * k) ^ 2 + (0 - b * Real.sqrt (1 - k ^ 2)) ^ 2
        = a ^ 2 - 2 * a * b * k + b ^ 2 * k ^ 2 + b ^ 2 * (Real.sqrt (1 - k ^ 2)) ^ 2 by ring,
      hsq, hk', show a ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) + b ^ 2 * k ^ 2 + b ^ 2 * (1 - k ^ 2)
        = c ^ 2 by ring]
    exact Real.sqrt_sq hc

lemma part2a (a b c' c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc' : 0 ≤ c') (hcc : c' ≤ c) :
    compAngle a b c' ≤ compAngle a b c := by
  unfold compAngle
  apply Real.arccos_le_arccos
  unfold compCos
  have hab : 0 < 2 * a * b := by positivity
  apply div_le_div_of_nonneg_right _ hab.le
  nlinarith

lemma part3 (X V : Type) [MetricSpace X] [MetricSpace V]
    (ι : V → X) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hnet : ∀ x : X, ∃ v : V, dist x (ι v) ≤ ε)
    (happ : ∀ u v : V, |dist u v - dist (ι u) (ι v)| ≤ η) :
    ∃ R : Set (X × V), HasGHDistortion R (2 * ε + η) := by
  refine ⟨{p | dist p.1 (ι p.2) ≤ ε}, hnet, fun v => ⟨ι v, by simp [hε]⟩, ?_⟩
  intro x x' y y' hx hx'
  simp only [Set.mem_ofPred_eq] at hx hx'
  have h1 := happ y y'
  have t1 := dist_triangle x (ι y) x'
  have t2 := dist_triangle (ι y) x (ι y')
  have t3 := dist_triangle (ι y) x' (ι y')
  have t4 := dist_triangle x (ι y') x'
  have t5 := dist_triangle (ι y) x x'
  rw [abs_le] at h1 ⊢
  have e1 : dist (ι y) x = dist x (ι y) := dist_comm _ _
  have e2 : dist (ι y') x' = dist x' (ι y') := dist_comm _ _
  have u1 : dist x x' ≤ dist (ι y) (ι y') + dist x (ι y) + dist x' (ι y') := by
    have := dist_triangle4 x (ι y) (ι y') x'
    rw [dist_comm (ι y') x'] at this; linarith
  have u2 : dist (ι y) (ι y') ≤ dist x x' + dist x (ι y) + dist x' (ι y') := by
    have := dist_triangle4 (ι y) x x' (ι y')
    rw [dist_comm (ι y) x] at this; linarith
  constructor <;> linarith

lemma dot3_self_sub (u v : Fin 3 → ℝ) :
    dot3 (fun i => u i - v i) (fun i => u i - v i) = dot3 u u + dot3 v v - 2 * dot3 u v := by
  unfold dot3; ring

lemma part4 (u v : Fin 3 → ℝ) (hu : euclidNorm3 u = 1) (hv : euclidNorm3 v = 1) :
    -1 ≤ dot3 u v ∧ dot3 u v ≤ 1 ∧
    euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (sphereDist u v / 2) ∧
    0 ≤ sphereDist u v - euclidNorm3 (fun i => u i - v i) ∧
    sphereDist u v - euclidNorm3 (fun i => u i - v i) ≤ sphereDist u v ^ 3 / 24 := by
  unfold euclidNorm3 at hu hv
  have huu : dot3 u u = 1 := by
    have h0 : 0 ≤ dot3 u u := by unfold dot3; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
    have := Real.sq_sqrt h0; rw [hu] at this; linarith
  have hvv : dot3 v v = 1 := by
    have h0 : 0 ≤ dot3 v v := by unfold dot3; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    have := Real.sq_sqrt h0; rw [hv] at this; linarith
  have hm : 0 ≤ dot3 (fun i => u i - v i) (fun i => u i - v i) := by
    unfold dot3; nlinarith [mul_self_nonneg (u 0 - v 0), mul_self_nonneg (u 1 - v 1), mul_self_nonneg (u 2 - v 2)]
  have hp : 0 ≤ dot3 (fun i => u i + v i) (fun i => u i + v i) := by
    unfold dot3; nlinarith [mul_self_nonneg (u 0 + v 0), mul_self_nonneg (u 1 + v 1), mul_self_nonneg (u 2 + v 2)]
  have hp' : dot3 (fun i => u i + v i) (fun i => u i + v i)
      = dot3 u u + dot3 v v + 2 * dot3 u v := by unfold dot3; ring
  rw [dot3_self_sub, huu, hvv] at hm
  rw [hp', huu, hvv] at hp
  have d1 : -1 ≤ dot3 u v := by linarith
  have d2 : dot3 u v ≤ 1 := by linarith
  refine ⟨d1, d2, ?_⟩
  set θ := sphereDist u v with hθ
  have hcos : Real.cos θ = dot3 u v := by
    rw [hθ]; unfold sphereDist; exact Real.cos_arccos d1 d2
  have hθ0 : 0 ≤ θ := by rw [hθ]; unfold sphereDist; exact Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := by rw [hθ]; unfold sphereDist; exact Real.arccos_le_pi _
  have hs0 : 0 ≤ Real.sin (θ / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h3, Real.cos_two_mul]; linarith
  have hnorm : euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (θ / 2) := by
    unfold euclidNorm3
    rw [dot3_self_sub, huu, hvv, ← hcos, hc2,
      show (1 : ℝ) + 1 - 2 * (1 - 2 * Real.sin (θ / 2) ^ 2) = (2 * Real.sin (θ / 2)) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  refine ⟨hnorm, ?_, ?_⟩
  · rw [hnorm]
    have := Real.sin_le (show 0 ≤ θ / 2 by linarith)
    linarith
  · rw [hnorm]
    have := Real.sin_ge_sub_cube (show 0 ≤ θ / 2 by linarith)
    nlinarith

end OMA.X485417

open OMA.S_mo_485417 in
theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  refine ⟨fun X _ x y z hxy hxz => OMA.X485417.part1 X x y z hxy hxz, ⟨?_, ?_⟩,
    fun X V _ _ ι ε η hε hη hn ha => OMA.X485417.part3 X V ι ε η hε hη hn ha,
    fun u v hu hv => OMA.X485417.part4 u v hu hv⟩
  · exact fun a b c' c ha hb hc' hcc => OMA.X485417.part2a a b c' c ha hb hc' hcc
  · intro X _ k hk o p α hα hsum
    have : (∑ i : Fin k, compAngle (dist o (p i)) (dist o (p ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
        (dist (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))) ≤ ∑ i : Fin k, α i :=
      Finset.sum_le_sum (fun i _ => hα i)
    simp only at this ⊢
    linarith
