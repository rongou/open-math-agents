import OMAStatements.S_mo_146478
import Mathlib

namespace OMA.P146478

open Affine

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def bv : Fin 3 → E := ![!₂[1, 1/10, 1/10], !₂[1/10, 1, 1/10], !₂[1/10, 1/10, 1]]

def vv : Fin 4 → E := ![0, bv 0, bv 1, bv 2]

def cc : E := !₂[17/40, 17/40, 17/40]

theorem bv_li : LinearIndependent ℝ bv := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun x : E => x 0) hg
  have h1 := congrArg (fun x : E => x 1) hg
  have h2 := congrArg (fun x : E => x 2) hg
  simp [Fin.sum_univ_three, bv] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

theorem vv_ai : AffineIndependent ℝ vv := by
  rw [affineIndependent_iff]
  intro s w hw hwp
  classical
  let W : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
  have hW : ∑ i, W i = 0 := by
    rw [← hw]; simp only [W]; rw [Finset.sum_ite_mem]; simp
  have hWp : ∑ i, W i • vv i = 0 := by
    rw [← hwp]; simp only [W, ite_smul, zero_smul]; rw [Finset.sum_ite_mem]; simp
  have h0 := congrArg (fun x : E => x 0) hWp
  have h1 := congrArg (fun x : E => x 1) hWp
  have h2 := congrArg (fun x : E => x 2) hWp
  simp only [Fin.sum_univ_four] at hW h0 h1 h2
  simp [vv, bv] at h0 h1 h2
  have e0 : W 0 = 0 := by linarith
  have e1 : W 1 = 0 := by linarith
  have e2 : W 2 = 0 := by linarith
  have e3 : W 3 = 0 := by linarith
  intro e he
  have : W e = w e := by simp [W, he]
  rw [← this]
  fin_cases e <;> assumption

def sx : Simplex ℝ E 3 := ⟨vv, vv_ai⟩

theorem span_top : affineSpan ℝ (Set.range sx.points) = ⊤ := by
  rw [sx.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp

theorem dist_vv (i : Fin 4) : dist (sx.points i) cc = Real.sqrt (867/1600) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  fin_cases i <;> simp [sx, vv, bv, cc, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> norm_num

theorem cc_eq : cc = sx.circumcenter :=
  sx.eq_circumcenter_of_dist_eq (by rw [span_top]; trivial) dist_vv

theorem r_eq : Real.sqrt (867/1600) = sx.circumradius :=
  sx.eq_circumradius_of_dist_eq (by rw [span_top]; trivial) dist_vv

theorem cc_not_mem : cc ∉ convexHull ℝ (Set.range sx.points) := by
  intro h
  have hsub : convexHull ℝ (Set.range sx.points) ⊆ {x : E | x 0 + x 1 + x 2 ≤ 6/5} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [sx, vv, bv] <;> norm_num
    · apply convex_halfSpace_le
      constructor
      · intro x y; simp; ring
      · intro c x; simp; ring
  have := hsub h
  simp [cc] at this
  norm_num at this

theorem empty (p : E) (hp : p ∈ OMA.S_mo_146478.latticePts bv) (hd : dist p cc ≤ Real.sqrt (867/1600)) :
    p ∈ Set.range vv := by
  obtain ⟨k, rfl⟩ := hp
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_sqrt_iff (by norm_num)] at hd
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs] at hd
  simp [bv, cc] at hd
  generalize ha : k 0 = a at *
  generalize hb : k 1 = b at *
  generalize hc : k 2 = c at *
  have q0 : ((a : ℝ) + b / 10 + c / 10 - 17/40) ^ 2 < (3/4) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) / 10 + b + c / 10 - 17/40),
      sq_nonneg ((a : ℝ) / 10 + b / 10 + c - 17/40)]
  have q1 : ((a : ℝ) / 10 + b + c / 10 - 17/40) ^ 2 < (3/4) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) + b / 10 + c / 10 - 17/40),
      sq_nonneg ((a : ℝ) / 10 + b / 10 + c - 17/40)]
  have q2 : ((a : ℝ) / 10 + b / 10 + c - 17/40) ^ 2 < (3/4) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) / 10 + b + c / 10 - 17/40),
      sq_nonneg ((a : ℝ) + b / 10 + c / 10 - 17/40)]
  have r0 := abs_lt.mp (abs_lt_of_sq_lt_sq q0 (by norm_num))
  have r1 := abs_lt.mp (abs_lt_of_sq_lt_sq q1 (by norm_num))
  have r2 := abs_lt.mp (abs_lt_of_sq_lt_sq q2 (by norm_num))
  have a1 : (a : ℝ) < 2 := by linarith
  have a2 : (-1 : ℝ) < a := by linarith
  have b1 : (b : ℝ) < 2 := by linarith
  have b2 : (-1 : ℝ) < b := by linarith
  have c1 : (c : ℝ) < 2 := by linarith
  have c2 : (-1 : ℝ) < c := by linarith
  have a1' : a < 2 := by exact_mod_cast a1
  have a2' : -1 < a := by exact_mod_cast a2
  have b1' : b < 2 := by exact_mod_cast b1
  have b2' : -1 < b := by exact_mod_cast b2
  have c1' : c < 2 := by exact_mod_cast c1
  have c2' : -1 < c := by exact_mod_cast c2
  rw [Fin.sum_univ_three, ha, hb, hc]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at hd
  · exact ⟨0, by simp [vv]⟩
  · exact ⟨3, by simp [vv]⟩
  · exact ⟨2, by simp [vv]⟩
  · exact ⟨1, by simp [vv]⟩

end

end OMA.P146478

open OMA.P146478 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146478.main) := by
  intro h
  have hdel : OMA.S_mo_146478.IsDelaunaySimplex bv sx := by
    refine ⟨fun i => ?_, fun p hp hd => ?_⟩
    · fin_cases i
      · exact ⟨![0, 0, 0], by simp [sx, vv, Fin.sum_univ_three]⟩
      · exact ⟨![1, 0, 0], by simp [sx, vv, Fin.sum_univ_three]⟩
      · exact ⟨![0, 1, 0], by simp [sx, vv, Fin.sum_univ_three]⟩
      · exact ⟨![0, 0, 1], by simp [sx, vv, Fin.sum_univ_three]⟩
    · rw [← cc_eq, ← r_eq] at hd
      exact empty p hp hd
  have hin := h 3 bv bv_li sx hdel
  rw [← cc_eq] at hin
  exact cc_not_mem hin
