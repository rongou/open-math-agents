import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma coordinate (x : ℝ² →ₗ[ℝ] ℝ) :
    ∃ U : MvPolynomial (Fin 2) ℝ, U.totalDegree ≤ 1 ∧
      ∀ p : ℝ², eval (fun i => p i) U = x p := by
  let e (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
  refine ⟨C (x (e 0)) * X 0 + C (x (e 1)) * X 1,
    (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp))), ?_⟩
  intro p
  have hp : p = p 0 • e 0 + p 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  conv_rhs => rw [hp, map_add, map_smul, map_smul]
  simp [mul_comm]

private lemma fourth (a b c d A B C D : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ((a-b)*(a-c)*(a-d))⁻¹*A + ((b-a)*(b-c)*(b-d))⁻¹*B +
      ((c-a)*(c-b)*(c-d))⁻¹*C + ((d-a)*(d-b)*(d-c))⁻¹*D = 0) :
    D = A / ((a-b)*(a-c)) * (d-b)*(d-c) +
      B / ((b-a)*(b-c)) * (d-a)*(d-c) +
      C / ((c-a)*(c-b)) * (d-a)*(d-b) := by
  linear_combination (norm := (field_simp [sub_ne_zero.mpr, *] <;> ring))
    ((d-a)*(d-b)*(d-c)) * h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1.H2 := by
  classical
  intro T x hx f constraints L hL
  have hc : ((L : Set ℝ²) ∩ T).ncard = 4 := hL.2
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ :=
    (Set.two_lt_ncard_iff (T.finite_toSet.inter_of_right _)).mp (by omega : 2 < ((L : Set ℝ²) ∩ T).ncard)
  let u : T := ⟨a, ha.2⟩
  let v : T := ⟨b, hb.2⟩
  let w : T := ⟨c, hc'.2⟩
  obtain ⟨U,hU,evalU⟩ := coordinate x
  let term (r s t : T) := C (f r / ((x r - x s)*(x r - x t))) *
    (U - C (x s)) * (U - C (x t))
  have linear (s : T) : (U - C (x s)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le hU (by simp))
  have degree (r s t : T) : (term r s t).totalDegree ≤ 2 := by
    apply (totalDegree_mul _ _).trans
    have H := totalDegree_mul (C (f r / ((x r - x s)*(x r - x t)))) (U - C (x s))
    rw [totalDegree_C] at H
    have := linear s
    have := linear t
    omega
  refine ⟨term u v w + term v u w + term w u v,
    (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le (degree ..) (degree ..))) (degree ..)), ?_⟩
  intro p hp
  have inj : Function.Injective (fun q : T => x q.val) :=
    fun q r h => Subtype.ext (hx q.property r.property h)
  have uv : u ≠ v := fun h => hab (congrArg Subtype.val h)
  have uw : u ≠ w := fun h => hac (congrArg Subtype.val h)
  have vw : v ≠ w := fun h => hbc (congrArg Subtype.val h)
  have ab := inj.ne uv
  have ac := inj.ne uw
  have bc := inj.ne vw
  simp only [term, map_add, map_mul, map_sub, eval_C, evalU]
  by_cases hu : u = p
  · subst p
    field_simp [sub_ne_zero.mpr, *] <;> ring
  by_cases hv : v = p
  · subst p
    field_simp [sub_ne_zero.mpr, *] <;> ring
  by_cases hw : w = p
  · subst p
    field_simp [sub_ne_zero.mpr, *] <;> ring
  let z : Fin 4 → T := ![u,v,w,p]
  have hz : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z, *, Ne.symm]
  have h := constraints z hz ⟨L,hL,by
    intro i
    fin_cases i <;> first | exact ha.1 | exact hb.1 | exact hc'.1 | exact hp⟩
  let weight (i : Fin 4) := (∏ j ∈ Finset.univ.erase i, (x (z i) - x (z j)))⁻¹
  change ∑ q : T, (∑ i, if (z i).val = q.val then weight i else 0) * f q = 0 at h
  simp_rw [Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  simp only [Subtype.val_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  apply fourth _ _ _ _ _ _ _ _ ab ac bc (inj.ne hu) (inj.ne hv) (inj.ne hw)
  have erase (i : Fin 4) : Finset.univ.erase i =
      (![ {1,2,3}, {0,2,3}, {0,1,3}, {0,1,2} ] : Fin 4 → Finset (Fin 4)) i := by
    fin_cases i <;> decide
  simpa [weight, Fin.sum_univ_four, erase, z, add_assoc, mul_assoc] using h
