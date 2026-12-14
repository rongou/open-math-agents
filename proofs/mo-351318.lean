import OMAStatements.S_mo_351318

-- Problem: mo-351318 (statement written in this run, statements/mo-351318.lean)
-- Credit: @julianibarz

namespace OMA.P_mo_351318

open OMA.S_mo_351318 Matrix Set Filter
open scoped BigOperators Topology

lemma exists_minimizer {m n : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    {f : Fin m → ℝ} {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {z : Fin n → ℝ} (hz : Feasible E f z) :
    ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
  let S := {x | Feasible E f x ∧ objective a b x ≤ objective a b z}
  have hobj : Continuous (objective a b) := by
    unfold objective
    fun_prop
  have hmul : Continuous (fun x : Fin n → ℝ => E.mulVec x) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hclosed : IsClosed S := by
    have hlin : IsClosed {x : Fin n → ℝ | E.mulVec x = f} :=
      isClosed_eq hmul continuous_const
    have hnonneg : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x | 0 ≤ x i} by
        ext x
        simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact (hlin.inter hnonneg).inter (isClosed_le hobj continuous_const)
  let c : Fin n → ℝ := fun i => (2 * b i + 1)^2 / (4 * a i)
  let bound := objective a b z + ∑ i, c i
  have hbound : S ⊆ Icc (0 : Fin n → ℝ) (fun _ => bound) := by
    intro x hx
    have hx' : Feasible E f x ∧ objective a b x ≤ objective a b z := hx
    refine ⟨hx'.1.2, ?_⟩
    have hs : ∑ i, x i ≤ bound := by
      have hsum : ∑ i, x i ≤ ∑ i, (a i * (x i)^2 - 2 * b i * x i + c i) := by
        apply Finset.sum_le_sum
        intro i _
        have hpos : 0 < 4 * a i := mul_pos (by norm_num) (ha i)
        have hsq : 0 ≤ (2 * a i * x i - (2 * b i + 1)) ^ 2 := sq_nonneg _
        have h : (x i - (a i * (x i)^2 - 2 * b i * x i)) * (4 * a i) ≤
            (2 * b i + 1)^2 := by nlinarith only [hsq]
        have hi := (le_div_iff₀ hpos).2 h
        dsimp [c]
        linarith
      rw [Finset.sum_add_distrib] at hsum
      exact hsum.trans (add_le_add_left hx'.2 _)
    intro i
    exact (Finset.single_le_sum (fun j _ => hx'.1.2 j) (Finset.mem_univ i)).trans hs
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hbound
  have hzS : z ∈ S := ⟨hz, le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn ⟨z, hzS⟩ hobj.continuousOn
  refine ⟨x, hx.1, fun y hy => ?_⟩
  by_cases h : objective a b y ≤ objective a b z
  · exact hmin (show y ∈ S from ⟨hy, h⟩)
  · exact hx.2.trans (le_of_lt (lt_of_not_ge h))

lemma objective_along {n : ℕ} (a b x v : Fin n → ℝ) (t : ℝ) :
    objective a b (x + t • v) =
      objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i)^2 := by
  unfold objective linearChange
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma minimizer_candidate {m n : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    {f : Fin m → ℝ} {a b x : Fin n → ℝ} (hx : Feasible E f x)
    (hmin : ∀ y, Feasible E f y → objective a b x ≤ objective a b y) :
    Candidate E f a b x := by
  refine ⟨hx, ?_⟩
  intro v hv hzero
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ (x + t • v) i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : x i = 0
    · simp [Pi.add_apply, Pi.smul_apply, hi, hzero i hi]
    · have hpos : 0 < x i := lt_of_le_of_ne (hx.2 i) (Ne.symm hi)
      have hc : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
      have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < x i + t * v i :=
        hc.continuousAt.eventually (eventually_gt_nhds (by simpa using hpos))
      exact ht.mono fun t ht => ht.le
  have hl : IsLocalMin (fun t : ℝ =>
      objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i)^2) 0 := by
    filter_upwards [hnear] with t ht
    have he : E.mulVec (x + t • v) = f := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero, hx.1]
    simpa only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, ← objective_along] using
      hmin (x + t • v) ⟨he, ht⟩
  have hd := (hasDerivAt_const (x := (0 : ℝ)) (objective a b x)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (linearChange a b x v)) |>.add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∑ i, a i * (v i)^2))
  exact hl.hasDerivAt_eq_zero (by simpa [id, Pi.add_def] using hd)

lemma finite_candidates {m n : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    {f : Fin m → ℝ} {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    {x | Candidate E f a b x}.Finite := by
  classical
  let zeros : {x // Candidate E f a b x} → Finset (Fin n) :=
    fun x => Finset.univ.filter fun i => x.val i = 0
  apply Set.finite_coe_iff.mp (Finite.of_injective zeros ?_)
  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hzeros (i : Fin n) : x i = 0 ↔ y i = 0 := by
    have h : i ∈ zeros ⟨x, hx⟩ ↔ i ∈ zeros ⟨y, hy⟩ := by rw [hxy]
    simpa [zeros] using h
  let v := x - y
  have hv : E.mulVec v = 0 := by
    rw [show v = x - y from rfl, Matrix.mulVec_sub, hx.1.1, hy.1.1, sub_self]
  have hvx : ∀ i, x i = 0 → v i = 0 := by
    intro i hi
    simp [v, hi, (hzeros i).mp hi]
  have hvy : ∀ i, y i = 0 → v i = 0 := by
    intro i hi
    exact hvx i ((hzeros i).mpr hi)
  have hdiff : linearChange a b x v - linearChange a b y v =
      ∑ i, 2 * a i * (v i)^2 := by
    unfold linearChange
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v, Pi.sub_apply]
    ring
  rw [hx.2 v hv hvx, hy.2 v hv hvy, sub_self] at hdiff
  have hnn (i : Fin n) : 0 ≤ 2 * a i * (v i)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (ha i).le) (sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hdiff.symm
  apply Subtype.ext
  funext i
  have hprod := hterm i (Finset.mem_univ i)
  have hcoef : 0 < 2 * a i := mul_pos (by norm_num) (ha i)
  have hvi : v i = 0 := by
    rcases mul_eq_zero.mp hprod with hc | hv'
    · exact (hcoef.ne' hc).elim
    · by_contra h
      exact pow_ne_zero 2 h hv'
  exact sub_eq_zero.mp hvi

end OMA.P_mo_351318

open OMA.S_mo_351318 OMA.P_mo_351318

theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha hfeas
  obtain ⟨z, hz⟩ := hfeas
  obtain ⟨p, hp, hmin⟩ := exists_minimizer ha hz
  have hc := minimizer_candidate hp hmin
  refine ⟨⟨p, hc⟩, finite_candidates ha, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨minimizer_candidate hx h, fun y hy => h y hy.1⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx.1, fun y hy => (h p hc).trans (hmin y hy)⟩
