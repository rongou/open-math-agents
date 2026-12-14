import OMAStatements.S_mo_132401

open OMA.S_mo_132401

theorem OMA.solution : type_of% @OMA.S_mo_132401.main := by
  intro L _ _ V _ _ ι q B r b u v ω hι hq hB hdet hω hker hper hnorm
  obtain ⟨hW, hu, hv, huv, huω, hvω⟩ := hnorm
  have hpp : ∀ (x a d : V), periodPair B x a d = 0 ↔ B x a = 0 ∧ B x d = 0 := by
    intro x a d
    simp [periodPair, Complex.ext_iff]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hω
  have hBω : ∀ z : L, B (ι z) ω = ∑ i, c i * (q z (b i) : ℝ) := by
    intro z
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hq]
  have hspan : ∀ x : L, (∀ i, q x (b i) = 0) → ∀ m ∈ polarization b, q x m = 0 := by
    intro x hx m hm
    induction hm using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add y z _ _ h1 h2 => simp [h1, h2]
    | smul a y _ h => simp [h]
  have hclaim2 : ∀ x : L, B (ι x) ω = 0 ↔ ∀ m : L, m ∈ polarization b → q x m = 0 := by
    intro x
    constructor
    · intro hx
      apply hspan
      set G : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j => q (b i) (b j)) with hG
      set y : Fin r → ℤ := fun i => q x (b i) with hy
      set n : Fin r → ℤ := Matrix.vecMul y G.adjugate with hn
      set m : L := ∑ j, n j • b j with hmdef
      have hm : ∀ i, q m (b i) = G.det * y i := by
        intro i
        have h1 : q m (b i) = Matrix.vecMul n G i := by
          simp [hmdef, Matrix.vecMul, dotProduct, hG]
        rw [h1, hn, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul,
          Matrix.vecMul_one]
        simp
      have hmpol : m ∈ polarization b :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hmω : B (ι m) ω = 0 := by
        rw [hBω]
        rw [hBω] at hx
        simp only [hm, Int.cast_mul]
        calc ∑ i, c i * ((G.det : ℝ) * (y i : ℝ))
            = (G.det : ℝ) * ∑ i, c i * (y i : ℝ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by
              show (G.det : ℝ) * ∑ i, c i * ((q x (b i) : ℤ) : ℝ) = 0
              rw [hx, mul_zero]
      have hm0 := hker m hmpol hmω
      intro i
      have h2 := hm i
      rw [hm0] at h2
      simp only [map_zero, AddMonoidHom.zero_apply] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact absurd h3 hdet
      · exact h3
    · intro hx
      rw [hBω]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hx (b i) (Submodule.subset_span ⟨i, rfl⟩)]
      simp
  refine ⟨?_, hclaim2, ?_, ?_, ?_⟩
  · intro x
    set z := periodPair B (ι x) u v
    by_cases hz : z = 0
    · exact ⟨1, by simp, by simp [hz]⟩
    · have hn : (‖z‖ : ℂ) ≠ 0 := by
        simpa using hz
      refine ⟨(starRingEnd ℂ z) / (‖z‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_conj]
        simp [hz]
      · rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_div]
        exact Complex.ofReal_im _
  · intro η hη x hx
    rw [hpp] at hx
    by_contra hne
    exact hη x hne ((hclaim2 x).1 hx.2) hx.1
  · intro s
    have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hvu : B v u = 0 := by rw [hB]; exact huv
    constructor
    · simp only [phaseImag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
        smul_eq_mul, hu, hv, huv, hvu]
      field_simp
      rw [hsq]
      ring
    · simp only [phaseImag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
        smul_eq_mul]
      simp [hvω, huω]
  · have hsub : {s : ℝ | ∃ x : L, x ≠ 0 ∧ periodPair B (ι x) (phaseImag u v s) ω = 0} ⊆
        ⋃ x : L, {s : ℝ | x ≠ 0 ∧ periodPair B (ι x) (phaseImag u v s) ω = 0} := by
      intro s ⟨x, hx⟩
      exact Set.mem_iUnion.2 ⟨x, hx⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun x => ?_)
    apply Set.Subsingleton.countable
    have key : ∀ s : ℝ, x ≠ 0 → periodPair B (ι x) (phaseImag u v s) ω = 0 →
        B (ι x) u ≠ 0 ∧ B (ι x) v + s * B (ι x) u = 0 := by
      intro s hx0 hs
      rw [hpp] at hs
      have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
      have hk : (Real.sqrt (1 + s ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
      have h1 : B (ι x) v + s * B (ι x) u = 0 := by
        have := hs.1
        simp only [phaseImag, map_smul, map_add, smul_eq_mul] at this
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hk
        · exact h
      refine ⟨fun hu0 => ?_, h1⟩
      have hv0 : B (ι x) v = 0 := by rw [hu0, mul_zero, add_zero] at h1; exact h1
      have hxpol : x ∈ polarization b := (hper x).2 ((hpp _ _ _).2 ⟨hu0, hv0⟩)
      exact hx0 (hker x hxpol hs.2)
    intro s1 ⟨hx1, hs1⟩ s2 ⟨_, hs2⟩
    obtain ⟨hu1, e1⟩ := key s1 hx1 hs1
    obtain ⟨_, e2⟩ := key s2 hx1 hs2
    have : (s1 - s2) * B (ι x) u = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hu1
