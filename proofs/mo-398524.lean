import OMAStatements.S_mo_398524

open OMA.S_mo_398524

private lemma sincFilter_int (n : ℤ) : sincFilter (n : ℝ) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [sincFilter]
  · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    simp [sincFilter, hn, hnr, mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi]

private lemma fracTrans_int (k : ℤ) (v : ℤ →₀ ℝ) (i : ℤ) :
    fracTrans (k : ℝ) v i = v (i + k) := by
  unfold fracTrans
  rw [Finsupp.sum]
  have h1 : ∀ j ∈ v.support, v j * sincFilter ((i : ℝ) + (k : ℝ) - (j : ℝ)) =
      if j = i + k then v j else 0 := by
    intro j _
    have hcast : (i : ℝ) + (k : ℝ) - (j : ℝ) = ((i + k - j : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hcast, sincFilter_int]
    by_cases hj : j = i + k
    · subst hj
      simp
    · have hne : i + k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
      simp [hj, hne]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  by_cases hmem : i + k ∈ v.support
  · simp [hmem]
  · simp [hmem, Finsupp.notMem_support_iff.mp hmem]

private lemma convOp_finsupp (h v : ℤ →₀ ℝ) :
    ∃ w : ℤ →₀ ℝ, (w : ℤ → ℝ) = convOp h v := by
  refine ⟨h.sum fun k hk => v.sum fun j vj => Finsupp.single (j + k) (hk * vj), ?_⟩
  funext i
  simp only [convOp, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hite : ∀ j ∈ v.support, (if j + k = i then h k * v j else 0) =
      if j = i - k then h k * v j else 0 := by
    intro j _
    by_cases hjk : j + k = i
    · have : j = i - k := by omega
      simp [this]
    · have : j ≠ i - k := by omega
      simp [hjk, this]
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
  by_cases hm : i - k ∈ v.support
  · simp [hm]
  · simp [hm, Finsupp.notMem_support_iff.mp hm]

private lemma convOp_comm_fracTrans (h v w : ℤ →₀ ℝ) (hw : (w : ℤ → ℝ) = convOp h v) (s : ℝ) :
    convOp h (fracTrans s v) = fracTrans s w := by
  funext i
  let M : Finset ℤ := w.support ∪ (h.support ×ˢ v.support).image (fun p => p.1 + p.2)
  have hM_sub : w.support ⊆ M := Finset.subset_union_left
  have hfrac_w : fracTrans s w i =
      ∑ m ∈ M, w m * sincFilter ((i : ℝ) + s - (m : ℝ)) := by
    unfold fracTrans
    rw [Finsupp.sum]
    refine Finset.sum_subset hM_sub ?_
    intro m _ hm
    simp [Finsupp.notMem_support_iff.mp hm]
  rw [hfrac_w]
  have hw_val : ∀ m : ℤ, w m = ∑ k ∈ h.support, h k * v (m - k) := by
    intro m
    have := congrFun hw m
    simpa [convOp, Finsupp.sum] using this
  simp_rw [hw_val, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  unfold convOp fracTrans
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finsupp.sum]
  have himg_sub : v.support.image (fun j => j + k) ⊆ M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.mpr ⟨(k, j), Finset.mem_product.mpr ⟨hk, hj⟩, by ring⟩
  have hsum_eq : ∑ m ∈ M, v (m - k) * sincFilter ((i : ℝ) + s - (m : ℝ)) =
      ∑ m ∈ v.support.image (fun j => j + k), v (m - k) * sincFilter ((i : ℝ) + s - (m : ℝ)) := by
    symm
    refine Finset.sum_subset himg_sub ?_
    intro m _ hm
    have hnot : m - k ∉ v.support := by
      intro hmem
      exact hm (Finset.mem_image.mpr ⟨m - k, hmem, by ring⟩)
    simp [Finsupp.notMem_support_iff.mp hnot]
  rw [hsum_eq, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : j + k - k = j := by ring
    have hcast : ((i - k : ℤ) : ℝ) + s - (j : ℝ) = (i : ℝ) + s - ((j + k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hsub, hcast]
  · intro a _ b _ hab
    dsimp only at hab
    omega

theorem OMA.solution : type_of% @OMA.S_mo_398524.main := by
  intro A hstencil
  constructor
  · rintro ⟨h, hA⟩
    refine ⟨fun v => ?_, fun s v w hw => ?_⟩
    · rw [hA]
      exact convOp_finsupp h v
    · rw [hA]
      exact convOp_comm_fracTrans h v w (by simpa [hA] using hw) s
  · rintro ⟨hfin, hcomm⟩
    obtain ⟨h, hh⟩ := hfin (Finsupp.single 0 1)
    refine ⟨h, fun v => ?_⟩
    funext i
    obtain ⟨S, hS⟩ := hstencil i
    let S' : Finset ℤ := S ∪ h.support.image (fun k => i - k)
    let v_trunc : ℤ →₀ ℝ := ∑ j ∈ S', Finsupp.single j (v j)
    have hv_eq : A v i = A v_trunc i := by
      have hdiff : A (v - (v_trunc : ℤ → ℝ)) i = 0 := by
        apply hS
        intro j hj
        have hj' : j ∈ S' := Finset.mem_union_left _ hj
        simp only [Pi.sub_apply, v_trunc, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.single_apply, Finset.sum_ite_eq', hj', ↓reduceIte, sub_self]
      have hsub : A (v - (v_trunc : ℤ → ℝ)) i = A v i - A v_trunc i := by
        rw [map_sub, Pi.sub_apply]
      linarith
    rw [hv_eq]
    have htrunc_apply : A v_trunc i = ∑ j ∈ S', v j * A (Finsupp.single j (1 : ℝ)) i := by
      have hcoe : (v_trunc : ℤ → ℝ) = ∑ j ∈ S', v j • ((Finsupp.single j (1 : ℝ) : ℤ →₀ ℝ) : ℤ → ℝ) := by
        funext x
        simp only [v_trunc, Finsupp.coe_finsetSum, Finset.sum_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [hcoe, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [htrunc_apply]
    have hbasis : ∀ j : ℤ, A (Finsupp.single j (1 : ℝ)) i = h (i - j) := by
      intro j
      have hsingle : (Finsupp.single j (1 : ℝ) : ℤ → ℝ) = fracTrans (-j : ℝ) (Finsupp.single 0 1) := by
        funext x
        have hcast : (-j : ℝ) = ((-j : ℤ) : ℝ) := by push_cast; ring
        rw [hcast, fracTrans_int]
        simp only [Finsupp.single_apply]
        by_cases hxj : j = x
        · subst hxj
          simp
        · have : 0 ≠ x + -j := by omega
          simp [hxj, this]
      rw [hsingle, hcomm (-j : ℝ) (Finsupp.single 0 1) h hh]
      have hcast : (-j : ℝ) = ((-j : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, fracTrans_int]
      ring_nf
    simp_rw [hbasis]
    unfold convOp
    rw [Finsupp.sum]
    have himg_sub : h.support.image (fun k => i - k) ⊆ S' := Finset.subset_union_right
    have hsum_eq : ∑ j ∈ S', v j * h (i - j) =
        ∑ j ∈ h.support.image (fun k => i - k), v j * h (i - j) := by
      symm
      refine Finset.sum_subset himg_sub ?_
      intro j _ hj
      have hnot : i - j ∉ h.support := by
        intro hmem
        exact hj (Finset.mem_image.mpr ⟨i - j, hmem, by ring⟩)
      simp [Finsupp.notMem_support_iff.mp hnot]
    rw [hsum_eq, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : i - (i - k) = k := by ring
      rw [hsub, mul_comm]
    · intro a _ b _ hab
      dsimp only at hab
      omega
