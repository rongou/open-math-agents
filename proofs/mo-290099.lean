import OMAStatements.S_mo_290099

open Filter Topology OMA.S_mo_290099

private lemma hit {d : ℕ} {o : Point d} {ε : ℝ} {x : ℕ → Point d}
    {n : ℕ} {b : Index d} :
    b ∈ seen o ε x n ↔ ∃ k < n, box o ε (x k) = b := by
  simp [seen, Set.image_image]

private lemma grows {d : ℕ} (o : Point d) (ε : ℝ) (x : ℕ → Point d) :
    Monotone (seen o ε x) := by
  intro n m h b hb
  obtain ⟨k,hk,e⟩ := hit.mp hb
  exact hit.mpr ⟨k,lt_of_lt_of_le hk h,e⟩

theorem OMA.solution : type_of% @OMA.S_mo_290099.main := by
  intro d o ε he
  refine ⟨?_, ?_, ?_⟩
  · intro y b
    rw [funext_iff]
    apply forall_congr'
    intro i
    simp only [box, Int.floor_eq_iff, le_div_iff₀ he, div_lt_iff₀ he]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
  · intro A l u hA x hx B R
    have hB : B.Finite := by
      apply (Set.finite_Icc (box o ε l) (box o ε u)).subset
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨fun i => Int.floor_mono (div_le_div_of_nonneg_right
        (sub_le_sub ((hA hy).1 i) (le_refl (o i))) he.le),
        fun i => Int.floor_mono (div_le_div_of_nonneg_right
        (sub_le_sub ((hA hy).2 i) (le_refl (o i))) he.le)⟩
    have sub : R ⊆ B := by
      rintro _ ⟨k,rfl⟩
      exact ⟨x k,hx ⟨k,rfl⟩,rfl⟩
    have hR := hB.subset sub
    have hs : ∀ n, seen o ε x n ⊆ R := by
      intro n b hb
      obtain ⟨k,_,hk⟩ := hit.mp hb
      exact ⟨k,hk⟩
    have stable : ∀ᶠ n in atTop, seen o ε x n = R ∧ count o ε x n = R.ncard := by
      have allHits : ∀ᶠ n in atTop, ∀ b ∈ R, b ∈ seen o ε x n := by
        apply hR.eventually_all.mpr
        rintro _ ⟨k,rfl⟩
        filter_upwards [eventually_gt_atTop k] with n hn
        exact hit.mpr ⟨k,hn,rfl⟩
      filter_upwards [allHits] with n hn
      have e := Set.Subset.antisymm (hs n) (fun b hb => hn b hb)
      exact ⟨e,congrArg Set.ncard e⟩
    refine ⟨hB,hR,fun n m h => Set.ncard_le_ncard (grows o ε x h)
      (hR.subset (hs m)),stable,?_,?_⟩
    · intro w
      apply tendsto_const_nhds.congr'
      filter_upwards [stable] with n hn
      simp [hn.2]
    · intro r hr hpos
      constructor
      · intro bound y hy
        obtain ⟨n,hn,hn',hn''⟩ := (stable.and (bound.and
          (hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))))).exists
        rw [hn.2] at hn'
        have le : B.ncard ≤ R.ncard := by
          by_contra! h
          have h' : (R.ncard : ℝ) + 1 ≤ B.ncard := by exact_mod_cast h
          linarith
        have eq := Set.eq_of_subset_of_ncard_le sub le hB
        have mem : box o ε y ∈ R := eq.symm ▸ (show box o ε y ∈ B from ⟨y,hy,rfl⟩)
        exact mem
      · intro cover
        have eq : R = B := by
          refine Set.Subset.antisymm sub ?_
          rintro _ ⟨y,hy,rfl⟩
          exact cover y hy
        filter_upwards [stable] with n hn
        rw [hn.2, eq, sub_self]
        exact hpos n
  · intro f a p b hf hp x hcl hmiss hrec n
    let U := (closure {y | box o ε y = b})ᶜ
    let V := ⋂ k ∈ Finset.range n, (f^[k]) ⁻¹' U
    have ho : IsOpen V := isOpen_biInter_finset fun k _ =>
      isClosed_closure.isOpen_compl.preimage (hf.iterate k)
    have hv : p ∈ V := by
      refine Set.mem_iInter₂.mpr fun k _ => ?_
      change f^[k] p ∈ U
      rw [Function.iterate_fixed hp]
      exact hmiss
    obtain ⟨_,hz,s,rfl⟩ := mem_closure_iff.mp hcl V ho hv
    let z := fun k => x (k + s)
    have absent : b ∉ seen o ε z n := by
      intro h
      obtain ⟨k,hk,heq⟩ := hit.mp h
      have hu : f^[k] (x s) ∈ U := Set.mem_iInter₂.mp hz k (Finset.mem_range.mpr hk)
      apply hu
      apply subset_closure
      change box o ε (f^[k] (f^[s] a)) = b
      rw [← Function.iterate_add_apply]
      exact heq
    obtain ⟨k,hk⟩ := hrec s
    let m := n + k + 1
    have hm : n < m := by unfold m; omega
    refine ⟨s,m,hm,Set.ncard_lt_ncard (s := seen o ε z n) (t := seen o ε z m)
      ⟨grows o ε z hm.le,fun h => absent (h (hit.mpr ⟨k,by unfold m; omega,hk⟩))⟩ ?_⟩
    exact ((Set.finite_Iio m).image z).image (box o ε)
