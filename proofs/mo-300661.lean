import OMAStatements.S_mo_300661

open Set Filter Topology OMA.S_mo_300661

-- A gap in a closed real set has adjacent endpoints in the set.
private lemma interval_of_between {S : Set ℝ} (closedS : IsClosed S)
    (between : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ z ∈ S, a < z ∧ z < b) : OrdConnected S := by
  constructor
  intro a ha b hb t ht
  by_contra missing
  let L := S ∩ Iic t
  let R := S ∩ Ici t
  have left := (closedS.inter isClosed_Iic).isGreatest_csSup
    (show L.Nonempty from ⟨a, ha, ht.1⟩) (bddAbove_Iic.mono inter_subset_right)
  have right := (closedS.inter isClosed_Ici).isLeast_csInf
    (show R.Nonempty from ⟨b, hb, ht.2⟩) (bddBelow_Ici.mono inter_subset_right)
  have ltL : sSup L < t := lt_of_le_of_ne left.1.2 fun e => missing (e ▸ left.1.1)
  have ltR : t < sInf R := lt_of_le_of_ne right.1.2 fun e => missing (e.symm ▸ right.1.1)
  obtain ⟨z, hz, hzL, hzR⟩ := between _ left.1.1 _ right.1.1 (ltL.trans ltR)
  rcases le_total z t with h | h
  · exact hzL.not_ge (left.2 ⟨hz,h⟩)
  · exact hzR.not_ge (right.2 ⟨hz,h⟩)

theorem OMA.solution : type_of% @OMA.S_mo_300661.main := by
  intro f sw graph
  have darboux (a b : ℝ) : OrdConnected (f '' uIcc a b) := by
    let K := uIcc a b
    have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_uIcc
    have closedGraph : IsClosed {p : K × ℝ | p.2 = f p.1.val} :=
      graph.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have proj : Prod.snd '' {p : K × ℝ | p.2 = f p.1.val} = f '' K := by
      ext t
      constructor
      · rintro ⟨⟨x,y⟩, hy, rfl⟩
        exact ⟨x, x.property, hy.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(⟨x,hx⟩, f x), rfl, rfl⟩
    apply interval_of_between (proj ▸ isClosedMap_snd_of_compactSpace _ closedGraph)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    obtain ⟨z,hz,_,hzx,hzy⟩ := sw K ⟨nonempty_uIcc,isPreconnected_uIcc⟩ x hx y hy hxy
    exact ⟨f z, mem_image_of_mem _ hz.1, hzx, hzy⟩
  -- Off a closed level set, a sufficiently short interval avoids that level.
  have avoid (x t : ℝ) (hne : f x ≠ t) : ∀ᶠ y in 𝓝 x, t ∉ f '' uIcc x y := by
    have level : IsClosed {a | t = f a} := graph.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨⟨l,r⟩,⟨hl,hr⟩,h⟩ := (nhds_basis_Ioo x).mem_iff.mp (level.isOpen_compl.mem_nhds hne.symm)
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    rintro ⟨z, hz, rfl⟩
    exact h (ordConnected_Ioo.uIcc_subset ⟨hl,hr⟩ hy hz) rfl
  have sameSide (x t : ℝ) (hne : f x ≠ t) : ∀ᶠ y in 𝓝 x, t ∉ uIcc (f x) (f y) :=
    (avoid x t hne).mono fun y hy ht => hy ((darboux x y).uIcc_subset
      (mem_image_of_mem f left_mem_uIcc) (mem_image_of_mem f right_mem_uIcc) ht)
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_, ?_⟩
  · intro t ht
    exact (sameSide x t ht.ne').mono fun y hy => lt_of_not_ge fun h =>
      hy (mem_uIcc.mpr (Or.inr ⟨h, ht.le⟩))
  · intro t ht
    exact (sameSide x t ht.ne).mono fun y hy => lt_of_not_ge fun h =>
      hy (mem_uIcc.mpr (Or.inl ⟨ht.le, h⟩))
