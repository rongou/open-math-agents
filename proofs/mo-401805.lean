import OMAStatements.S_mo_401805
open OMA.S_mo_401805
open Set Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401805.main) := by
  rintro ⟨U, hU, h0, s, hp, hs⟩
  let z : Dom U := ⟨0, by simpa using h0⟩
  have hz : s z ≠ 0 := by
    change s (⟨0, by simpa using h0⟩ : Dom U) ≠ 0
    rw [hs]
    norm_num
  have hclosed : IsClosed (range (suppMap s)) := by
    simpa only [image_univ] using
      hp.isClosedMap (Set.univ : Set {q : Dom U // s q ≠ 0}) isClosed_univ
  have hS : IsOpen {q : Dom U | s q ≠ 0} :=
    s.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hind : IsInducing (fun q : Dom U => (q.val : ℝ)) :=
    IsInducing.comp (f := Subtype.val) (g := ((↑) : ℚ → ℝ)) ⟨rfl⟩ ⟨rfl⟩
  obtain ⟨V, hV, hpre⟩ := hind.isOpen_iff.mp hS
  have h0V : (0 : ℝ) ∈ V := by
    have hz' : z ∈ (fun q : Dom U => (q.val : ℝ)) ⁻¹' V := by
      rw [hpre]
      exact hz
    change ((z.val : ℚ) : ℝ) ∈ V at hz'
    simpa [z] using hz'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.inter hV) 0 ⟨h0, h0V⟩
  obtain ⟨x, hix, hx0, hxε⟩ := exists_irrational_btwn hε
  have hxball : x ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx0] using hxε
  obtain ⟨hxU, hxV⟩ := hball hxball
  let y : U := ⟨x, hxU⟩
  have hy : y ∉ range (suppMap s) := by
    rintro ⟨q, hq⟩
    exact hix ⟨q.val.val, congrArg Subtype.val hq⟩
  obtain ⟨W, hW, hWpre⟩ := isOpen_induced_iff.mp hclosed.isOpen_compl
  have hxW : x ∈ W := by
    change y ∈ (Subtype.val : U → ℝ) ⁻¹' W
    rw [hWpre]
    exact hy
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ((hU.inter hV).inter hW)
    ⟨x, ⟨hxU, hxV⟩, hxW⟩
  let r : Dom U := ⟨q, hq.1.1⟩
  have hr : s r ≠ 0 := by
    change r ∈ {r | s r ≠ 0}
    rw [← hpre]
    exact hq.1.2
  have hqr : (⟨(q : ℝ), hq.1.1⟩ : U) ∈ range (suppMap s) :=
    ⟨⟨r, hr⟩, rfl⟩
  have hqc : (⟨(q : ℝ), hq.1.1⟩ : U) ∈ (range (suppMap s))ᶜ := by
    rw [← hWpre]
    exact hq.2
  exact hqc hqr
