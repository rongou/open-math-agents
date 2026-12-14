import OMAStatements.S_mo_155196

/-!
# Reduction of MathOverflow 155196: 4-line single-diagonal theorem and non-parallel >= 5 remainder

Credit: @bigdegenenergy

We reduce the general line-arrangement triangulation problem (`OMA.S_mo_155196.main`) to two
independent geometric hypotheses:

- `H1` (substantive bounded-parameter special case, provable directly): Every arrangement of
  exactly 4 lines in the Euclidean plane containing at least two non-parallel lines can be
  triangulated away from infinity by adjoining a single line `L₀` (`insert L₀ lines`).
- `H2` (complementary open remainder): Every finite arrangement of at least 5 lines in the
  Euclidean plane containing at least two non-parallel lines can be extended to a finite
  line arrangement triangulating away from infinity.

In `main`, we handle arrangements whose lines are all parallel (including empty and single-line
arrangements) directly by showing every complementary point lies on a full affine line inside
the complement, so no complementary connected component is bounded. For non-parallel arrangements
of at most 4 lines, we construct an infinite family of distinct parallel lines in `Plane` to pad
the arrangement to 4 distinct lines while preserving non-parallelism, and then apply `H1`.
-/

namespace OMA.R_mo_155196_R3

open OMA.S_mo_155196

/-- Every 4-line arrangement in the plane with at least two non-parallel lines can be
triangulated away from infinity by adding at most one line (`insert L₀ lines`). -/
def H1 : Prop :=
  ∀ lines : Set (AffineSubspace ℝ Plane),
    lines.Finite → lines.ncard = 4 →
    (∀ L ∈ lines, IsLine L) →
    (∃ L₁ ∈ lines, ∃ L₂ ∈ lines, L₁.direction ≠ L₂.direction) →
    ∃ L₀ : AffineSubspace ℝ Plane,
      IsLine L₀ ∧
      ∀ x ∈ S_mo_155196.Complement (insert L₀ lines),
        Bornology.IsBounded
          (connectedComponentIn (S_mo_155196.Complement (insert L₀ lines)) x) →
        ∃ v : Fin 3 → Plane, AffineIndependent ℝ v ∧
          connectedComponentIn (S_mo_155196.Complement (insert L₀ lines)) x =
            interior (convexHull ℝ (Set.range v))

/-- Complementary open remainder: every finite non-parallel arrangement of at least 5 lines
can be extended to a finite arrangement whose bounded complementary components are triangles. -/
def H2 : Prop :=
  ∀ lines : Set (AffineSubspace ℝ Plane),
    lines.Finite → 5 ≤ lines.ncard →
    (∀ L ∈ lines, IsLine L) →
    (∃ L₁ ∈ lines, ∃ L₂ ∈ lines, L₁.direction ≠ L₂.direction) →
    ∃ extended : Set (AffineSubspace ℝ Plane),
      extended.Finite ∧ lines ⊆ extended ∧ (∀ L ∈ extended, IsLine L) ∧
      ∀ x ∈ S_mo_155196.Complement extended,
        Bornology.IsBounded
          (connectedComponentIn (S_mo_155196.Complement extended) x) →
        ∃ v : Fin 3 → Plane, AffineIndependent ℝ v ∧
          connectedComponentIn (S_mo_155196.Complement extended) x =
            interior (convexHull ℝ (Set.range v))

lemma unbounded_of_line_subset {F : Set Plane} {x v : Plane} (hv : v ≠ 0)
    (hsub : ∀ t : ℝ, t • v + x ∈ F) :
    ¬ Bornology.IsBounded (connectedComponentIn F x) := by
  let lineSet : Set Plane := Set.range (fun t : ℝ => t • v + x)
  have hcont : Continuous (fun t : ℝ => t • v + x) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hpre : IsPreconnected lineSet := isPreconnected_range hcont
  have hx_mem : x ∈ lineSet := ⟨0, by simp⟩
  have hline_F : lineSet ⊆ F := by
    rintro _ ⟨t, rfl⟩
    exact hsub t
  have hline_comp : lineSet ⊆ connectedComponentIn F x :=
    hpre.subset_connectedComponentIn hx_mem hline_F
  intro hbnd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hbnd.subset hline_comp)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max C 0 + ‖x‖ + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t := by
    apply div_nonneg
    · have : 0 ≤ max C 0 := le_max_right C 0
      have : 0 ≤ ‖x‖ := norm_nonneg x
      linarith
    · exact le_of_lt hv_pos
  have hnorm_tv : ‖t • v‖ = max C 0 + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
    exact div_mul_cancel₀ (max C 0 + ‖x‖ + 1) (ne_of_gt hv_pos)
  have hle_C : ‖t • v + x‖ ≤ C := hC (t • v + x) ⟨t, rfl⟩
  have htri : ‖t • v‖ ≤ ‖t • v + x‖ + ‖x‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (t • v + x) x
  have hmax : C ≤ max C 0 := le_max_left C 0
  linarith

lemma parallel_lines_no_bounded {lines : Set (AffineSubspace ℝ Plane)}
    (hlines : ∀ L ∈ lines, IsLine L)
    (hpar : ∀ L₁ ∈ lines, ∀ L₂ ∈ lines, L₁.direction = L₂.direction)
    {x : Plane} (hx : x ∈ S_mo_155196.Complement lines) :
    ¬ Bornology.IsBounded (connectedComponentIn (S_mo_155196.Complement lines) x) := by
  by_cases hne : lines.Nonempty
  · obtain ⟨L₀, hL₀⟩ := hne
    have hpos : 0 < Module.finrank ℝ L₀.direction := by
      rw [(hlines L₀ hL₀).2]
      exact Nat.zero_lt_one
    obtain ⟨⟨v, hv₀⟩, hv_ne_sub⟩ :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := L₀.direction)).mp hpos
    have hv : v ≠ 0 := fun h => hv_ne_sub (Subtype.ext h)
    apply unbounded_of_line_subset hv
    intro t hmem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨L, hL, htx⟩ := hmem
    have hvL : v ∈ L.direction := by
      rw [hpar L hL L₀ hL₀]
      exact hv₀
    have hneg : (-t) • v ∈ L.direction := L.direction.smul_mem (-t) hvL
    have hxL : (-t) • v +ᵥ (t • v + x) ∈ L :=
      AffineSubspace.vadd_mem_of_mem_direction hneg htx
    have hxeq : (-t) • v +ᵥ (t • v + x) = x := by
      simp [vadd_eq_add, neg_smul]
    rw [hxeq] at hxL
    exact hx (Set.mem_iUnion₂.mpr ⟨L, hL, hxL⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    let v : Plane := EuclideanSpace.single 0 1
    have hv : v ≠ 0 := by
      intro h
      have h0 : v.ofLp 0 = (0 : Plane).ofLp 0 := congrArg (fun w : Plane => w.ofLp 0) h
      simp [v] at h0
    apply unbounded_of_line_subset hv
    intro t
    simp [S_mo_155196.Complement, hne]

lemma exists_line_notMem (s : Set (AffineSubspace ℝ Plane)) (hs : s.Finite) :
    ∃ L : AffineSubspace ℝ Plane, IsLine L ∧ L ∉ s := by
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 : e₀.ofLp 0 = (0 : Plane).ofLp 0 := congrArg (fun w : Plane => w.ofLp 0) h
    simp [e₀] at h0
  let D : Submodule ℝ Plane := ℝ ∙ e₀
  let f : ℝ → AffineSubspace ℝ Plane := fun t => AffineSubspace.mk' (t • e₁) D
  have hf_line : ∀ t : ℝ, IsLine (f t) := by
    intro t
    refine ⟨⟨t • e₁, AffineSubspace.self_mem_mk' (t • e₁) D⟩, ?_⟩
    rw [AffineSubspace.direction_mk', finrank_span_singleton he₀]
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have hm : t₁ • e₁ ∈ f t₂ := h ▸ AffineSubspace.self_mem_mk' (t₁ • e₁) D
    have hsub : (t₁ • e₁) -ᵥ (t₂ • e₁) ∈ D := (AffineSubspace.mem_mk').mp hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
    have h1 : (c • e₀).ofLp 1 = ((t₁ • e₁) -ᵥ (t₂ • e₁)).ofLp 1 :=
      congrArg (fun w : Plane => w.ofLp 1) hc
    simp [e₀, e₁, vsub_eq_sub] at h1
    linarith
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  obtain ⟨L, ⟨t, rfl⟩, hnot⟩ := (hinf.sdiff hs).nonempty
  exact ⟨f t, hf_line t, hnot⟩

lemma pad_to_four :
    ∀ (k : ℕ) (lines : Set (AffineSubspace ℝ Plane)),
      lines.Finite → lines.ncard + k = 4 → (∀ L ∈ lines, IsLine L) →
      ∃ lines4 : Set (AffineSubspace ℝ Plane),
        lines4.Finite ∧ lines ⊆ lines4 ∧ lines4.ncard = 4 ∧ (∀ L ∈ lines4, IsLine L)
  | 0, lines, hfin, hcard, hlines =>
      ⟨lines, hfin, Set.Subset.rfl, by omega, hlines⟩
  | k + 1, lines, hfin, hcard, hlines => by
      obtain ⟨Lnew, hLnew, hnot⟩ := exists_line_notMem lines hfin
      have hfin' : (insert Lnew lines).Finite := hfin.insert Lnew
      have hcard' : (insert Lnew lines).ncard + k = 4 := by
        rw [Set.ncard_insert_of_notMem hnot hfin]
        omega
      have hlines' : ∀ L ∈ insert Lnew lines, IsLine L := by
        intro L hL
        rcases Set.mem_insert_iff.mp hL with rfl | hL
        · exact hLnew
        · exact hlines L hL
      obtain ⟨lines4, hfin4, hsub4, hcard4, hlines4⟩ :=
        pad_to_four k (insert Lnew lines) hfin' hcard' hlines'
      exact ⟨lines4, hfin4, (Set.subset_insert Lnew lines).trans hsub4, hcard4, hlines4⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_155196.main := by
  intro h1 h2 lines hfin hlines
  by_cases hdir : ∃ L₁ ∈ lines, ∃ L₂ ∈ lines, L₁.direction ≠ L₂.direction
  · by_cases hle : lines.ncard ≤ 4
    · obtain ⟨lines4, hfin4, hsub4, hcard4, hlines4⟩ :=
        pad_to_four (4 - lines.ncard) lines hfin (by omega) hlines
      have hdir4 : ∃ L₁ ∈ lines4, ∃ L₂ ∈ lines4, L₁.direction ≠ L₂.direction := by
        obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := hdir
        exact ⟨L₁, hsub4 hL₁, L₂, hsub4 hL₂, hne⟩
      obtain ⟨L₀, hL₀, htri⟩ := h1 lines4 hfin4 hcard4 hlines4 hdir4
      refine ⟨insert L₀ lines4, hfin4.insert L₀,
        hsub4.trans (Set.subset_insert L₀ lines4), ?_, htri⟩
      intro L hL
      rcases Set.mem_insert_iff.mp hL with rfl | hL
      · exact hL₀
      · exact hlines4 L hL
    · exact h2 lines hfin (by omega) hlines hdir
  · have hpar : ∀ L₁ ∈ lines, ∀ L₂ ∈ lines, L₁.direction = L₂.direction :=
      fun L₁ h₁ L₂ h₂ => Classical.not_not.mp fun hne => hdir ⟨L₁, h₁, L₂, h₂, hne⟩
    refine ⟨lines, hfin, Set.Subset.rfl, hlines, ?_⟩
    intro x hx hbnd
    exact False.elim (parallel_lines_no_bounded hlines hpar hx hbnd)

end OMA.R_mo_155196_R3
