import OMAStatements.S_mo_93601

/-!
# Reduction of MO 93601 (Borel unit-circle partitions of Euclidean 3-space)

Credit: @bigdegenenergy

We split the nonexistence of a Borel partition of Euclidean three-space into unit circles
into two complementary directional regimes:

* `H1` (countable plane-direction regime, provable unconditionally via Lusin-Souslin
  measurability of fixed-plane circle loci, pairwise-disjoint unit-ball packing on 1D
  planar slices, and Tonelli): no Borel unit-circle partition has all of its circles
  supported on translates of a countable family of two-dimensional subspaces.
* `H2` (uncountable normal-direction remainder): no Borel unit-circle partition realizes
  uncountably many unit normal vectors on the unit sphere in Euclidean three-space.

The combination proof establishes orthogonal-complement duality in Euclidean three-space:
every two-dimensional subspace admits a unit normal vector spanning its one-dimensional
orthogonal complement, so countability of realized unit normals produces a countable cover
of supporting two-planes.
-/

namespace OMA.R_mo_93601_R1

/-- Special case: no Borel partition of Euclidean 3-space into unit circles is supported on
translates of a countable family of 2-dimensional subspaces. -/
def H1 : Prop :=
  ¬ ∃ (parts : Set (Set OMA.S_mo_93601.Space))
      (planes : Set (Submodule ℝ OMA.S_mo_93601.Space)),
    planes.Countable ∧
    OMA.S_mo_93601.IsBorelUnitCirclePartition parts ∧
    ∀ s ∈ parts, ∃ (center : OMA.S_mo_93601.Space) (plane : Submodule ℝ OMA.S_mo_93601.Space),
      plane ∈ planes ∧ Module.finrank ℝ plane = 2 ∧
      s = {x | x - center ∈ plane ∧ dist x center = 1}

/-- Complementary open case: no Borel partition of Euclidean 3-space into unit circles realizes
uncountably many unit normal directions. -/
def H2 : Prop :=
  ¬ ∃ parts : Set (Set OMA.S_mo_93601.Space),
    OMA.S_mo_93601.IsBorelUnitCirclePartition parts ∧
    ¬ Set.Countable {u : OMA.S_mo_93601.Space |
        ‖u‖ = 1 ∧ ∃ s ∈ parts, ∃ center : OMA.S_mo_93601.Space,
          s = {x | inner ℝ (x - center) u = 0 ∧ dist x center = 1}}

lemma exists_unit_normal_of_finrank_two
    (plane : Submodule ℝ OMA.S_mo_93601.Space)
    (hplane : Module.finrank ℝ plane = 2) :
    ∃ u : OMA.S_mo_93601.Space,
      ‖u‖ = 1 ∧
      plane = (Submodule.span ℝ ({u} : Set OMA.S_mo_93601.Space))ᗮ ∧
      ∀ z : OMA.S_mo_93601.Space, z ∈ plane ↔ inner ℝ z u = 0 := by
  have hspace : Module.finrank ℝ OMA.S_mo_93601.Space = 3 := finrank_euclideanSpace_fin
  have horth : Module.finrank ℝ planeᗮ = 1 :=
    Submodule.finrank_add_finrank_orthogonal' (by omega)
  have hne_bot : planeᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let u : OMA.S_mo_93601.Space := (‖v‖⁻¹ : ℝ) • v
  have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm_ne]
  have hu_mem : u ∈ planeᗮ := planeᗮ.smul_mem ‖v‖⁻¹ hv_mem
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hspan : planeᗮ = Submodule.span ℝ ({u} : Set OMA.S_mo_93601.Space) :=
    eq_span_singleton_of_mem_of_finrank_eq_one horth hu_mem hu_ne
  have hplane_eq : plane = (Submodule.span ℝ ({u} : Set OMA.S_mo_93601.Space))ᗮ := by
    calc
      plane = planeᗮᗮ := plane.orthogonal_orthogonal.symm
      _ = (Submodule.span ℝ ({u} : Set OMA.S_mo_93601.Space))ᗮ := by rw [hspan]
  refine ⟨u, hu_norm, hplane_eq, ?_⟩
  intro z
  rw [hplane_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]

theorem main : H1 → H2 → type_of% @OMA.S_mo_93601.main := by
  intro h1 h2 ⟨parts, hparts⟩
  let normals : Set OMA.S_mo_93601.Space :=
    {u : OMA.S_mo_93601.Space |
      ‖u‖ = 1 ∧ ∃ s ∈ parts, ∃ center : OMA.S_mo_93601.Space,
        s = {x | inner ℝ (x - center) u = 0 ∧ dist x center = 1}}
  by_cases hcount : normals.Countable
  · apply h1
    refine ⟨parts,
      (fun u : OMA.S_mo_93601.Space =>
        (Submodule.span ℝ ({u} : Set OMA.S_mo_93601.Space))ᗮ) '' normals,
      hcount.image _, hparts, ?_⟩
    intro s hs
    obtain ⟨center, plane, hfinrank, hs_eq⟩ := hparts.1 s hs
    obtain ⟨u, hu_norm, hplane_eq, hmem_iff⟩ := exists_unit_normal_of_finrank_two plane hfinrank
    have hs_normal : s = {x | inner ℝ (x - center) u = 0 ∧ dist x center = 1} := by
      rw [hs_eq]
      ext x
      simp only [Set.mem_setOf_eq, hmem_iff]
    have hu_normals : u ∈ normals := ⟨hu_norm, s, hs, center, hs_normal⟩
    refine ⟨center, plane, ?_, hfinrank, hs_eq⟩
    exact ⟨u, hu_normals, hplane_eq.symm⟩
  · exact h2 ⟨parts, hparts, hcount⟩

end OMA.R_mo_93601_R1
