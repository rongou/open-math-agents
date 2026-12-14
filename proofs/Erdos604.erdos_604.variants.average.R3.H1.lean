import OMAReductions.R_Erdos604_erdos_604_variants_average_R3

/-!
# Szemerédi-Erdős general-position bound for average pinned distinct distances

Proves `OMA.R_Erdos604_erdos_604_variants_average_R3.H1`: any finite planar set $B \subset \mathbb{R}^2$
with no three collinear points (`EuclideanGeometry.NonTrilinear`) satisfies
$$|B|(|B| - 1) \le 3 \sum_{x \in B} d_B(x).$$
-/

-- Credit: @bigdegenenergy
open scoped EuclideanGeometry Finset

namespace OMA.SzemerediErdosH1

private lemma collinear_of_subset_perpBisector {y z : ℝ²} (hyz : y ≠ z) {S : Set ℝ²}
    (hS : S ⊆ (AffineSubspace.perpBisector y z : Set ℝ²)) :
    Collinear ℝ S := by
  have hvec : vectorSpan ℝ S ≤ (AffineSubspace.perpBisector y z).direction := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨a, ha, b, hb, rfl⟩
    exact AffineSubspace.vsub_mem_direction (hS ha) (hS hb)
  have hv0 : z -ᵥ y ≠ 0 := vsub_ne_zero.mpr hyz.symm
  have : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨fact_finrank_euclideanSpace_fin_two.out⟩
  have hfin : Module.finrank ℝ (AffineSubspace.perpBisector y z).direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton hv0
  rw [collinear_iff_finrank_le_one]
  exact (Submodule.finrank_mono hvec).trans_eq hfin

private lemma card_filter_dist_eq_le_two {B : Finset ℝ²}
    (hnt : EuclideanGeometry.NonTrilinear (B : Set ℝ²)) {y z : ℝ²} (hyz : y ≠ z) :
    #{x ∈ B | dist y x = dist z x} ≤ 2 := by
  classical
  by_contra! hgt
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter] at hx₁ hx₂ hx₃
  have hsub : ({x₁, x₂, x₃} : Set ℝ²) ⊆ (AffineSubspace.perpBisector y z : Set ℝ²) := by
    intro w hw
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq']
    rcases hw with rfl | rfl | rfl
    · exact hx₁.2
    · exact hx₂.2
    · exact hx₃.2
  have hcol : Collinear ℝ ({x₁, x₂, x₃} : Set ℝ²) :=
    collinear_of_subset_perpBisector hyz hsub
  exact hnt hx₁.1 hx₂.1 hx₃.1 h12 h23 h13 hcol

private lemma sum_sq_fiber_eq_card_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    ∑ r ∈ s.image f, #{y ∈ s | f y = r} ^ 2 =
      #((s ×ˢ s).filter fun p => f p.1 = f p.2) := by
  let E := (s ×ˢ s).filter fun p => f p.1 = f p.2
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1)
    (s := E) (t := s.image f) (fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).1
      exact Finset.mem_image_of_mem f (Finset.mem_product.mp hp').1)
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hprod : {p ∈ E | f p.1 = r} = {y ∈ s | f y = r} ×ˢ {z ∈ s | f z = r} := by
    ext ⟨y, z⟩
    simp only [E, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨hy, hz⟩, hfz⟩, hfy⟩ => ⟨⟨hy, hfy⟩, ⟨hz, hfz.symm.trans hfy⟩⟩,
      fun ⟨⟨hy, hfy⟩, ⟨hz, hfz⟩⟩ => ⟨⟨⟨hy, hz⟩, hfy.trans hfz.symm⟩, hfy⟩⟩
  rw [hprod, Finset.card_product, sq]

private lemma card_mul_sub_one_le_three_sum_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (d : α → α → β)
    (h2 : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → #{x ∈ B | d y x = d z x} ≤ 2) :
    #B * (#B - 1) ≤ 3 * ∑ x ∈ B, #((B.erase x).image fun y => d y x) := by
  let E : α → Finset (α × α) :=
    fun x => ((B.erase x) ×ˢ (B.erase x)).filter fun p => d p.1 x = d p.2 x
  have h_cs1 : ∀ x ∈ B, (#B - 1) ^ 2 ≤ #((B.erase x).image fun y => d y x) * #(E x) := by
    intro x hx
    have hsum : ∑ r ∈ (B.erase x).image (fun y => d y x), #{y ∈ B.erase x | d y x = r} = #B - 1 := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun y hy => Finset.mem_image_of_mem _ hy),
        Finset.card_erase_of_mem hx]
    rw [← hsum, ← sum_sq_fiber_eq_card_pairs (B.erase x) (fun y => d y x)]
    exact sq_sum_le_card_mul_sum_sq
  have h_E_le : ∀ x ∈ B,
      #(E x) ≤ (#B - 1) + #{p ∈ B.offDiag | d p.1 x = d p.2 x} := by
    intro x hx
    have hsplit : E x ⊆ (B.erase x).image (fun y => (y, y)) ∪
        {p ∈ B.offDiag | d p.1 x = d p.2 x} := by
      intro ⟨y, z⟩ hp
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_image, Finset.mem_offDiag, Finset.mem_erase] at hp ⊢
      by_cases hyz : y = z
      · exact Or.inl ⟨y, hp.1.1, Prod.ext rfl hyz⟩
      · exact Or.inr ⟨⟨hp.1.1.2, hp.1.2.2, hyz⟩, hp.2⟩
    refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add ?_ le_rfl
    exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hx])
  have h_sum_E : ∑ x ∈ B, #(E x) ≤ 3 * (#B * (#B - 1)) := by
    calc
      ∑ x ∈ B, #(E x)
        ≤ ∑ x ∈ B, ((#B - 1) + #{p ∈ B.offDiag | d p.1 x = d p.2 x}) :=
          Finset.sum_le_sum h_E_le
      _ = #B * (#B - 1) + ∑ x ∈ B, #{p ∈ B.offDiag | d p.1 x = d p.2 x} := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = #B * (#B - 1) + ∑ p ∈ B.offDiag, #{x ∈ B | d p.1 x = d p.2 x} := by
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ #B * (#B - 1) + ∑ _p ∈ B.offDiag, 2 := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun p hp => ?_) _
          have hp' := Finset.mem_offDiag.mp hp
          exact h2 p.1 hp'.1 p.2 hp'.2.1 hp'.2.2
      _ = #B * (#B - 1) + 2 * (#B * (#B - 1)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Nat.mul_sub_one, mul_comm _ 2]
      _ = 3 * (#B * (#B - 1)) := by ring
  have h_cs2 : (#B * (#B - 1)) ^ 2 ≤
      (∑ x ∈ B, #((B.erase x).image fun y => d y x)) * (∑ x ∈ B, #(E x)) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B
      (r := fun _ => #B - 1) (f := fun x => #((B.erase x).image fun y => d y x))
      (g := fun x => #(E x)) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) h_cs1
    simpa [Finset.sum_const, smul_eq_mul] using h
  have h_mul : (#B * (#B - 1)) * (#B * (#B - 1)) ≤
      (3 * ∑ x ∈ B, #((B.erase x).image fun y => d y x)) * (#B * (#B - 1)) := by
    calc
      (#B * (#B - 1)) * (#B * (#B - 1))
        = (#B * (#B - 1)) ^ 2 := by ring
      _ ≤ (∑ x ∈ B, #((B.erase x).image fun y => d y x)) * (∑ x ∈ B, #(E x)) := h_cs2
      _ ≤ (∑ x ∈ B, #((B.erase x).image fun y => d y x)) * (3 * (#B * (#B - 1))) :=
          Nat.mul_le_mul_left _ h_sum_E
      _ = (3 * ∑ x ∈ B, #((B.erase x).image fun y => d y x)) * (#B * (#B - 1)) := by ring
  by_cases h0 : #B * (#B - 1) = 0
  · rw [h0]
    exact Nat.zero_le _
  · exact Nat.le_of_mul_le_mul_right h_mul (Nat.pos_of_ne_zero h0)

end OMA.SzemerediErdosH1

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R3.H1 := by
  classical
  intro B hnt
  have h := OMA.SzemerediErdosH1.card_mul_sub_one_le_three_sum_image B dist
    (fun y _ z _ hyz => OMA.SzemerediErdosH1.card_filter_dist_eq_le_two hnt hyz)
  have hsum : ∑ x ∈ B, distinctDistancesFrom B x =
      ∑ x ∈ B, #((B.erase x).image fun y => dist y x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold distinctDistancesFrom
    congr 1
    convert rfl
  rw [hsum]
  exact h
