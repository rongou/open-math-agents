import OMAReductions.R_Erdos101_erdos_101_R33
/- References:
Open Math Agents, lineMap_coord and point_ne_coords, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R40.H1.lean
Open Math Agents, erdos101_pencil_secant_cap, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R1.H2.lean
-/

namespace R33Triangle

open EuclideanGeometry AffineSubspace
open scoped Classical

noncomputable def area (a b p : ℝ²) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

lemma lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t) i = p i + t * (q i - p i) := by
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, add_comm]

lemma line_iff (a b p : ℝ²) (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ area a b p = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [area, lineMap_coord]
    ring
  · intro hp
    by_cases hx : b 0 - a 0 = 0
    · have hy : b 1 - a 1 ≠ 0 := by
        intro he
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp hx).symm
        · exact (sub_eq_zero.mp he).symm
      have hpx : p 0 - a 0 = 0 := by
        simp only [area, hx, zero_mul, zero_sub, neg_eq_zero] at hp
        exact (mul_eq_zero.mp hp).resolve_left hy
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change (AffineMap.lineMap a b _ : ℝ²) 0 = p 0
        simp [lineMap_coord, hx, sub_eq_zero.mp hpx]
      · change (AffineMap.lineMap a b _ : ℝ²) 1 = p 1
        rw [lineMap_coord, div_mul_cancel₀ _ hy]
        ring
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change (AffineMap.lineMap a b _ : ℝ²) 0 = p 0
        rw [lineMap_coord, div_mul_cancel₀ _ hx]
        ring
      · change (AffineMap.lineMap a b _ : ℝ²) 1 = p 1
        rw [lineMap_coord]
        field_simp [hx]
        unfold area at hp
        linear_combination -hp

lemma off_line (S : Finset ℝ²) (hS : 5 ≤ S.card)
    (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    ∃ c ∈ S, c ∉ line[ℝ, a, b] := by
  by_contra! h
  obtain ⟨U, hU, hsize⟩ := Finset.exists_subset_card_eq hS
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr hU) U.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h p (hU hp))
  exact ⟨t, ht.symm.trans (AffineMap.lineMap_apply a b t)⟩

lemma area_affine (u v a b c p : ℝ²) (x y z : ℝ)
    (hs : x + y + z = 1)
    (h₀ : x * a 0 + y * b 0 + z * c 0 = p 0)
    (h₁ : x * a 1 + y * b 1 + z * c 1 = p 1) :
    x * area u v a + y * area u v b + z * area u v c = area u v p := by
  unfold area
  linear_combination (v 0 - u 0) * h₁ - (v 1 - u 1) * h₀ +
    ((v 1 - u 1) * u 0 - (v 0 - u 0) * u 1) * hs

end R33Triangle

open EuclideanGeometry AffineSubspace R33Triangle
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R33.H1 := by
  classical
  intro S B hS hcap hB
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨c, hc, hcline⟩ := off_line S hS hcap a b
  have hD := mt (line_iff a b c hab).mpr hcline
  have hac : a ≠ c := by
    rintro rfl
    exact hcline (left_mem_affineSpan_pair ℝ a b)
  have hbc : b ≠ c := by
    rintro rfl
    exact hcline (right_mem_affineSpan_pair ℝ a b)
  let x (p : ℝ²) := area b c p / area a b c
  let y (p : ℝ²) := area c a p / area a b c
  let z (p : ℝ²) := area a b p / area a b c
  have coords (p : ℝ²) : x p + y p + z p = 1 ∧
      x p * a 0 + y p * b 0 + z p * c 0 = p 0 ∧
      x p * a 1 + y p * b 1 + z p * c 1 = p 1 := by
    dsimp only [x, y, z]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hD] <;> unfold area <;> ring
  let T := B.filter (fun L => a ∉ L ∧ b ∉ L ∧ c ∉ L)
  have normalized (L : AffineSubspace ℝ ℝ²) : ∃ β γ : ℝ, L ∈ T →
      β ≠ 0 ∧ γ ≠ 0 ∧ ∀ p : ℝ², p ∈ L ↔ x p + β * y p + γ * z p = 0 := by
    by_cases hL : L ∈ T
    · obtain ⟨hLB, haL, hbL, hcL⟩ := Finset.mem_filter.mp hL
      obtain ⟨⟨u, _, v, _, huv, rfl⟩, _⟩ := hB L hLB
      let f := area u v
      have ha' : f a ≠ 0 := mt (line_iff u v a huv).mpr haL
      have hb' : f b ≠ 0 := mt (line_iff u v b huv).mpr hbL
      have hc' : f c ≠ 0 := mt (line_iff u v c huv).mpr hcL
      refine ⟨f b / f a, f c / f a, fun _ => ⟨div_ne_zero hb' ha', div_ne_zero hc' ha', ?_⟩⟩
      intro p
      obtain ⟨hs, h₀, h₁⟩ := coords p
      have key : f p / f a = x p + f b / f a * y p + f c / f a * z p := by
        have he : x p * f a + y p * f b + z p * f c = f p :=
          area_affine u v a b c p (x p) (y p) (z p) hs h₀ h₁
        rw [← he]
        field_simp [ha'] <;> ring
      rw [← key, line_iff u v p huv]
      change f p = 0 ↔ f p / f a = 0
      simp [div_eq_zero_iff, ha']
    · exact ⟨0, 0, fun h => (hL h).elim⟩
  choose β γ hnorm using normalized
  refine ⟨a, b, c, x, y, z, T, β, γ, ha, hb, hc, hab, hac, hbc, coords,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hnorm⟩ <;>
    dsimp only [x, y, z] <;> field_simp [hD] <;> unfold area <;> ring
