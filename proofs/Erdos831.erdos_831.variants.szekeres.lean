import FormalConjectures.ErdosProblems.«831»

open EuclideanGeometry

private def cr (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
private def d2 (x y : ℝ²) : ℝ := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2

private lemma ext2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma dist_eq_iff (x y z w : ℝ²) : dist x y = dist z w ↔ d2 x y = d2 z w := by
  have h (u v : ℝ²) : dist u v ^ 2 = d2 u v := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp [d2, Real.dist_eq, sq_abs]
  rw [← h, ← h]; exact ⟨fun e => by rw [e], (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp⟩

private lemma cr_iff_collinear (a b c : ℝ²) : cr a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => ?_⟩
  · by_cases hab : b = a
    · refine ⟨c -ᵥ a, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hab]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b -ᵥ a, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
          by_contra! hc; exact hab (ext2 (by linarith [hc.1]) (by linarith [hc.2]))
        unfold cr at h
        rcases hne with h0 | h1
        · exact ⟨(p 0 - a 0) / (b 0 - a 0), ext2 (by simp; field_simp; ring) (by simp; field_simp; linear_combination h)⟩
        · exact ⟨(p 1 - a 1) / (b 1 - a 1), ext2 (by simp; field_simp; linear_combination -h) (by simp; field_simp; ring)⟩
  · obtain ⟨r, hr⟩ := hv b (by simp); obtain ⟨s, hs⟩ := hv c (by simp)
    have hb0 : b 0 = r * v 0 + a 0 := by rw [hr]; simp
    have hb1 : b 1 = r * v 1 + a 1 := by rw [hr]; simp
    have hc0 : c 0 = s * v 0 + a 0 := by rw [hs]; simp
    have hc1 : c 1 = s * v 1 + a 1 := by rw [hs]; simp
    unfold cr; rw [hb0, hb1, hc0, hc1]; ring

private lemma uniq (a b c z z' : ℝ²) (h : cr a b c ≠ 0) (h1 : d2 a z = d2 b z) (h2 : d2 a z = d2 c z)
    (h1' : d2 a z' = d2 b z') (h2' : d2 a z' = d2 c z') : z = z' := by
  unfold d2 at *; unfold cr at h
  have e1 : (z 0 - z' 0) * (b 0 - a 0) + (z 1 - z' 1) * (b 1 - a 1) = 0 := by linear_combination (h1 - h1') / 2
  have e2 : (z 0 - z' 0) * (c 0 - a 0) + (z 1 - z' 1) * (c 1 - a 1) = 0 := by linear_combination (h2 - h2') / 2
  have g0 := (mul_eq_zero.mp (show (z 0 - z' 0) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 by
    linear_combination (c 1 - a 1) * e1 - (b 1 - a 1) * e2)).resolve_right h
  have g1 := (mul_eq_zero.mp (show (z 1 - z' 1) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 by
    linear_combination (b 0 - a 0) * e2 - (c 0 - a 0) * e1)).resolve_right h
  exact ext2 (by linarith) (by linarith)

private lemma circumcenter_ex (a b c : ℝ²) (h : cr a b c ≠ 0) : ∃ O : ℝ², d2 a O = d2 b O ∧ d2 a O = d2 c O := by
  set u0 := b 0 - a 0; set u1 := b 1 - a 1; set w0 := c 0 - a 0; set w1 := c 1 - a 1
  have hD : u0 * w1 - u1 * w0 ≠ 0 := h
  set D := u0 * w1 - u1 * w0
  refine ⟨!₂[a 0 + ((u0 ^ 2 + u1 ^ 2) * w1 - (w0 ^ 2 + w1 ^ 2) * u1) / (2 * D),
    a 1 + ((w0 ^ 2 + w1 ^ 2) * u0 - (u0 ^ 2 + u1 ^ 2) * w0) / (2 * D)], ?_, ?_⟩
  · unfold d2; simp [show b 0 = a 0 + u0 by simp [u0], show b 1 = a 1 + u1 by simp [u1]]; field_simp; ring
  · unfold d2; simp [show c 0 = a 0 + w0 by simp [w0], show c 1 = a 1 + w1 by simp [w1]]; field_simp; ring

private lemma two_centers (a b c O : ℝ²) (hab : a ≠ b) (hc : d2 a c = d2 b c) (hO : d2 a O = d2 b O)
    (hcO : d2 a c = d2 a O) : c = O ∨ c = a + b - O := by
  unfold d2 at *
  have hu : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by by_contra! hh; exact hab (ext2 (by linarith [hh.1]) (by linarith [hh.2]))
  set v0 := 2 * c 0 - a 0 - b 0; set v1 := 2 * c 1 - a 1 - b 1
  set w0 := 2 * O 0 - a 0 - b 0; set w1 := 2 * O 1 - a 1 - b 1
  have pv : v0 * (b 0 - a 0) + v1 * (b 1 - a 1) = 0 := by dsimp [v0, v1]; linear_combination hc
  have pw : w0 * (b 0 - a 0) + w1 * (b 1 - a 1) = 0 := by dsimp [w0, w1]; linear_combination hO
  have nv : v0 ^ 2 + v1 ^ 2 = w0 ^ 2 + w1 ^ 2 := by dsimp [v0, v1, w0, w1]; linear_combination 4 * hcO - 2 * hc + 2 * hO
  have hX : v0 * w1 - v1 * w0 = 0 := hu.elim
    (fun h0 => (mul_eq_zero.mp (by linear_combination w1 * pv - v1 * pw : (v0 * w1 - v1 * w0) * (b 0 - a 0) = 0)).resolve_right h0)
    (fun h1 => (mul_eq_zero.mp (by linear_combination v0 * pw - w0 * pv : (v0 * w1 - v1 * w0) * (b 1 - a 1) = 0)).resolve_right h1)
  rcases mul_eq_zero.mp (by linear_combination (w0 ^ 2 + w1 ^ 2) * nv - (v0 * w1 - v1 * w0) * hX :
      (v0 * w0 + v1 * w1 - (w0 ^ 2 + w1 ^ 2)) * (v0 * w0 + v1 * w1 + (w0 ^ 2 + w1 ^ 2)) = 0) with h | h
  · have hs : (v0 - w0) ^ 2 + (v1 - w1) ^ 2 = 0 := by linear_combination nv - 2 * h
    have e0 : v0 - w0 = 0 := by nlinarith only [hs, sq_nonneg (v0 - w0), sq_nonneg (v1 - w1)]
    have e1 : v1 - w1 = 0 := by nlinarith only [hs, sq_nonneg (v0 - w0), sq_nonneg (v1 - w1)]
    left; exact ext2 (by dsimp [v0, w0] at e0; linarith) (by dsimp [v1, w1] at e1; linarith)
  · have hs : (v0 + w0) ^ 2 + (v1 + w1) ^ 2 = 0 := by linear_combination nv + 2 * h
    have e0 : v0 + w0 = 0 := by nlinarith only [hs, sq_nonneg (v0 + w0), sq_nonneg (v1 + w1)]
    have e1 : v1 + w1 = 0 := by nlinarith only [hs, sq_nonneg (v0 + w0), sq_nonneg (v1 + w1)]
    right; exact ext2 (by simp; dsimp [v0, w0] at e0; linarith) (by simp; dsimp [v1, w1] at e1; linarith)

private lemma alt_cr (a b c O : ℝ²) (hb : d2 a O = d2 b O) (hc : d2 a O = d2 c O) (h : cr a b (a + b + c - O - O) = 0) :
    (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) = 0 ∨
    (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1) = 0 := by
  unfold cr at h; unfold d2 at hb hc; simp only [PiLp.add_apply, PiLp.sub_apply] at h
  have E1 : (a 0 + b 0 - 2 * O 0) * (b 0 - a 0) + (a 1 + b 1 - 2 * O 1) * (b 1 - a 1) = 0 := by linear_combination -hb
  have E2 : (b 0 + c 0 - 2 * O 0) * (c 0 - b 0) + (b 1 + c 1 - 2 * O 1) * (c 1 - b 1) = 0 := by linear_combination hb - hc
  rcases mul_eq_zero.mp (by
      linear_combination ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * E2 - (-(b 1 - a 1) * (c 0 - b 0) + (b 0 - a 0) * (c 1 - b 1)) * h -
        ((b 0 - a 0) * (c 0 - b 0) + (b 1 - a 1) * (c 1 - b 1)) * E1 :
      ((b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)) *
      ((b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) - ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)) = 0) with k | k
  · exact Or.inl k
  · exact Or.inr (by linear_combination -k)

private lemma radius_mem (P : Set ℝ²) [Finite P] (a b c z : ℝ²) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hz1 : d2 a z = d2 b z) (hz2 : d2 a z = d2 c z) :
    dist a z ∈ Erdos831.circleRadii P := by
  refine ⟨⟨z, dist a z⟩, ?_, rfl⟩
  change 3 ≤ {p ∈ P | p ∈ (⟨z, dist a z⟩ : Sphere ℝ²)}.ncard
  rw [← (Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩ : ({a, b, c} : Set ℝ²).ncard = 3)]
  refine Set.ncard_le_ncard (fun p hp => ?_) ((Set.toFinite P).subset fun _ hp => hp.1)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨ha, mem_sphere.mpr rfl⟩
  · exact ⟨hb, mem_sphere.mpr ((dist_eq_iff ..).mpr hz1.symm)⟩
  · exact ⟨hc, mem_sphere.mpr ((dist_eq_iff ..).mpr hz2.symm)⟩

theorem OMA.solution : type_of% @Erdos831.erdos_831.variants.szekeres := by
  intro x₁ x₂ x₃ hcol hright
  have right_dot {a b c : ℝ²} (h : (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) = 0) : ∠ b a c = Real.pi / 2 := by
    unfold EuclideanGeometry.angle; rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two]; linear_combination h
  have N0 : cr x₁ x₂ x₃ ≠ 0 := fun h => hcol ((cr_iff_collinear ..).mp h)
  have nR1 : (x₂ 0 - x₁ 0) * (x₃ 0 - x₁ 0) + (x₂ 1 - x₁ 1) * (x₃ 1 - x₁ 1) ≠ 0 := fun h => hright (Or.inl (right_dot h))
  have nR2 : (x₁ 0 - x₂ 0) * (x₃ 0 - x₂ 0) + (x₁ 1 - x₂ 1) * (x₃ 1 - x₂ 1) ≠ 0 := fun h => hright (Or.inr (Or.inl (right_dot h)))
  have nR3 : (x₂ 0 - x₃ 0) * (x₁ 0 - x₃ 0) + (x₂ 1 - x₃ 1) * (x₁ 1 - x₃ 1) ≠ 0 := fun h => hright (Or.inr (Or.inr (right_dot h)))
  have h12 : x₁ ≠ x₂ := fun e => N0 (by rw [e]; unfold cr; ring)
  have h13 : x₁ ≠ x₃ := fun e => N0 (by rw [e]; unfold cr; ring)
  have h23 : x₂ ≠ x₃ := fun e => N0 (by rw [e]; unfold cr; ring)
  obtain ⟨O, hO2, hO3⟩ := circumcenter_ex x₁ x₂ x₃ N0
  have hO23 : d2 x₂ O = d2 x₃ O := hO2.symm.trans hO3
  set H : ℝ² := x₁ + x₂ + x₃ - O - O with hH
  set c12 : ℝ² := x₁ + x₂ - O with hc12; set c13 : ℝ² := x₁ + x₃ - O with hc13; set c23 : ℝ² := x₂ + x₃ - O with hc23
  have N1 : cr x₁ x₂ H ≠ 0 := fun h => (alt_cr x₁ x₂ x₃ O hO2 hO3 h).elim nR1 nR2
  have N2 : cr x₁ x₃ H ≠ 0 := fun h => (alt_cr x₁ x₃ x₂ O hO3 hO2 (by rwa [show H = x₁ + x₃ + x₂ - O - O by rw [hH]; abel] at h)).elim
    (fun h' => nR1 (by linear_combination h')) fun h' => nR3 (by linear_combination h')
  have N3 : cr x₂ x₃ H ≠ 0 := fun h => (alt_cr x₂ x₃ x₁ O hO23 hO2.symm (by rwa [show H = x₂ + x₃ + x₁ - O - O by rw [hH]; abel] at h)).elim
    (fun h' => nR2 (by linear_combination h')) fun h' => nR3 (by linear_combination h')
  have hH1 : H ≠ x₁ := fun h => N1 (by rw [h]; unfold cr; ring)
  have hH2 : H ≠ x₂ := fun h => N1 (by rw [h]; unfold cr; ring)
  have hH3 : H ≠ x₃ := fun h => N2 (by rw [h]; unfold cr; ring)
  have f12a : d2 x₁ c12 = d2 x₂ c12 := by simp [d2, hc12] at hO2 ⊢; linear_combination -hO2
  have f12b : d2 x₁ c12 = d2 H c12 := by simp [d2, hc12, hH] at hO23 ⊢; linear_combination hO23
  have f12c : d2 x₁ c12 = d2 x₁ O := by simp [d2, hc12] at hO2 ⊢; linear_combination -hO2
  have f13a : d2 x₁ c13 = d2 x₃ c13 := by simp [d2, hc13] at hO3 ⊢; linear_combination -hO3
  have f13b : d2 x₁ c13 = d2 H c13 := by simp [d2, hc13, hH] at hO23 ⊢; linear_combination -hO23
  have f13c : d2 x₁ c13 = d2 x₁ O := by simp [d2, hc13] at hO3 ⊢; linear_combination -hO3
  have f23a : d2 x₂ c23 = d2 x₃ c23 := by simp [d2, hc23] at hO23 ⊢; linear_combination -hO23
  have f23b : d2 x₂ c23 = d2 H c23 := by simp [d2, hc23, hH] at hO3 ⊢; linear_combination -hO3
  have f23c : d2 x₂ c23 = d2 x₁ O := by simp [d2, hc23] at hO3 ⊢; linear_combination -hO3
  have srad {a b c z : ℝ²} (hcr : cr a b c ≠ 0) (hb : d2 a z = d2 b z) (hc : d2 a z = d2 c z)
      (s : Sphere ℝ²) (ha : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s) : s.radius = dist a z := by
    rw [mem_sphere] at ha hbs hcs
    rw [← ha, uniq a b c s.center z hcr ((dist_eq_iff ..).mp (ha.trans hbs.symm)) ((dist_eq_iff ..).mp (ha.trans hcs.symm)) hb hc]
  have hHO : d2 x₁ O ≠ d2 H O := fun h => by
    have e := uniq x₁ x₂ H O c12 N1 hO2 h f12a f12b
    have e0 := congrArg (· 0) e; have e1 := congrArg (· 1) e
    simp only [hc12, PiLp.add_apply, PiLp.sub_apply] at e0 e1
    unfold d2 at hO3; exact nR3 (by linear_combination -hO3 + (x₃ 0 - x₁ 0) * e0 + (x₃ 1 - x₁ 1) * e1)
  refine ⟨H, ⟨by simp [hH1, hH2, hH3], ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
    intro hc; have hc := (cr_iff_collinear ..).mpr hc
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      first | exact hxy rfl | exact hyz rfl | exact hxz rfl
            | exact N0 (by unfold cr at hc ⊢; linear_combination hc) | exact N0 (by unfold cr at hc ⊢; linear_combination -hc)
            | exact N1 (by unfold cr at hc ⊢; linear_combination hc) | exact N1 (by unfold cr at hc ⊢; linear_combination -hc)
            | exact N2 (by unfold cr at hc ⊢; linear_combination hc) | exact N2 (by unfold cr at hc ⊢; linear_combination -hc)
            | exact N3 (by unfold cr at hc ⊢; linear_combination hc) | exact N3 (by unfold cr at hc ⊢; linear_combination -hc)
  · intro T hT hcard ⟨z, r, hz⟩
    have h4 : ({x₁, x₂, x₃, H} : Set ℝ²).ncard ≤ 4 :=
      (Set.ncard_insert_le ..).trans (Nat.add_le_add_right ((Set.ncard_insert_le ..).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le ..).trans (by rw [Set.ncard_singleton])) 1)) 1)
    rw [Set.eq_of_subset_of_ncard_le hT (hcard ▸ h4)] at hz
    have z1 := hz x₁ (by simp); have z2 := hz x₂ (by simp); have z3 := hz x₃ (by simp); have z4 := hz H (by simp)
    have e := uniq x₁ x₂ x₃ z O N0 ((dist_eq_iff ..).mp (z1.trans z2.symm)) ((dist_eq_iff ..).mp (z1.trans z3.symm)) hO2 hO3
    subst e; exact hHO ((dist_eq_iff ..).mp (z1.trans z4.symm))
  · have hR : Erdos831.circleRadii ({x₁, x₂, x₃, H} : Set ℝ²) = {dist x₁ O} := by
      ext r; simp only [Erdos831.circleRadii, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨s, hs, hr⟩ => ?_, fun e => e ▸ radius_mem _ x₁ x₂ x₃ O h12 h13 h23 (by simp) (by simp) (by simp) hO2 hO3⟩
      subst hr
      obtain ⟨a, b, c, ⟨haP, has⟩, ⟨hbP, hbs⟩, ⟨hcP, hcs⟩, hab, hac, hbc⟩ :=
        (Set.two_lt_ncard_iff ((Set.toFinite _).subset fun p hp => hp.1)).mp (by omega : 2 < {p ∈ ({x₁, x₂, x₃, H} : Set ℝ²) | p ∈ s}.ncard)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haP hbP hcP
      rcases haP with rfl | rfl | rfl | rfl <;> rcases hbP with rfl | rfl | rfl | rfl <;>
        rcases hcP with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
              | exact srad N0 hO2 hO3 s (by assumption) (by assumption) (by assumption)
              | exact (srad N1 f12a f12b s (by assumption) (by assumption) (by assumption)).trans ((dist_eq_iff ..).mpr f12c)
              | exact (srad N2 f13a f13b s (by assumption) (by assumption) (by assumption)).trans ((dist_eq_iff ..).mpr f13c)
              | exact (srad N3 f23a f23b s (by assumption) (by assumption) (by assumption)).trans ((dist_eq_iff ..).mpr f23c)
    rw [hR, Set.ncard_singleton]
  · rintro y ⟨hy, ⟨hNT, hNF⟩, hcard⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy; obtain ⟨hy1, hy2, hy3⟩ : y ≠ x₁ ∧ y ≠ x₂ ∧ y ≠ x₃ := hy
    obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp hcard
    have hRmem : dist x₁ O = r := by
      have := radius_mem ({x₁, x₂, x₃, y} : Set ℝ²) x₁ x₂ x₃ O h12 h13 h23 (by simp) (by simp) (by simp) hO2 hO3
      rwa [hr, Set.mem_singleton_iff] at this
    have hcosp : d2 x₁ O ≠ d2 y O := fun h => by
      have h4 : ({x₁, x₂, x₃, y} : Set ℝ²).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp [h12, h13, hy1.symm]),
          Set.ncard_insert_of_notMem (by simp [h23, hy2.symm]), Set.ncard_pair hy3.symm]
      refine hNF _ le_rfl h4 ⟨O, dist x₁ O, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rfl
      · exact (dist_eq_iff ..).mpr hO2.symm
      · exact (dist_eq_iff ..).mpr hO3.symm
      · exact (dist_eq_iff ..).mpr h.symm
    have side (b : ℝ²) (hb1 : x₁ ≠ b) (hbO : d2 x₁ O = d2 b O) (hby : b ≠ y) (hbmem : b ∈ ({x₁, x₂, x₃, y} : Set ℝ²))
        (hcr : cr x₁ b y ≠ 0) : d2 x₁ (x₁ + b - O) = d2 y (x₁ + b - O) := by
      obtain ⟨c, hc1, hc2⟩ := circumcenter_ex x₁ b y hcr
      have hcmem := radius_mem ({x₁, x₂, x₃, y} : Set ℝ²) x₁ b y c hb1 hy1.symm hby (by simp) hbmem (by simp) hc1 hc2
      rw [hr, Set.mem_singleton_iff, ← hRmem] at hcmem
      rcases two_centers x₁ b c O hb1 hc1 hbO ((dist_eq_iff ..).mp hcmem) with rfl | rfl
      · exact absurd hc2 hcosp
      · exact hc2
    have s12 := side x₂ h12 hO2 hy2.symm (by simp) fun h => hNT (by simp) (by simp) (by simp) h12 hy2.symm hy1.symm ((cr_iff_collinear ..).mp h)
    have s13 := side x₃ h13 hO3 hy3.symm (by simp) fun h => hNT (by simp) (by simp) (by simp) h13 hy3.symm hy1.symm ((cr_iff_collinear ..).mp h)
    have hcc : d2 x₁ (x₁ + x₃ - O) = d2 x₁ (x₁ + x₂ - O) := by simp [d2] at hO2 hO3 ⊢; linear_combination hO2 - hO3
    rcases two_centers x₁ y (x₁ + x₃ - O) (x₁ + x₂ - O) hy1.symm s13 s12 hcc with e | e
    · exact (h23 (by linear_combination (norm := abel) -e)).elim
    · rw [hH]; linear_combination (norm := abel) -e
