import OMAReductions.R_Erdos101_erdos_101_R34
/- References:
Pappus of Alexandria, Collection, Book VII, proposition 139, circa 4th century, https://geometor.github.io/pappus/theorems/hexagon-theorem/index.html
Open Math Agents, coordinate line membership in Erdos101.erdos_101.R33.H1.lean, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R33.H1.lean
-/

/-! Affine Pappus collinearity and its application to disjoint four-point lines. -/

open EuclideanGeometry AffineSubspace
open scoped Classical

namespace R34Pappus

private structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ

private noncomputable def lift (a : ℝ²) : Triple := ⟨a 0, a 1, 1⟩

private noncomputable def cross (a b : Triple) : Triple :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

private noncomputable def dot (a b : Triple) : ℝ :=
  a.x * b.x + a.y * b.y + a.z * b.z

private noncomputable def mix (s : ℝ) (a : Triple) (t : ℝ) (b : Triple) : Triple :=
  ⟨s * a.x + t * b.x, s * a.y + t * b.y, s * a.z + t * b.z⟩

private noncomputable def scale (s : ℝ) (a : Triple) : Triple :=
  ⟨s * a.x, s * a.y, s * a.z⟩

private lemma triple_eq {a b : Triple}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  congr

private lemma cross_mix_left (s t : ℝ) (a b c : Triple) :
    cross (mix s a t b) c = mix s (cross a c) t (cross b c) := by
  apply triple_eq <;> dsimp [cross, mix] <;> ring

private lemma cross_mix_right (s t : ℝ) (a b c : Triple) :
    cross a (mix s b t c) = mix s (cross a b) t (cross a c) := by
  apply triple_eq <;> dsimp [cross, mix] <;> ring

private lemma cross_dot_cross (a b c d : Triple) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  dsimp [cross, dot]
  ring

private lemma scaled_det (u v w : ℝ) (a b c : Triple) :
    dot (cross (scale u a) (scale v b)) (scale w c) =
      (u * v * w) * dot (cross a b) c := by
  dsimp [cross, dot, scale]
  ring

-- The four vectors are the joins of the first two vertices on each line.
private lemma pappus_identity (X Y U V : Triple) (a b c d : ℝ) :
    dot (cross (cross X Y) (cross (mix c U d X) (mix a U b Y)))
      (cross (mix c Y d V) (mix a X b V)) = 0 := by
  rw [show ∀ p q r : Triple, dot (cross p q) r = dot p (cross q r) by
    intro p q r
    dsimp [dot, cross]
    ring, cross_dot_cross]
  have hx : dot X (cross (mix c U d X) (mix a U b Y)) =
      (c * b) * dot X (cross U Y) := by
    dsimp [dot, cross, mix]
    ring
  have hy : dot Y (cross (mix c U d X) (mix a U b Y)) =
      (d * a) * dot X (cross U Y) := by
    dsimp [dot, cross, mix]
    ring
  have hx' : dot X (cross (mix c Y d V) (mix a X b V)) =
      (c * b) * dot X (cross Y V) := by
    dsimp [dot, cross, mix]
    ring
  have hy' : dot Y (cross (mix c Y d V) (mix a X b V)) =
      (d * a) * dot X (cross Y V) := by
    dsimp [dot, cross, mix]
    ring
  rw [hx, hy, hx', hy']
  ring

private lemma lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t) i = p i + t * (q i - p i) := by
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, add_comm]

private lemma lift_lineMap (p q : ℝ²) (t : ℝ) :
    lift (AffineMap.lineMap p q t) = mix (1 - t) (lift p) t (lift q) := by
  apply triple_eq <;> simp only [lift, mix, lineMap_coord] <;> ring

private noncomputable def area (a b p : ℝ²) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

private lemma lift_det (a b p : ℝ²) : dot (cross (lift a) (lift b)) (lift p) = area a b p := by
  dsimp [dot, cross, lift, area]
  ring

private lemma line_area (a b p : ℝ²) (hp : p ∈ line[ℝ, a, b]) : area a b p = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  simp only [area, lineMap_coord]
  ring

private lemma mem_line_of_area (a b p : ℝ²) (hab : a ≠ b) (hp : area a b p = 0) :
    p ∈ line[ℝ, a, b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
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

private lemma meet_scaled (L M : Triple) (p : ℝ²)
    (hL : dot L (lift p) = 0) (hM : dot M (lift p) = 0) :
    cross L M = scale (cross L M).z (lift p) := by
  apply triple_eq
  · dsimp [cross, scale, lift]
    dsimp [dot, lift] at hL hM
    linear_combination L.y * hM - M.y * hL
  · dsimp [cross, scale, lift]
    dsimp [dot, lift] at hL hM
    linear_combination M.x * hL - L.x * hM
  · simp [scale, lift]

private lemma meet (a c b d p : ℝ²) (hac : a ≠ c)
    (hb : b ∉ line[ℝ, a, c]) (hd : d ∉ line[ℝ, a, c])
    (hp : p ∈ line[ℝ, a, d]) (hq : p ∈ line[ℝ, c, b]) :
    ∃ k : ℝ, k ≠ 0 ∧ cross (cross (lift a) (lift d)) (cross (lift c) (lift b)) =
      scale k (lift p) := by
  let L := cross (lift a) (lift d)
  let M := cross (lift c) (lift b)
  have hL : dot L (lift p) = 0 := (lift_det _ _ _).trans (line_area _ _ _ hp)
  have hM : dot M (lift p) = 0 := (lift_det _ _ _).trans (line_area _ _ _ hq)
  have he := meet_scaled L M p hL hM
  refine ⟨(cross L M).z, ?_, he⟩
  intro hz
  have hzero : dot (cross L M) (cross (lift a) (lift c)) = 0 := by
    rw [he, hz]
    simp [dot, scale]
  have haL : dot L (lift a) = 0 := by dsimp [L, cross, dot]; ring
  have hcM : dot M (lift c) = 0 := by dsimp [M, cross, dot]; ring
  have hcL : dot L (lift c) = -area a c d := by rw [lift_det]; unfold area; ring
  have haM : dot M (lift a) = area a c b := by rw [lift_det]; unfold area; ring
  rw [cross_dot_cross, haL, hcM, hcL, haM, zero_mul, zero_sub, neg_eq_zero] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact hd (mem_line_of_area _ _ _ hac (neg_eq_zero.mp h))
  · exact hb (mem_line_of_area _ _ _ hac h)

private lemma collinear_in_line (a b : ℝ²) (s : Set ℝ²)
    (hs : ∀ p ∈ s, p ∈ line[ℝ, a, b]) : Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hs p hp)
  exact ⟨t, ht.symm.trans (AffineMap.lineMap_apply a b t)⟩

private lemma collinear_of_area (p q r : ℝ²) (h : area p q r = 0) :
    Collinear ℝ ({p, q, r} : Set ℝ²) := by
  by_cases hpq : p = q
  · subst q
    apply collinear_in_line p r
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  · apply collinear_in_line p q
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact mem_line_of_area _ _ _ hpq h

private lemma pappus (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (ha : a₃ ∈ line[ℝ, a₁, a₂]) (hb : b₃ ∈ line[ℝ, b₁, b₂])
    (hb₁ : b₁ ∉ line[ℝ, a₁, a₂]) (hb₂ : b₂ ∉ line[ℝ, a₁, a₂])
    (hb₃ : b₃ ∉ line[ℝ, a₁, a₂])
    (hp₁₂ : p₁₂ ∈ line[ℝ, a₁, b₂]) (hq₁₂ : p₁₂ ∈ line[ℝ, a₂, b₁])
    (hp₁₃ : p₁₃ ∈ line[ℝ, a₁, b₃]) (hq₁₃ : p₁₃ ∈ line[ℝ, a₃, b₁])
    (hp₂₃ : p₂₃ ∈ line[ℝ, a₂, b₃]) (hq₂₃ : p₂₃ ∈ line[ℝ, a₃, b₂]) :
    Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²) := by
  have e₁₃ : line[ℝ, a₁, a₃] = line[ℝ, a₁, a₂] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) ha ha₁₃
  have e₂₃ : line[ℝ, a₂, a₃] = line[ℝ, a₁, a₂] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) ha ha₂₃
  obtain ⟨k₁₂, hk₁₂, hm₁₂⟩ := meet _ _ _ _ _ ha₁₂ hb₁ hb₂ hp₁₂ hq₁₂
  obtain ⟨k₁₃, hk₁₃, hm₁₃⟩ := meet _ _ _ _ _ ha₁₃ (e₁₃.symm ▸ hb₁)
    (e₁₃.symm ▸ hb₃) hp₁₃ hq₁₃
  obtain ⟨k₂₃, hk₂₃, hm₂₃⟩ := meet _ _ _ _ _ ha₂₃ (e₂₃.symm ▸ hb₂)
    (e₂₃.symm ▸ hb₃) hp₂₃ hq₂₃
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  have hdet := pappus_identity (cross (lift a₁) (lift b₂)) (cross (lift a₂) (lift b₁))
    (cross (lift a₁) (lift b₁)) (cross (lift a₂) (lift b₂)) (1 - s) s (1 - t) t
  rw [← cross_mix_left, ← cross_mix_right, ← cross_mix_left, ← cross_mix_right,
    ← lift_lineMap, ← lift_lineMap, hs, ht, hm₁₂, hm₁₃, hm₂₃, scaled_det, lift_det] at hdet
  exact collinear_of_area _ _ _ ((mul_eq_zero.mp hdet).resolve_left
    (mul_ne_zero (mul_ne_zero hk₁₂ hk₁₃) hk₂₃))

private lemma off_of_disjoint (S : Finset ℝ²) (L M : AffineSubspace ℝ ℝ²)
    (hd : Disjoint (S.filter fun p => p ∈ L) (S.filter fun p => p ∈ M))
    {p : ℝ²} (hp : p ∈ S) (hL : p ∈ L) : p ∉ M := by
  intro hM
  exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨hp, hL⟩)
    (Finset.mem_filter.mpr ⟨hp, hM⟩)

end R34Pappus

open R34Pappus

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R34.H1 := by
  classical
  constructor
  · intro a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha₁₂ ha₁₃ ha₂₃ _ _ _ ha hb _ _ _
      hb₁ hb₂ hb₃ hp₁₂ hq₁₂ hp₁₃ hq₁₃ hp₂₃ hq₂₃
    exact pappus a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha₁₂ ha₁₃ ha₂₃ ha hb
      hb₁ hb₂ hb₃ hp₁₂ hq₁₂ hp₁₃ hq₁₃ hp₂₃ hq₂₃
  · intro S L₁ L₂ hL₁ hL₂ _ hd a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃
      _ ha₁ _ ha₂ _ ha₃ hb₁S hb₁ hb₂S hb₂ hb₃S hb₃ ha₁₂ ha₁₃ ha₂₃ hb₁₂ _ _
      hp₁₂ hq₁₂ hp₁₃ hq₁₃ hp₂₃ hq₂₃
    have e₁ := OMA.R_Erdos101_erdos_101_R34.line_through hL₁ ha₁ ha₂ ha₁₂
    have e₂ := OMA.R_Erdos101_erdos_101_R34.line_through hL₂ hb₁ hb₂ hb₁₂
    have off {p : ℝ²} (hp : p ∈ S) (hL : p ∈ L₂) : p ∉ L₁ :=
      off_of_disjoint S L₂ L₁ hd.symm hp hL
    exact pappus a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha₁₂ ha₁₃ ha₂₃
      (e₁.symm ▸ ha₃) (e₂.symm ▸ hb₃)
      (e₁.symm ▸ off hb₁S hb₁) (e₁.symm ▸ off hb₂S hb₂) (e₁.symm ▸ off hb₃S hb₃)
      hp₁₂ hq₁₂ hp₁₃ hq₁₃ hp₂₃ hq₂₃
