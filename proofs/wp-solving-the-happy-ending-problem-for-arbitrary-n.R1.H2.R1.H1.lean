import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1

-- Step wp-solving-the-happy-ending-problem-for-arbitrary-n.R1.H2.R1.H1: hypothesis H1 of reduction wp-solving-the-happy-ending-problem-for-arbitrary-n.R1.H2_R1
-- Credit: @scipher888

namespace OMA.HappyEnding45

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Signed twice-area (2D cross product) of the oriented triangle `(a, b, c)`. -/
def orient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma orient_self_left (a b : Plane) : orient a a b = 0 := by
  unfold orient; ring

lemma orient_self_right (a b : Plane) : orient a b b = 0 := by
  unfold orient; ring

lemma orient_self_mid (a b : Plane) : orient a b a = 0 := by
  unfold orient; ring

lemma orient_swap_bc (a b c : Plane) : orient a c b = -orient a b c := by
  unfold orient; ring

lemma orient_swap_ab (a b c : Plane) : orient b a c = -orient a b c := by
  unfold orient; ring

lemma orient_cycle (a b c : Plane) : orient b c a = orient a b c := by
  unfold orient; ring

lemma orient_swap_ac (a b c : Plane) : orient c b a = -orient a b c := by
  unfold orient; ring

lemma orient_affine (a b x y : Plane) {t s : ℝ} (hts : t + s = 1) :
    orient a b (t • x + s • y) = t * orient a b x + s * orient a b y := by
  unfold orient
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : t * x 0 + s * y 0 - a 0 = t * (x 0 - a 0) + s * (y 0 - a 0) := by
    calc t * x 0 + s * y 0 - a 0 = t * x 0 + s * y 0 - (t + s) * a 0 := by rw [hts, one_mul]
      _ = t * (x 0 - a 0) + s * (y 0 - a 0) := by ring
  have h2 : t * x 1 + s * y 1 - a 1 = t * (x 1 - a 1) + s * (y 1 - a 1) := by
    calc t * x 1 + s * y 1 - a 1 = t * x 1 + s * y 1 - (t + s) * a 1 := by rw [hts, one_mul]
      _ = t * (x 1 - a 1) + s * (y 1 - a 1) := by ring
  rw [h1, h2]
  ring

lemma orient_bary_sum (a b c p : Plane) :
    orient p b c + orient a p c + orient a b p = orient a b c := by
  unfold orient; ring

lemma orient_bary_eq (a b c p : Plane) :
    orient a b c • p = orient p b c • a + orient a p c • b + orient a b p • c := by
  apply plane_ext <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orient]
    ring

lemma collinear_of_orient_eq_zero {a b c : Plane} (h : orient a b c = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  by_cases hab : b = a
  · refine ⟨c - a, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hab]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨b - a, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hab (plane_ext (by linarith [hall.1]) (by linarith [hall.2]))
      rcases hne with h0 | h1
      · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
        apply plane_ext
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp; ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          unfold orient at h
          field_simp; linarith
      · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
        apply plane_ext
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          unfold orient at h
          field_simp; linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp; ring

lemma orient_ne_zero_of_gp {S : Finset Plane} (hG : GeneralPosition S)
    {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : orient a b c ≠ 0 := by
  intro hz
  have hsub : ({a, b, c} : Finset Plane) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hcol := collinear_of_orient_eq_zero hz
  have hcoe : (({a, b, c} : Finset Plane) : Set Plane) = {a, b, c} := by simp
  rw [← hcoe] at hcol
  exact hG {a, b, c} hsub hcard hcol

lemma convex_orient_nonneg (a b : Plane) : Convex ℝ {x : Plane | 0 ≤ orient a b x} := by
  intro x hx y hy t s ht hs hts
  change 0 ≤ orient a b (t • x + s • y)
  rw [orient_affine a b x y hts]
  exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hs hy)

lemma convex_orient_nonpos (a b : Plane) : Convex ℝ {x : Plane | orient a b x ≤ 0} := by
  intro x hx y hy t s ht hs hts
  change orient a b (t • x + s • y) ≤ 0
  rw [orient_affine a b x y hts]
  have h1 : t * orient a b x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hx
  have h2 : s * orient a b y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hy
  linarith

lemma convex_eq_or_orient_pos (p q : Plane) :
    Convex ℝ {x : Plane | x = q ∨ 0 < orient p q x} := by
  intro x hx y hy t s ht hs hts
  change t • x + s • y = q ∨ 0 < orient p q (t • x + s • y)
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have hs1 : s = 1 := by linarith
    subst hs1; simpa using hy
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1; simpa using hx
  rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
  · left; rw [← add_smul, hts, one_smul]
  · right; rw [orient_affine _ _ _ _ hts, orient_self_right]; nlinarith
  · right; rw [orient_affine _ _ _ _ hts, orient_self_right]; nlinarith
  · right; rw [orient_affine _ _ _ _ hts]; nlinarith

lemma convex_eq_or_orient_neg (p q : Plane) :
    Convex ℝ {x : Plane | x = q ∨ orient p q x < 0} := by
  intro x hx y hy t s ht hs hts
  change t • x + s • y = q ∨ orient p q (t • x + s • y) < 0
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have hs1 : s = 1 := by linarith
    subst hs1; simpa using hy
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1; simpa using hx
  rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
  · left; rw [← add_smul, hts, one_smul]
  · right; rw [orient_affine _ _ _ _ hts, orient_self_right]; nlinarith
  · right; rw [orient_affine _ _ _ _ hts, orient_self_right]; nlinarith
  · right; rw [orient_affine _ _ _ _ hts]; nlinarith

lemma not_mem_convexHull_of_strict_pos {A : Finset Plane} {p q : Plane}
    (hpq : p ≠ q) (hA : ∀ r ∈ A, r = q ∨ 0 < orient p q r) :
    p ∉ convexHull ℝ (A : Set Plane) := by
  intro hmem
  have hsub : convexHull ℝ (A : Set Plane) ⊆ {x : Plane | x = q ∨ 0 < orient p q x} :=
    convexHull_min (fun r hr => hA r hr) (convex_eq_or_orient_pos p q)
  rcases hsub hmem with rfl | hpos
  · exact hpq rfl
  · rw [orient_self_mid] at hpos; linarith

lemma not_mem_convexHull_of_strict_neg {A : Finset Plane} {p q : Plane}
    (hpq : p ≠ q) (hA : ∀ r ∈ A, r = q ∨ orient p q r < 0) :
    p ∉ convexHull ℝ (A : Set Plane) := by
  intro hmem
  have hsub : convexHull ℝ (A : Set Plane) ⊆ {x : Plane | x = q ∨ orient p q x < 0} :=
    convexHull_min (fun r hr => hA r hr) (convex_eq_or_orient_neg p q)
  rcases hsub hmem with rfl | hneg
  · exact hpq rfl
  · rw [orient_self_mid] at hneg; linarith

lemma not_mem_convexHull_of_sep_pos {A : Finset Plane} {a b p : Plane}
    (hp : orient a b p < 0) (hA : ∀ r ∈ A, 0 ≤ orient a b r) :
    p ∉ convexHull ℝ (A : Set Plane) := by
  intro hmem
  have hsub : convexHull ℝ (A : Set Plane) ⊆ {x : Plane | 0 ≤ orient a b x} :=
    convexHull_min (fun r hr => hA r hr) (convex_orient_nonneg a b)
  have h0 : 0 ≤ orient a b p := hsub hmem
  linarith

lemma not_mem_convexHull_of_sep_neg {A : Finset Plane} {a b p : Plane}
    (hp : 0 < orient a b p) (hA : ∀ r ∈ A, orient a b r ≤ 0) :
    p ∉ convexHull ℝ (A : Set Plane) := by
  intro hmem
  have hsub : convexHull ℝ (A : Set Plane) ⊆ {x : Plane | orient a b x ≤ 0} :=
    convexHull_min (fun r hr => hA r hr) (convex_orient_nonpos a b)
  have h0 : orient a b p ≤ 0 := hsub hmem
  linarith

lemma mem_convexHull_tri_of_orient_pos {a b c p : Plane}
    (habc : 0 < orient a b c)
    (h1 : 0 ≤ orient p b c) (h2 : 0 ≤ orient a p c) (h3 : 0 ≤ orient a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  set D := orient a b c
  set wa := orient p b c / D
  set wb := orient a p c / D
  set wc := orient a b p / D
  have hD : 0 < D := habc
  have hwa : 0 ≤ wa := div_nonneg h1 hD.le
  have hwb : 0 ≤ wb := div_nonneg h2 hD.le
  have hwc : 0 ≤ wc := div_nonneg h3 hD.le
  have hsum : wa + wb + wc = 1 := by
    have hs := orient_bary_sum a b c p
    dsimp [wa, wb, wc, D]
    rw [← add_div, ← add_div, hs, div_self hD.ne']
  have hp_eq : wa • a + wb • b + wc • c = p := by
    have he := orient_bary_eq a b c p
    have hDne : D ≠ 0 := hD.ne'
    apply plane_ext
    · have hi := congrArg (fun x : Plane => x 0) he
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      dsimp [wa, wb, wc, D]
      rw [← mul_div_right_comm, ← mul_div_right_comm, ← mul_div_right_comm, ← add_div, ← add_div,
          ← hi, mul_div_cancel_left₀ _ hDne]
    · have hi := congrArg (fun x : Plane => x 1) he
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      dsimp [wa, wb, wc, D]
      rw [← mul_div_right_comm, ← mul_div_right_comm, ← mul_div_right_comm, ← add_div, ← add_div,
          ← hi, mul_div_cancel_left₀ _ hDne]
  have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
  have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
  have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
  rw [← hp_eq]
  by_cases hwc1 : wc = 1
  · have hwa0 : wa = 0 := by linarith
    have hwb0 : wb = 0 := by linarith
    simpa [hwa0, hwb0, hwc1] using hc_mem
  · have h1wc : 0 < 1 - wc := by
      have : wc ≤ 1 := by linarith
      exact sub_pos.mpr (lt_of_le_of_ne this hwc1)
    have hab_sum : wa / (1 - wc) + wb / (1 - wc) = 1 := by
      field_simp [h1wc.ne']; linarith
    have hab_mem : (wa / (1 - wc)) • a + (wb / (1 - wc)) • b ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
      convex_convexHull ℝ _ ha_mem hb_mem (div_nonneg hwa h1wc.le) (div_nonneg hwb h1wc.le) hab_sum
    have hcomb := convex_convexHull ℝ _ hab_mem hc_mem h1wc.le hwc (by linarith)
    convert hcomb using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1wc.ne', mul_div_cancel₀ _ h1wc.ne']

/-- Convex position is hereditary. -/
lemma convexPosition_subset {T H : Finset Plane} (hTH : T ⊆ H) (hH : ConvexPosition H) :
    ConvexPosition T := by
  intro p hp hmem
  apply hH p (hTH hp)
  have hsub : ((T.erase p : Finset Plane) : Set Plane) ⊆ ((H.erase p : Finset Plane) : Set Plane) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hTH hx.2⟩
  exact convexHull_mono hsub hmem

/-- Every finite set `S` contains a subset `H` in convex position with the same convex hull. -/
lemma exists_min_hull (S : Finset Plane) :
    ∃ H ⊆ S, convexHull ℝ (H : Set Plane) = convexHull ℝ (S : Set Plane) ∧ ConvexPosition H := by
  classical
  have hP : ∃ n, ∃ H ⊆ S, H.card = n ∧ convexHull ℝ (H : Set Plane) = convexHull ℝ (S : Set Plane) :=
    ⟨S.card, S, Finset.Subset.rfl, rfl, rfl⟩
  let m := Nat.find hP
  obtain ⟨H, hHS, hHcard, hHhull⟩ := Nat.find_spec hP
  refine ⟨H, hHS, hHhull, ?_⟩
  intro p hp hmem
  have hsub_eq : convexHull ℝ ((H.erase p : Finset Plane) : Set Plane) = convexHull ℝ (H : Set Plane) := by
    apply Set.Subset.antisymm
    · exact convexHull_mono (by intro x hx; simp only [Finset.mem_coe, Finset.mem_erase] at hx; exact hx.2)
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      by_cases hxp : x = p
      · subst hxp; exact hmem
      · exact subset_convexHull ℝ _ (by simp only [Finset.mem_coe, Finset.mem_erase]; exact ⟨hxp, hx⟩)
  have hlt : (H.erase p).card < m := by
    have hpos : 0 < H.card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [Finset.card_erase_of_mem hp, hHcard]; omega
  exact Nat.find_min hP hlt ⟨H.erase p, (Finset.erase_subset p H).trans hHS, rfl, hsub_eq.trans hHhull⟩

lemma mem_hull_not_mem_convexHull_erase_S {S H : Finset Plane} {a : Plane}
    (_hHS : H ⊆ S) (hHhull : convexHull ℝ (H : Set Plane) = convexHull ℝ (S : Set Plane))
    (hHconv : ConvexPosition H) (haH : a ∈ H) :
    a ∉ convexHull ℝ ((S.erase a : Finset Plane) : Set Plane) := by
  classical
  let C : Set Plane := convexHull ℝ ((H.erase a : Finset Plane) : Set Plane)
  let K : Set Plane := {x | ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∃ y ∈ C, x = t • a + (1 - t) • y}
  have hCconv : Convex ℝ C := convex_convexHull ℝ _
  have hKconv : Convex ℝ K := by
    rintro x ⟨t1, ht10, ht11, y1, hy1, rfl⟩ z ⟨t2, ht20, ht21, y2, hy2, rfl⟩ α β hα hβ hαβ
    set t := α * t1 + β * t2
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : t < 1 := by
      rcases eq_or_lt_of_le hα with rfl | hα'
      · have hβ1 : β = 1 := by linarith
        dsimp [t]; rw [hβ1]; linarith
      · have : α * t1 < α * 1 := mul_lt_mul_of_pos_left ht11 hα'
        have : β * t2 ≤ β * 1 := mul_le_mul_of_nonneg_left ht21.le hβ
        dsimp [t]; linarith
    have h1t : 0 < 1 - t := by linarith
    set u := α * (1 - t1) / (1 - t)
    set v := β * (1 - t2) / (1 - t)
    have hu : 0 ≤ u := div_nonneg (mul_nonneg hα (by linarith)) h1t.le
    have hv : 0 ≤ v := div_nonneg (mul_nonneg hβ (by linarith)) h1t.le
    have huv : u + v = 1 := by
      dsimp [u, v]
      rw [← add_div, div_eq_one_iff_eq h1t.ne']
      dsimp [t]; linarith
    refine ⟨t, ht0, ht1, u • y1 + v • y2, hCconv hy1 hy2 hu hv huv, ?_⟩
    have h1u : (1 - t) * u = α * (1 - t1) := mul_div_cancel₀ _ h1t.ne'
    have h1v : (1 - t) * v = β * (1 - t2) := mul_div_cancel₀ _ h1t.ne'
    simp only [smul_add, smul_smul, h1u, h1v, t, add_smul]
    abel
  have hAKconv : Convex ℝ ({a} ∪ K) := by
    intro x hx y hy α β hα hβ hαβ
    rcases eq_or_lt_of_le hα with rfl | hα'
    · have hβ1 : β = 1 := by linarith
      subst hβ1; simpa using hy
    rcases eq_or_lt_of_le hβ with rfl | hβ'
    · have hα1 : α = 1 := by linarith
      subst hα1; simpa using hx
    rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
    · left; rw [Set.mem_singleton_iff, ← add_smul, hαβ, one_smul]
    · right
      rcases hyK with ⟨t2, ht20, ht21, y2, hy2, rfl⟩
      refine ⟨α + β * t2, by nlinarith, by nlinarith, y2, hy2, ?_⟩
      have h1 : 1 - (α + β * t2) = β * (1 - t2) := by linarith
      apply plane_ext <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [h1]; ring
    · right
      rcases hxK with ⟨t1, ht10, ht11, y1, hy1, rfl⟩
      refine ⟨α * t1 + β, by nlinarith, by nlinarith, y1, hy1, ?_⟩
      have h1 : 1 - (α * t1 + β) = α * (1 - t1) := by linarith
      apply plane_ext <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [h1]; ring
    · right; exact hKconv hxK hyK hα hβ hαβ
  have hHsub : (H : Set Plane) ⊆ {a} ∪ K := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      refine ⟨0, le_refl 0, zero_lt_one, x, subset_convexHull ℝ _ ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_erase]
      exact ⟨hxa, hx⟩
  have hShull : convexHull ℝ (S : Set Plane) ⊆ {a} ∪ K := by
    rw [← hHhull]
    exact convexHull_min hHsub hAKconv
  have hSerase : ((S.erase a : Finset Plane) : Set Plane) ⊆ K := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_erase] at hx
    rcases hShull (subset_convexHull ℝ _ hx.2) with hxa | hxK
    · exact absurd hxa hx.1
    · exact hxK
  intro hmem
  rcases convexHull_min hSerase hKconv hmem with ⟨t, ht0, ht1, y, hyC, heq⟩
  have hay : a = y := by
    apply plane_ext
    · have hi := congrArg (fun x : Plane => x 0) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      nlinarith
    · have hi := congrArg (fun x : Plane => x 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      nlinarith
  rw [← hay] at hyC
  exact hHconv a haH hyC

lemma card_hull_ge_three {S H : Finset Plane} (hG : GeneralPosition S)
    (h3 : 3 ≤ S.card) (hHS : H ⊆ S) (hHhull : convexHull ℝ (H : Set Plane) = convexHull ℝ (S : Set Plane)) :
    3 ≤ H.card := by
  by_contra hlt
  have hle : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h3
  have hTcol : Collinear ℝ (T : Set Plane) := by
    rcases hle with h0 | h1 | h2
    · have hHe : H = ∅ := Finset.card_eq_zero.mp h0
      rw [hHe] at hHhull
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hmem := subset_convexHull ℝ (S : Set Plane) (hTS hx)
      rw [← hHhull] at hmem
      simp at hmem
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hsub : (T : Set Plane) ⊆ ({a} : Set Plane) := by
        intro x hx
        have hmem : x ∈ convexHull ℝ (({a} : Finset Plane) : Set Plane) := by
          have := subset_convexHull ℝ (S : Set Plane) (hTS hx)
          rwa [← hHhull] at this
        simpa using hmem
      exact (collinear_singleton ℝ a).subset hsub
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, fun x hx => ?_⟩
      have hmem : x ∈ convexHull ℝ ({a, b} : Set Plane) := by
        have := subset_convexHull ℝ (S : Set Plane) (hTS hx)
        rw [← hHhull] at this
        simpa using this
      rw [convexHull_pair] at hmem
      rcases hmem with ⟨t, s, _, _, hts, rfl⟩
      refine ⟨s, ?_⟩
      apply plane_ext <;>
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have ht : t = 1 - s := by linarith
        rw [ht]; ring
  exact hG T hTS hTcard hTcol

/-- Esther Klein's theorem (1933): any 5 points in general position contain a convex 4-gon. -/
lemma happy_ending_4 (S : Finset Plane) (hcard : S.card = 5) (hG : GeneralPosition S) :
    ∃ T ⊆ S, T.card = 4 ∧ ConvexPosition T := by
  classical
  obtain ⟨H, hHS, hHhull, hHconv⟩ := exists_min_hull S
  have hH3 : 3 ≤ H.card := card_hull_ge_three hG (by omega) hHS hHhull
  by_cases hH4 : 4 ≤ H.card
  · obtain ⟨T, hTH, hT4⟩ := Finset.exists_subset_card_eq hH4
    exact ⟨T, hTH.trans hHS, hT4, convexPosition_subset hTH hHconv⟩
  · have hHcard : H.card = 3 := by omega
    have hIcard : (S \ H).card = 2 := by rw [Finset.card_sdiff_of_subset hHS, hcard, hHcard]
    obtain ⟨d, e, hde, hIH⟩ := Finset.card_eq_two.mp hIcard
    have hdS : d ∈ S := (Finset.mem_sdiff.mp (by rw [hIH]; simp)).1
    have heS : e ∈ S := (Finset.mem_sdiff.mp (by rw [hIH]; simp)).1
    have hdH : d ∉ H := (Finset.mem_sdiff.mp (by rw [hIH]; simp)).2
    have heH : e ∉ H := (Finset.mem_sdiff.mp (by rw [hIH]; simp)).2
    -- Split H by sign of `orient d e`
    let Hpos := H.filter (fun x => 0 < orient d e x)
    let Hneg := H.filter (fun x => orient d e x < 0)
    have hpart : Hpos.card + Hneg.card = H.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Hpos, Hneg, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxd : x ≠ d := fun h => hdH (h ▸ hx)
          have hxe : x ≠ e := fun h => heH (h ▸ hx)
          have hne := orient_ne_zero_of_gp hG hdS heS (hHS hx) hde hxd.symm hxe.symm
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨hx, hlt⟩
          · exact Or.inl ⟨hx, hgt⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Hpos, Hneg, Finset.mem_filter] at hx1 hx2; linarith
    have hex_pair : ∃ a b, a ∈ H ∧ b ∈ H ∧ a ≠ b ∧
        ((0 < orient d e a ∧ 0 < orient d e b) ∨ (orient d e a < 0 ∧ orient d e b < 0)) := by
      by_cases hp : 2 ≤ Hpos.card
      · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq hp
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP2
        have ha := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self a {b}))
        have hb := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        exact ⟨a, b, ha.1, hb.1, hab, Or.inl ⟨ha.2, hb.2⟩⟩
      · have hn : 2 ≤ Hneg.card := by omega
        obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq hn
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP2
        have ha := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self a {b}))
        have hb := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        exact ⟨a, b, ha.1, hb.1, hab, Or.inr ⟨ha.2, hb.2⟩⟩
    obtain ⟨a, b, haH, hbH, hab, hsign⟩ := hex_pair
    have had : a ≠ d := fun h => hdH (h ▸ haH)
    have hae : a ≠ e := fun h => heH (h ▸ haH)
    have hbd : b ≠ d := fun h => hdH (h ▸ hbH)
    have hbe : b ≠ e := fun h => heH (h ▸ hbH)
    refine ⟨{a, b, d, e}, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hHS haH
      · exact hHS hbH
      · exact hdS
      · exact heS
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hde]
      · simp [hbd, hbe]
      · simp [hab, had, hae]
    · intro p hp hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_hull_not_mem_convexHull_erase_S hHS hHhull hHconv haH
          (convexHull_mono (by
            intro x hx
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            refine ⟨hx.1, ?_⟩
            rcases hx.2 with rfl | rfl | rfl | rfl
            · exact absurd rfl hx.1
            · exact hHS hbH
            · exact hdS
            · exact heS) hmem)
      · exact mem_hull_not_mem_convexHull_erase_S hHS hHhull hHconv hbH
          (convexHull_mono (by
            intro x hx
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            refine ⟨hx.1, ?_⟩
            rcases hx.2 with rfl | rfl | rfl | rfl
            · exact hHS haH
            · exact absurd rfl hx.1
            · exact hdS
            · exact heS) hmem)
      · rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact not_mem_convexHull_of_strict_pos hde (fun r hr => by
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr.2 with rfl | rfl | rfl | rfl
            · exact Or.inr ha
            · exact Or.inr hb
            · exact absurd rfl hr.1
            · exact Or.inl rfl) hmem
        · exact not_mem_convexHull_of_strict_neg hde (fun r hr => by
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr.2 with rfl | rfl | rfl | rfl
            · exact Or.inr ha
            · exact Or.inr hb
            · exact absurd rfl hr.1
            · exact Or.inl rfl) hmem
      · rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact not_mem_convexHull_of_strict_neg hde.symm (fun r hr => by
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr.2 with rfl | rfl | rfl | rfl
            · exact Or.inr (by rw [orient_swap_ab]; linarith)
            · exact Or.inr (by rw [orient_swap_ab]; linarith)
            · exact Or.inl rfl
            · exact absurd rfl hr.1) hmem
        · exact not_mem_convexHull_of_strict_pos hde.symm (fun r hr => by
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr.2 with rfl | rfl | rfl | rfl
            · exact Or.inr (by rw [orient_swap_ab]; linarith)
            · exact Or.inr (by rw [orient_swap_ab]; linarith)
            · exact Or.inl rfl
            · exact absurd rfl hr.1) hmem

/-- Open angular sector from `z` between rays `z → u` and `z → v` (for `orient z u v > 0`). -/
def inSector (z u v p : Plane) : Prop :=
  0 < orient z u p ∧ orient z v p < 0

lemma orient_plucker (z u v w p : Plane) :
    orient z u v * orient z w p = orient z p v * orient z w u + orient z u p * orient z w v := by
  unfold orient; ring

lemma orient_of_inSector_outside {z u v x : Plane}
    (hzuv : 0 < orient z u v) (hsec : inSector z u v x)
    (hout : x ∉ convexHull ℝ ({z, u, v} : Set Plane)) :
    orient u v x < 0 := by
  by_contra hge
  push Not at hge
  apply hout
  apply mem_convexHull_tri_of_orient_pos hzuv
  · rw [orient_cycle, orient_cycle]; exact hge
  · rw [orient_swap_bc]; linarith [hsec.2]
  · exact hsec.1.le

/-- Universal Sector Lemma: if two distinct extreme points `x, y ∈ H₁` lie in the same open
sector `S_{uv}(z)` (where `z, u, v ∈ S \ H₁` and `orient z u v > 0`), then `{x, y, u, v, z}`
is a convex 5-gon. -/
lemma convex5_of_two_in_sector {S H₁ : Finset Plane}
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁)
    {z u v x y : Plane}
    (hzS : z ∈ S) (huS : u ∈ S) (hvS : v ∈ S)
    (hzH : z ∉ H₁) (huH : u ∉ H₁) (hvH : v ∉ H₁)
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    (hzuv : 0 < orient z u v)
    (hxH : x ∈ H₁) (hyH : y ∈ H₁) (hxy : x ≠ y)
    (hxsec : inSector z u v x) (hysec : inSector z u v y) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  have hxz : x ≠ z := fun h => hzH (h ▸ hxH)
  have hxu : x ≠ u := fun h => huH (h ▸ hxH)
  have hxv : x ≠ v := fun h => hvH (h ▸ hxH)
  have hyz : y ≠ z := fun h => hzH (h ▸ hyH)
  have hyu : y ≠ u := fun h => huH (h ▸ hyH)
  have hyv : y ≠ v := fun h => hvH (h ▸ hyH)
  have hxout : x ∉ convexHull ℝ ({z, u, v} : Set Plane) := by
    intro hm
    apply mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hxH
    exact convexHull_mono (by
      intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      simp only [Finset.mem_coe, Finset.mem_erase]
      rcases hp with rfl | rfl | rfl
      · exact ⟨hxz.symm, hzS⟩
      · exact ⟨hxu.symm, huS⟩
      · exact ⟨hxv.symm, hvS⟩) hm
  have hyout : y ∉ convexHull ℝ ({z, u, v} : Set Plane) := by
    intro hm
    apply mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hyH
    exact convexHull_mono (by
      intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      simp only [Finset.mem_coe, Finset.mem_erase]
      rcases hp with rfl | rfl | rfl
      · exact ⟨hyz.symm, hzS⟩
      · exact ⟨hyu.symm, huS⟩
      · exact ⟨hyv.symm, hvS⟩) hm
  have hox : orient u v x < 0 := orient_of_inSector_outside hzuv hxsec hxout
  have hoy : orient u v y < 0 := orient_of_inSector_outside hzuv hysec hyout
  refine ⟨{x, y, u, v, z}, ?_, ?_, ?_⟩
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hH₁S hxH
    · exact hH₁S hyH
    · exact huS
    · exact hvS
    · exact hzS
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzv.symm]
    · simp [huv, hzu.symm]
    · simp [hyu, hyv, hyz]
    · simp [hxy, hxu, hxv, hxz]
  · intro p hp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hxH
        (convexHull_mono (by
          intro q hq; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          refine ⟨hq.1, ?_⟩
          rcases hq.2 with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hq.1
          · exact hH₁S hyH
          · exact huS
          · exact hvS
          · exact hzS) hmem)
    · exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hyH
        (convexHull_mono (by
          intro q hq; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          refine ⟨hq.1, ?_⟩
          rcases hq.2 with rfl | rfl | rfl | rfl | rfl
          · exact hH₁S hxH
          · exact absurd rfl hq.1
          · exact huS
          · exact hvS
          · exact hzS) hmem)
    · exact not_mem_convexHull_of_strict_neg hzu.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (by rw [orient_swap_ab]; linarith [hxsec.1])
        · exact Or.inr (by rw [orient_swap_ab]; linarith [hysec.1])
        · exact absurd rfl hr.1
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inl rfl) hmem
    · exact not_mem_convexHull_of_strict_pos hzv.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (by rw [orient_swap_ab]; linarith [hxsec.2])
        · exact Or.inr (by rw [orient_swap_ab]; linarith [hysec.2])
        · exact Or.inr (by rw [orient_swap_ab, orient_swap_bc]; linarith)
        · exact absurd rfl hr.1
        · exact Or.inl rfl) hmem
    · exact not_mem_convexHull_of_sep_neg (by rw [orient_cycle]; exact hzuv) (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact hox.le
        · exact hoy.le
        · rw [orient_self_mid]
        · rw [orient_self_right]
        · exact absurd rfl hr.1) hmem

lemma tri_orient_of_mem_convexHull {S : Finset Plane} (hG : GeneralPosition S)
    {a b c z : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hz : z ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (habc : 0 < orient a b c) (hz_mem : z ∈ convexHull ℝ ({a, b, c} : Set Plane)) :
    0 < orient z a b ∧ 0 < orient z b c ∧ 0 < orient z c a := by
  have h1 : 0 ≤ orient a b z := by
    have hsub : convexHull ℝ ({a, b, c} : Set Plane) ⊆ {x | 0 ≤ orient a b x} :=
      convexHull_min (fun x hx => by
        change 0 ≤ orient a b x
        rcases hx with rfl | rfl | rfl
        · rw [orient_self_mid]
        · rw [orient_self_right]
        · exact habc.le) (convex_orient_nonneg a b)
    exact hsub hz_mem
  have h2 : 0 ≤ orient b c z := by
    have hsub : convexHull ℝ ({a, b, c} : Set Plane) ⊆ {x | 0 ≤ orient b c x} :=
      convexHull_min (fun x hx => by
        change 0 ≤ orient b c x
        rcases hx with rfl | rfl | rfl
        · rw [orient_cycle]; exact habc.le
        · rw [orient_self_mid]
        · rw [orient_self_right]) (convex_orient_nonneg b c)
    exact hsub hz_mem
  have h3 : 0 ≤ orient c a z := by
    have hsub : convexHull ℝ ({a, b, c} : Set Plane) ⊆ {x | 0 ≤ orient c a x} :=
      convexHull_min (fun x hx => by
        change 0 ≤ orient c a x
        rcases hx with rfl | rfl | rfl
        · rw [orient_self_right]
        · rw [orient_cycle, orient_cycle]; exact habc.le
        · rw [orient_self_mid]) (convex_orient_nonneg c a)
    exact hsub hz_mem
  refine ⟨?_, ?_, ?_⟩
  · rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne h1 (orient_ne_zero_of_gp hG ha hb hz hab hza.symm hzb.symm).symm
  · rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne h2 (orient_ne_zero_of_gp hG hb hc hz hbc hzb.symm hzc.symm).symm
  · rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne h3 (orient_ne_zero_of_gp hG hc ha hz hac.symm hzc.symm hza.symm).symm

lemma sector_partition_tri {S : Finset Plane} (hG : GeneralPosition S)
    {a b c z h : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hz : z ∈ S) (hh : h ∈ S)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzh : z ≠ h)
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hz_mem : z ∈ convexHull ℝ ({a, b, c} : Set Plane)) :
    inSector z a b h ∨ inSector z b c h ∨ inSector z c a h := by
  have ha0 := orient_ne_zero_of_gp hG hz ha hh hza hzh hha.symm
  have hb0 := orient_ne_zero_of_gp hG hz hb hh hzb hzh hhb.symm
  have hc0 := orient_ne_zero_of_gp hG hz hc hh hzc hzh hhc.symm
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos <;>
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos <;>
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · -- all three negative: orient z h · > 0 on a, b, c, contradicting z ∈ convexHull {a, b, c}
    exfalso
    have hsub : convexHull ℝ ({a, b, c} : Set Plane) ⊆ {x | 0 < orient z h x} := by
      apply convexHull_min
      · intro x hx; change 0 < orient z h x
        rcases hx with rfl | rfl | rfl <;> (rw [orient_swap_bc]; linarith)
      · intro x hx y hy t s ht hs hts
        change 0 < orient z h (t • x + s • y)
        change 0 < orient z h x at hx
        change 0 < orient z h y at hy
        rw [orient_affine z h x y hts]
        rcases eq_or_lt_of_le ht with rfl | ht'
        · have hs1 : s = 1 := by linarith
          rw [hs1]; linarith
        · nlinarith
    have hz0 : 0 < orient z h z := hsub hz_mem
    rw [orient_self_mid] at hz0; linarith
  · exact Or.inr (Or.inr ⟨hc_pos, ha_neg⟩)
  · exact Or.inr (Or.inl ⟨hb_pos, hc_neg⟩)
  · exact Or.inr (Or.inr ⟨hc_pos, ha_neg⟩)
  · exact Or.inl ⟨ha_pos, hb_neg⟩
  · exact Or.inl ⟨ha_pos, hb_neg⟩
  · exact Or.inr (Or.inl ⟨hb_pos, hc_neg⟩)
  · -- all three positive: orient z h · < 0 on a, b, c, contradicting z ∈ convexHull {a, b, c}
    exfalso
    have hsub : convexHull ℝ ({a, b, c} : Set Plane) ⊆ {x | orient z h x < 0} := by
      apply convexHull_min
      · intro x hx; change orient z h x < 0
        rcases hx with rfl | rfl | rfl <;> (rw [orient_swap_bc]; linarith)
      · intro x hx y hy t s ht hs hts
        change orient z h (t • x + s • y) < 0
        change orient z h x < 0 at hx
        change orient z h y < 0 at hy
        rw [orient_affine z h x y hts]
        rcases eq_or_lt_of_le ht with rfl | ht'
        · have hs1 : s = 1 := by linarith
          rw [hs1]; linarith
        · nlinarith
    have hz0 : orient z h z < 0 := hsub hz_mem
    rw [orient_self_mid] at hz0; linarith

/-- Bonnice's (4, 3, 1) lemma: 4+ outer hull points around a triangle containing an interior point
always yield a convex 5-gon. -/
lemma case_431 {S H₁ : Finset Plane} (hG : GeneralPosition S)
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁) (hH₁4 : 4 ≤ H₁.card)
    {a b c z : Plane}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hzS : z ∈ S)
    (haH : a ∉ H₁) (hbH : b ∉ H₁) (hcH : c ∉ H₁) (hzH : z ∉ H₁)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (habc : 0 < orient a b c) (hz_mem : z ∈ convexHull ℝ ({a, b, c} : Set Plane)) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  classical
  obtain ⟨hzab, hzbc, hzca⟩ :=
    tri_orient_of_mem_convexHull hG haS hbS hcS hzS hab hac hbc hza hzb hzc habc hz_mem
  let S1 := H₁.filter (fun h => inSector z a b h)
  let S2 := H₁.filter (fun h => inSector z b c h)
  let S3 := H₁.filter (fun h => inSector z c a h)
  have hcov : H₁ ⊆ S1 ∪ S2 ∪ S3 := by
    intro h hh
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    have hzh : z ≠ h := fun e => hzH (e ▸ hh)
    have hha : h ≠ a := fun e => haH (e ▸ hh)
    have hhb : h ≠ b := fun e => hbH (e ▸ hh)
    have hhc : h ≠ c := fun e => hcH (e ▸ hh)
    rcases sector_partition_tri hG haS hbS hcS hzS (hH₁S hh) hza hzb hzc hzh hha hhb hhc hz_mem with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hh, h1⟩)
    · exact Or.inl (Or.inr ⟨hh, h2⟩)
    · exact Or.inr ⟨hh, h3⟩
  have hsum : H₁.card ≤ S1.card + S2.card + S3.card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 : 2 ≤ S1.card ∨ 2 ≤ S2.card ∨ 2 ≤ S3.card := by omega
  rcases h2 with h21 | h22 | h23
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h21
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hzS haS hbS hzH haH hbH hza hzb hab hzab
      hx.1 hy.1 hxy hx.2 hy.2
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h22
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hzS hbS hcS hzH hbH hcH hzb hzc hbc hzbc
      hx.1 hy.1 hxy hx.2 hy.2
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h23
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hzS hcS haS hzH hcH haH hzc hza hac.symm hzca
      hx.1 hy.1 hxy hx.2 hy.2

lemma convex5_of_same_sector_edge {S H₁ : Finset Plane}
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁)
    {z₁ z₂ u v h : Plane}
    (hz₁S : z₁ ∈ S) (hz₂S : z₂ ∈ S) (huS : u ∈ S) (hvS : v ∈ S) (hhH : h ∈ H₁)
    (hz₁H : z₁ ∉ H₁) (hz₂H : z₂ ∉ H₁) (huH : u ∉ H₁) (hvH : v ∉ H₁)
    (hz12 : z₁ ≠ z₂) (hz₁u : z₁ ≠ u) (hz₁v : z₁ ≠ v) (hz₂u : z₂ ≠ u) (hz₂v : z₂ ≠ v) (huv : u ≠ v)
    (hzu : 0 < orient z₁ z₂ u) (hzv : 0 < orient z₁ z₂ v)
    (hz₁uv : 0 < orient z₁ u v) (hz₂uv : 0 < orient z₂ u v)
    (hh1 : inSector z₁ u v h) (hh2 : inSector z₂ u v h) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  have hhz₁ : h ≠ z₁ := fun e => hz₁H (e ▸ hhH)
  have hhz₂ : h ≠ z₂ := fun e => hz₂H (e ▸ hhH)
  have hhu : h ≠ u := fun e => huH (e ▸ hhH)
  have hhv : h ≠ v := fun e => hvH (e ▸ hhH)
  have hzh : 0 < orient z₁ z₂ h := by
    have hp := orient_plucker z₁ u v z₂ h
    have h1 : 0 < orient z₁ h v := by rw [orient_swap_bc]; linarith [hh1.2]
    nlinarith [hh1.1]
  refine ⟨{z₁, z₂, u, v, h}, ?_, ?_, ?_⟩
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hz₁S
    · exact hz₂S
    · exact huS
    · exact hvS
    · exact hH₁S hhH
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hhv.symm]
    · simp [huv, hhu.symm]
    · simp [hz₂u, hz₂v, hhz₂.symm]
    · simp [hz12, hz₁u, hz₁v, hhz₁.symm]
  · intro p hp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact not_mem_convexHull_of_strict_pos hz12 (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hr.1
        · exact Or.inl rfl
        · exact Or.inr hzu
        · exact Or.inr hzv
        · exact Or.inr hzh) hmem
    · exact not_mem_convexHull_of_strict_neg hz12.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hr.1
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)) hmem
    · exact not_mem_convexHull_of_strict_neg hz₂u.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (by rw [orient_swap_ab, orient_cycle]; linarith [orient_swap_ab r z₂ p])
        · exact Or.inl rfl
        · exact absurd rfl hr.1
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith [hh2.1])) hmem
    · exact not_mem_convexHull_of_strict_pos hz₁v.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by rw [orient_swap_ab, orient_swap_bc]; linarith)
        · exact Or.inr (by rw [orient_swap_ab, orient_swap_bc]; linarith)
        · exact absurd rfl hr.1
        · exact Or.inr (by rw [orient_swap_ab]; linarith [hh1.2])) hmem
    · exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hhH
        (convexHull_mono (by
          intro q hq; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          refine ⟨hq.1, ?_⟩
          rcases hq.2 with rfl | rfl | rfl | rfl | rfl
          · exact hz₁S
          · exact hz₂S
          · exact huS
          · exact hvS
          · exact absurd rfl hq.1) hmem)

lemma convex5_of_diff_sector_u {S H₁ : Finset Plane}
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁)
    {z₁ z₂ u h₁ h₂ : Plane}
    (hz₁S : z₁ ∈ S) (hz₂S : z₂ ∈ S) (huS : u ∈ S) (hh₁H : h₁ ∈ H₁) (hh₂H : h₂ ∈ H₁)
    (hz₁H : z₁ ∉ H₁) (hz₂H : z₂ ∉ H₁) (huH : u ∉ H₁)
    (hz12 : z₁ ≠ z₂) (hz₁u : z₁ ≠ u) (hz₂u : z₂ ≠ u) (hh12 : h₁ ≠ h₂)
    (hzu : 0 < orient z₁ z₂ u) (hzh₁ : 0 < orient z₁ z₂ h₁) (hzh₂ : 0 < orient z₁ z₂ h₂)
    (h2u1 : 0 < orient z₂ u h₁) (h2u2 : 0 < orient z₂ u h₂) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  have hh₁z₁ : h₁ ≠ z₁ := fun e => hz₁H (e ▸ hh₁H)
  have hh₁z₂ : h₁ ≠ z₂ := fun e => hz₂H (e ▸ hh₁H)
  have hh₁u : h₁ ≠ u := fun e => huH (e ▸ hh₁H)
  have hh₂z₁ : h₂ ≠ z₁ := fun e => hz₁H (e ▸ hh₂H)
  have hh₂z₂ : h₂ ≠ z₂ := fun e => hz₂H (e ▸ hh₂H)
  have hh₂u : h₂ ≠ u := fun e => huH (e ▸ hh₂H)
  refine ⟨{z₁, z₂, h₁, h₂, u}, ?_, ?_, ?_⟩
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hz₁S
    · exact hz₂S
    · exact hH₁S hh₁H
    · exact hH₁S hh₂H
    · exact huS
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hh₂u]
    · simp [hh12, hh₁u]
    · simp [hh₁z₂.symm, hh₂z₂.symm, hz₂u]
    · simp [hz12, hh₁z₁.symm, hh₂z₁.symm, hz₁u]
  · intro p hp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact not_mem_convexHull_of_strict_pos hz12 (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hr.1
        · exact Or.inl rfl
        · exact Or.inr hzh₁
        · exact Or.inr hzh₂
        · exact Or.inr hzu) hmem
    · exact not_mem_convexHull_of_strict_neg hz12.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hr.1
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)) hmem
    · exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hh₁H
        (convexHull_mono (by
          intro q hq; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          refine ⟨hq.1, ?_⟩
          rcases hq.2 with rfl | rfl | rfl | rfl | rfl
          · exact hz₁S
          · exact hz₂S
          · exact absurd rfl hq.1
          · exact hH₁S hh₂H
          · exact huS) hmem)
    · exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hh₂H
        (convexHull_mono (by
          intro q hq; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          refine ⟨hq.1, ?_⟩
          rcases hq.2 with rfl | rfl | rfl | rfl | rfl
          · exact hz₁S
          · exact hz₂S
          · exact hH₁S hh₁H
          · exact absurd rfl hq.1
          · exact huS) hmem)
    · exact not_mem_convexHull_of_strict_neg hz₂u.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (by rw [orient_swap_ab, orient_cycle]; linarith [orient_swap_ab r z₂ p])
        · exact Or.inl rfl
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact absurd rfl hr.1) hmem

lemma convex5_of_diff_sector_v {S H₁ : Finset Plane}
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁)
    {z₁ z₂ v h₁ h₂ : Plane}
    (hz₁S : z₁ ∈ S) (hz₂S : z₂ ∈ S) (hvS : v ∈ S) (hh₁H : h₁ ∈ H₁) (hh₂H : h₂ ∈ H₁)
    (hz₁H : z₁ ∉ H₁) (hz₂H : z₂ ∉ H₁) (hvH : v ∉ H₁)
    (hz12 : z₁ ≠ z₂) (hz₁v : z₁ ≠ v) (hz₂v : z₂ ≠ v) (hh12 : h₁ ≠ h₂)
    (hzv : 0 < orient z₁ z₂ v) (hzh₁ : 0 < orient z₁ z₂ h₁) (hzh₂ : 0 < orient z₁ z₂ h₂)
    (h1v1 : orient z₁ v h₁ < 0) (h1v2 : orient z₁ v h₂ < 0) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  have hh₁z₁ : h₁ ≠ z₁ := fun e => hz₁H (e ▸ hh₁H)
  have hh₁z₂ : h₁ ≠ z₂ := fun e => hz₂H (e ▸ hh₁H)
  have hh₁v : h₁ ≠ v := fun e => hvH (e ▸ hh₁H)
  have hh₂z₁ : h₂ ≠ z₁ := fun e => hz₁H (e ▸ hh₂H)
  have hh₂z₂ : h₂ ≠ z₂ := fun e => hz₂H (e ▸ hh₂H)
  have hh₂v : h₂ ≠ v := fun e => hvH (e ▸ hh₂H)
  refine ⟨{z₁, z₂, h₁, h₂, v}, ?_, ?_, ?_⟩
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hz₁S
    · exact hz₂S
    · exact hH₁S hh₁H
    · exact hH₁S hh₂H
    · exact hvS
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hh₂v]
    · simp [hh12, hh₁v]
    · simp [hh₁z₂.symm, hh₂z₂.symm, hz₂v]
    · simp [hz12, hh₁z₁.symm, hh₂z₁.symm, hz₁v]
  · intro p hp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact not_mem_convexHull_of_strict_pos hz12 (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hr.1
        · exact Or.inl rfl
        · exact Or.inr hzh₁
        · exact Or.inr hzh₂
        · exact Or.inr hzv) hmem
    · exact not_mem_convexHull_of_strict_neg hz12.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hr.1
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)) hmem
    · exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hh₁H
        (convexHull_mono (by
          intro q hq; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          refine ⟨hq.1, ?_⟩
          rcases hq.2 with rfl | rfl | rfl | rfl | rfl
          · exact hz₁S
          · exact hz₂S
          · exact absurd rfl hq.1
          · exact hH₁S hh₂H
          · exact hvS) hmem)
    · exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hh₂H
        (convexHull_mono (by
          intro q hq; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          refine ⟨hq.1, ?_⟩
          rcases hq.2 with rfl | rfl | rfl | rfl | rfl
          · exact hz₁S
          · exact hz₂S
          · exact hH₁S hh₁H
          · exact absurd rfl hq.1
          · exact hvS) hmem)
    · exact not_mem_convexHull_of_strict_pos hz₁v.symm (fun r hr => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr.2 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by rw [orient_swap_ab, orient_swap_bc]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact Or.inr (by rw [orient_swap_ab]; linarith)
        · exact absurd rfl hr.1) hmem

/-- Bonnice's (3, 3, 2) lemma: 3 outer hull points around a triangle containing 2 interior points
always yield a convex 5-gon. -/
lemma case_332_oriented {S H₁ : Finset Plane} (hG : GeneralPosition S)
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁) (hH₁3 : H₁.card = 3)
    {a b c z₁ z₂ : Plane}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hz₁S : z₁ ∈ S) (hz₂S : z₂ ∈ S)
    (haH : a ∉ H₁) (hbH : b ∉ H₁) (hcH : c ∉ H₁) (hz₁H : z₁ ∉ H₁) (hz₂H : z₂ ∉ H₁)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hz12 : z₁ ≠ z₂)
    (hz₁a : z₁ ≠ a) (hz₁b : z₁ ≠ b) (hz₁c : z₁ ≠ c)
    (hz₂a : z₂ ≠ a) (hz₂b : z₂ ≠ b) (hz₂c : z₂ ≠ c)
    (habc : 0 < orient a b c)
    (hz₁_mem : z₁ ∈ convexHull ℝ ({a, b, c} : Set Plane))
    (hz₂_mem : z₂ ∈ convexHull ℝ ({a, b, c} : Set Plane))
    (hza : 0 < orient z₁ z₂ a) (hzb : 0 < orient z₁ z₂ b) (hzc : orient z₁ z₂ c < 0) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  classical
  obtain ⟨hz₁ab, hz₁bc, hz₁ca⟩ :=
    tri_orient_of_mem_convexHull hG haS hbS hcS hz₁S hab hac hbc hz₁a hz₁b hz₁c habc hz₁_mem
  obtain ⟨hz₂ab, hz₂bc, hz₂ca⟩ :=
    tri_orient_of_mem_convexHull hG haS hbS hcS hz₂S hab hac hbc hz₂a hz₂b hz₂c habc hz₂_mem
  -- Helper: if any of the 3 sectors of z has >= 2 points of H₁, done by convex5_of_two_in_sector.
  let S1ab := H₁.filter (fun h => inSector z₁ a b h)
  let S1bc := H₁.filter (fun h => inSector z₁ b c h)
  let S1ca := H₁.filter (fun h => inSector z₁ c a h)
  let S2ab := H₁.filter (fun h => inSector z₂ a b h)
  let S2bc := H₁.filter (fun h => inSector z₂ b c h)
  let S2ca := H₁.filter (fun h => inSector z₂ c a h)
  by_cases h2_1ab : 2 ≤ S1ab.card
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h2_1ab
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₁S haS hbS hz₁H haH hbH hz₁a hz₁b hab hz₁ab hx.1 hy.1 hxy hx.2 hy.2
  by_cases h2_1bc : 2 ≤ S1bc.card
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h2_1bc
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₁S hbS hcS hz₁H hbH hcH hz₁b hz₁c hbc hz₁bc hx.1 hy.1 hxy hx.2 hy.2
  by_cases h2_1ca : 2 ≤ S1ca.card
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h2_1ca
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₁S hcS haS hz₁H hcH haH hz₁c hz₁a hac.symm hz₁ca hx.1 hy.1 hxy hx.2 hy.2
  by_cases h2_2ab : 2 ≤ S2ab.card
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h2_2ab
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₂S haS hbS hz₂H haH hbH hz₂a hz₂b hab hz₂ab hx.1 hy.1 hxy hx.2 hy.2
  by_cases h2_2bc : 2 ≤ S2bc.card
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h2_2bc
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₂S hbS hcS hz₂H hbH hcH hz₂b hz₂c hbc hz₂bc hx.1 hy.1 hxy hx.2 hy.2
  by_cases h2_2ca : 2 ≤ S2ca.card
  · obtain ⟨P, hPsub, hP2⟩ := Finset.exists_subset_card_eq h2_2ca
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hx := Finset.mem_filter.mp (hPsub (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₂S hcS haS hz₂H hcH haH hz₂c hz₂a hac.symm hz₂ca hx.1 hy.1 hxy hx.2 hy.2
  -- Otherwise every sector of z₁ and z₂ has exactly 1 point of H₁!
  have hcov1 : H₁ ⊆ S1ab ∪ S1bc ∪ S1ca := by
    intro h hh; simp only [S1ab, S1bc, S1ca, Finset.mem_union, Finset.mem_filter]
    rcases sector_partition_tri hG haS hbS hcS hz₁S (hH₁S hh) hz₁a hz₁b hz₁c
        (fun e => hz₁H (e ▸ hh)) (fun e => haH (e ▸ hh)) (fun e => hbH (e ▸ hh)) (fun e => hcH (e ▸ hh)) hz₁_mem with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hh, h1⟩)
    · exact Or.inl (Or.inr ⟨hh, h2⟩)
    · exact Or.inr ⟨hh, h3⟩
  have hcov2 : H₁ ⊆ S2ab ∪ S2bc ∪ S2ca := by
    intro h hh; simp only [S2ab, S2bc, S2ca, Finset.mem_union, Finset.mem_filter]
    rcases sector_partition_tri hG haS hbS hcS hz₂S (hH₁S hh) hz₂a hz₂b hz₂c
        (fun e => hz₂H (e ▸ hh)) (fun e => haH (e ▸ hh)) (fun e => hbH (e ▸ hh)) (fun e => hcH (e ▸ hh)) hz₂_mem with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hh, h1⟩)
    · exact Or.inl (Or.inr ⟨hh, h2⟩)
    · exact Or.inr ⟨hh, h3⟩
  have hsum1 : H₁.card ≤ S1ab.card + S1bc.card + S1ca.card :=
    (Finset.card_le_card hcov1).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hsum2 : H₁.card ≤ S2ab.card + S2bc.card + S2ca.card :=
    (Finset.card_le_card hcov2).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  obtain ⟨h₁, hh₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < S1ab.card)
  obtain ⟨h₂, hh₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < S2ab.card)
  obtain ⟨hh₁H, hh₁sec⟩ := Finset.mem_filter.mp hh₁_mem
  obtain ⟨hh₂H, hh₂sec⟩ := Finset.mem_filter.mp hh₂_mem
  by_cases heq : h₁ = h₂
  · subst heq
    exact convex5_of_same_sector_edge hH₁S hH₁hull hH₁conv hz₁S hz₂S haS hbS hh₁H hz₁H hz₂H haH hbH
      hz12 hz₁a hz₁b hz₂a hz₂b hab hza hzb hz₁ab hz₂ab hh₁sec hh₂sec
  · have hzh₁ : 0 < orient z₁ z₂ h₁ := by
      have hp := orient_plucker z₁ a b z₂ h₁
      have h1 : 0 < orient z₁ h₁ b := by rw [orient_swap_bc]; linarith [hh₁sec.2]
      nlinarith [hh₁sec.1]
    have hzh₂ : 0 < orient z₁ z₂ h₂ := by
      have hp := orient_plucker z₂ a b z₁ h₂
      have h1 : 0 < orient z₂ h₂ b := by rw [orient_swap_bc]; linarith [hh₂sec.2]
      have hza' : orient z₂ z₁ a < 0 := by rw [orient_swap_ab]; linarith
      have hzb' : orient z₂ z₁ b < 0 := by rw [orient_swap_ab]; linarith
      have hneg : orient z₂ z₁ h₂ < 0 := by nlinarith [hh₂sec.1]
      rw [orient_swap_ab]; linarith
    by_cases h2a1 : 0 < orient z₂ a h₁
    · exact convex5_of_diff_sector_u hH₁S hH₁hull hH₁conv hz₁S hz₂S haS hh₁H hh₂H hz₁H hz₂H haH
        hz12 hz₁a hz₂a heq hza hzh₁ hzh₂ h2a1 hh₂sec.1
    by_cases h1b2 : orient z₁ b h₂ < 0
    · exact convex5_of_diff_sector_v hH₁S hH₁hull hH₁conv hz₁S hz₂S hbS hh₁H hh₂H hz₁H hz₂H hbH
        hz12 hz₁b hz₂b heq hzb hzh₁ hzh₂ hh₁sec.2 h1b2
    -- Impossible: orient z₂ a h₁ < 0 ∧ 0 < orient z₁ b h₂ forces h₃ ∈ S1ca ∩ S2bc!
    exfalso
    have h2a1_neg : orient z₂ a h₁ < 0 := lt_of_le_of_ne (by linarith)
      (orient_ne_zero_of_gp hG hz₂S haS (hH₁S hh₁H) hz₂a (fun e => hz₂H (e ▸ hh₁H)) (fun e => haH (e ▸ hh₁H)))
    have h1b2_pos : 0 < orient z₁ b h₂ := lt_of_le_of_ne (by linarith)
      (orient_ne_zero_of_gp hG hz₁S hbS (hH₁S hh₂H) hz₁b (fun e => hz₁H (e ▸ hh₂H)) (fun e => hbH (e ▸ hh₂H))).symm
    -- By orient_plucker at z₁: orient z₁ a h₂ > 0, so h₂ ∈ S1bc!
    have h1a2_pos : 0 < orient z₁ a h₂ := by
      have hp := orient_plucker z₁ a b z₂ h₂
      have h1 : orient z₁ h₂ b < 0 := by rw [orient_swap_bc]; linarith
      nlinarith
    -- By orient_plucker at z₂: orient z₂ b h₁ < 0, so h₁ ∈ S2ca!
    have h2b1_neg : orient z₂ b h₁ < 0 := by
      have hp := orient_plucker z₂ a b z₁ h₁
      have hza' : orient z₂ z₁ a < 0 := by rw [orient_swap_ab]; linarith
      have hzb' : orient z₂ z₁ b < 0 := by rw [orient_swap_ab]; linarith
      have hzh₁' : orient z₂ z₁ h₁ < 0 := by rw [orient_swap_ab]; linarith
      have hpos : 0 < orient z₂ h₁ b := by nlinarith
      rw [orient_swap_bc] at hpos; linarith
    -- Grab the unique h₃ ∈ H₁ \ {h₁, h₂}
    have hrem_card : (H₁ \ ({h₁, h₂} : Finset Plane)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
          hH₁3, Finset.card_pair heq]
    obtain ⟨h₃, hh₃_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hh₃H : h₃ ∈ H₁ := (Finset.mem_sdiff.mp (by rw [hh₃_eq]; simp)).1
    have hH₁_eq : H₁ = {h₁, h₂, h₃} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx1 : x = h₁; · exact Or.inl hx1
        by_cases hx2 : x = h₂; · exact Or.inr (Or.inl hx2)
        have : x ∈ H₁ \ ({h₁, h₂} : Finset Plane) := Finset.mem_sdiff.mpr ⟨hx, by simp [hx1, hx2]⟩
        rw [hh₃_eq, Finset.mem_singleton] at this
        exact Or.inr (Or.inr this)
      · rintro (rfl | rfl | rfl) <;> assumption
    -- h₃ must have orient z₁ z₂ h₃ < 0 (else all of H₁ has orient z₁ z₂ · > 0, contradicting c ∈ convexHull H₁)
    have hzh₃_neg : orient z₁ z₂ h₃ < 0 := by
      by_contra hge
      push Not at hge
      have hc_mem : c ∈ convexHull ℝ (H₁ : Set Plane) := by
        rw [hH₁hull]; exact subset_convexHull ℝ _ hcS
      exact not_mem_convexHull_of_sep_pos hzc (fun r hr => by
        rw [hH₁_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact hzh₁.le
        · exact hzh₂.le
        · exact hge) hc_mem
    -- Around z₁, S1ca has card 1; neither h₁ (in S1ab) nor h₂ (orient z₁ a h₂ > 0) is in S1ca, so h₃ ∈ S1ca!
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < S1ca.card)
    obtain ⟨hu1H, hu1sec⟩ := Finset.mem_filter.mp hu1
    have hu1_eq : u1 = h₃ := by
      rw [hH₁_eq] at hu1H; simp only [Finset.mem_insert, Finset.mem_singleton] at hu1H
      rcases hu1H with rfl | rfl | rfl
      · linarith [hh₁sec.1, hu1sec.2]
      · linarith [h1a2_pos, hu1sec.2]
      · rfl
    subst hu1_eq
    -- Around z₂, S2bc has card 1; neither h₂ (in S2ab) nor h₁ (orient z₂ b h₁ < 0) is in S2bc, so h₃ ∈ S2bc!
    obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by omega : 0 < S2bc.card)
    obtain ⟨hu2H, hu2sec⟩ := Finset.mem_filter.mp hu2
    have hu2_eq : u2 = u1 := by
      rw [hH₁_eq] at hu2H; simp only [Finset.mem_insert, Finset.mem_singleton] at hu2H
      rcases hu2H with rfl | rfl | rfl
      · linarith [h2b1_neg, hu2sec.1]
      · linarith [hh₂sec.2, hu2sec.1]
      · rfl
    subst hu2_eq
    -- Now u2 ∈ S1ca ∩ S2bc AND orient z₁ z₂ u2 < 0 ⇒ u2 ∈ convexHull {z₁, c, z₂} ⊆ convexHull (S.erase u2)!
    have hu2_tri : u2 ∈ convexHull ℝ ({z₁, c, z₂} : Set Plane) := by
      apply mem_convexHull_tri_of_orient_pos (by rw [orient_swap_bc]; linarith)
      · rw [orient_swap_ac]; linarith [hu2sec.2]
      · rw [orient_swap_bc]; linarith [hzh₃_neg]
      · exact hu1sec.1.le
    exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hh₃H
      (convexHull_mono (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp only [Finset.mem_coe, Finset.mem_erase]
        rcases hx with rfl | rfl | rfl
        · exact ⟨fun e => hz₁H (e ▸ hh₃H), hz₁S⟩
        · exact ⟨fun e => hcH (e ▸ hh₃H), hcS⟩
        · exact ⟨fun e => hz₂H (e ▸ hh₃H), hz₂S⟩) hu2_tri)

set_option maxHeartbeats 800000 in
lemma case_332 {S H₁ : Finset Plane} (hG : GeneralPosition S)
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁) (hH₁3 : H₁.card = 3)
    {a b c z₁ z₂ : Plane}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hz₁S : z₁ ∈ S) (hz₂S : z₂ ∈ S)
    (haH : a ∉ H₁) (hbH : b ∉ H₁) (hcH : c ∉ H₁) (hz₁H : z₁ ∉ H₁) (hz₂H : z₂ ∉ H₁)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hz12 : z₁ ≠ z₂)
    (hz₁a : z₁ ≠ a) (hz₁b : z₁ ≠ b) (hz₁c : z₁ ≠ c)
    (hz₂a : z₂ ≠ a) (hz₂b : z₂ ≠ b) (hz₂c : z₂ ≠ c)
    (habc : 0 < orient a b c)
    (hz₁_mem : z₁ ∈ convexHull ℝ ({a, b, c} : Set Plane))
    (hz₂_mem : z₂ ∈ convexHull ℝ ({a, b, c} : Set Plane)) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  have ha0 := orient_ne_zero_of_gp hG hz₁S hz₂S haS hz12 hz₁a hz₂a
  have hb0 := orient_ne_zero_of_gp hG hz₁S hz₂S hbS hz12 hz₁b hz₂b
  have hc0 := orient_ne_zero_of_gp hG hz₁S hz₂S hcS hz12 hz₁c hz₂c
  -- All three of a, b, c cannot lie on the same side of line z₁ z₂ since z₁ ∈ convexHull {a, b, c}
  have hnot_all_pos : ¬ (0 < orient z₁ z₂ a ∧ 0 < orient z₁ z₂ b ∧ 0 < orient z₁ z₂ c) := by
    rintro ⟨ha, hb, hc⟩
    exact not_mem_convexHull_of_strict_pos (A := {a, b, c}) hz12 (fun r hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inr ha
      · exact Or.inr hb
      · exact Or.inr hc) (by simpa [Finset.coe_insert, Finset.coe_singleton] using hz₁_mem)
  have hnot_all_neg : ¬ (orient z₁ z₂ a < 0 ∧ orient z₁ z₂ b < 0 ∧ orient z₁ z₂ c < 0) := by
    rintro ⟨ha, hb, hc⟩
    exact not_mem_convexHull_of_strict_neg (A := {a, b, c}) hz12 (fun r hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inr ha
      · exact Or.inr hb
      · exact Or.inr hc) (by simpa [Finset.coe_insert, Finset.coe_singleton] using hz₁_mem)
  have hrot_bc : ({b, c, a} : Set Plane) = {a, b, c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hrot_ca : ({c, a, b} : Set Plane) = {a, b, c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos <;>
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos <;>
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · exact absurd ⟨ha_neg, hb_neg, hc_neg⟩ hnot_all_neg
  · exact case_332_oriented hG hH₁S hH₁hull hH₁conv hH₁3 haS hbS hcS hz₂S hz₁S
      haH hbH hcH hz₂H hz₁H hab hac hbc hz12.symm hz₂a hz₂b hz₂c hz₁a hz₁b hz₁c
      habc hz₂_mem hz₁_mem (by rw [orient_swap_ab]; linarith) (by rw [orient_swap_ab]; linarith) (by rw [orient_swap_ab]; linarith)
  · exact case_332_oriented hG hH₁S hH₁hull hH₁conv hH₁3 hcS haS hbS hz₂S hz₁S
      hcH haH hbH hz₂H hz₁H hac.symm hbc.symm hab hz12.symm hz₂c hz₂a hz₂b hz₁c hz₁a hz₁b
      (by rw [orient_cycle, orient_cycle]; exact habc) (by rwa [hrot_ca]) (by rwa [hrot_ca])
      (by rw [orient_swap_ab]; linarith) (by rw [orient_swap_ab]; linarith) (by rw [orient_swap_ab]; linarith)
  · exact case_332_oriented hG hH₁S hH₁hull hH₁conv hH₁3 hbS hcS haS hz₁S hz₂S
      hbH hcH haH hz₁H hz₂H hbc hab.symm hac.symm hz12 hz₁b hz₁c hz₁a hz₂b hz₂c hz₂a
      (by rw [orient_cycle]; exact habc) (by rwa [hrot_bc]) (by rwa [hrot_bc]) hb_pos hc_pos ha_neg
  · exact case_332_oriented hG hH₁S hH₁hull hH₁conv hH₁3 hbS hcS haS hz₂S hz₁S
      hbH hcH haH hz₂H hz₁H hbc hab.symm hac.symm hz12.symm hz₂b hz₂c hz₂a hz₁b hz₁c hz₁a
      (by rw [orient_cycle]; exact habc) (by rwa [hrot_bc]) (by rwa [hrot_bc])
      (by rw [orient_swap_ab]; linarith) (by rw [orient_swap_ab]; linarith) (by rw [orient_swap_ab]; linarith)
  · exact case_332_oriented hG hH₁S hH₁hull hH₁conv hH₁3 hcS haS hbS hz₁S hz₂S
      hcH haH hbH hz₁H hz₂H hac.symm hbc.symm hab hz12 hz₁c hz₁a hz₁b hz₂c hz₂a hz₂b
      (by rw [orient_cycle, orient_cycle]; exact habc) (by rwa [hrot_ca]) (by rwa [hrot_ca]) hc_pos ha_pos hb_neg
  · exact case_332_oriented hG hH₁S hH₁hull hH₁conv hH₁3 haS hbS hcS hz₁S hz₂S
      haH hbH hcH hz₁H hz₂H hab hac hbc hz12 hz₁a hz₁b hz₁c hz₂a hz₂b hz₂c
      habc hz₁_mem hz₂_mem ha_pos hb_pos hc_neg
  · exact absurd ⟨ha_pos, hb_pos, hc_pos⟩ hnot_all_pos

set_option maxHeartbeats 800000 in
/-- Order any 4 points in convex position (and general position) in strict CCW cyclic order. -/
lemma ordered_quad {S Q : Finset Plane} (hG : GeneralPosition S) (hQS : Q ⊆ S)
    (hQ4 : Q.card = 4) (hQconv : ConvexPosition Q) :
    ∃ q0 q1 q2 q3 : Plane, Q = {q0, q1, q2, q3} ∧
      q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
      0 < orient q0 q1 q2 ∧ 0 < orient q1 q2 q3 ∧ 0 < orient q2 q3 q0 ∧ 0 < orient q3 q0 q1 ∧
      0 < orient q0 q1 q3 ∧ 0 < orient q0 q2 q3 := by
  classical
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have h3 : (Q.erase q0).card = 3 := by rw [Finset.card_erase_of_mem hq0, hQ4]
  obtain ⟨a, b, c, hab, hac, hbc, herase⟩ := Finset.card_eq_three.mp h3
  have hQeq : Q = {q0, a, b, c} := by
    rw [← Finset.insert_erase hq0, herase]
  have haQ : a ∈ Q := by rw [hQeq]; simp
  have hbQ : b ∈ Q := by rw [hQeq]; simp
  have hcQ : c ∈ Q := by rw [hQeq]; simp
  have hq0a : q0 ≠ a := fun e => (Finset.mem_erase.mp (by rw [herase]; simp)).1 e.symm
  have hq0b : q0 ≠ b := fun e => (Finset.mem_erase.mp (by rw [herase]; simp)).1 e.symm
  have hq0c : q0 ≠ c := fun e => (Finset.mem_erase.mp (by rw [herase]; simp)).1 e.symm
  -- Helper: given (u, v, w) = permutation of (a, b, c) with orient q0 u v > 0, orient q0 v w > 0, orient q0 u w > 0:
  -- since Q is in convex position, orient u v w > 0!
  have mk_quad : ∀ u v w : Plane, Q = {q0, u, v, w} →
      q0 ≠ u → q0 ≠ v → q0 ≠ w → u ≠ v → u ≠ w → v ≠ w →
      0 < orient q0 u v → 0 < orient q0 v w → 0 < orient q0 u w →
      ∃ q0' q1' q2' q3', Q = {q0', q1', q2', q3'} ∧
        q0' ≠ q1' ∧ q0' ≠ q2' ∧ q0' ≠ q3' ∧ q1' ≠ q2' ∧ q1' ≠ q3' ∧ q2' ≠ q3' ∧
        0 < orient q0' q1' q2' ∧ 0 < orient q1' q2' q3' ∧ 0 < orient q2' q3' q0' ∧ 0 < orient q3' q0' q1' ∧
        0 < orient q0' q1' q3' ∧ 0 < orient q0' q2' q3' := by
    intro u v w hQe h0u h0v h0w huv huw hvw h1 h2 h3'
    have huvw : 0 < orient u v w := by
      have hne := orient_ne_zero_of_gp hG (hQS (by rw [hQe]; simp)) (hQS (by rw [hQe]; simp))
        (hQS (by rw [hQe]; simp)) huv huw hvw
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exfalso
        have hv_mem : v ∈ convexHull ℝ ({q0, u, w} : Set Plane) := by
          apply mem_convexHull_tri_of_orient_pos h3'
          · rw [orient_swap_ab]; linarith
          · exact h2.le
          · exact h1.le
        apply hQconv v (by rw [hQe]; simp)
        exact convexHull_mono (by
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          simp only [Finset.mem_coe, Finset.mem_erase, hQe, Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl | rfl
          · exact ⟨h0v, Or.inl rfl⟩
          · exact ⟨huv, Or.inr (Or.inl rfl)⟩
          · exact ⟨hvw.symm, Or.inr (Or.inr (Or.inr rfl))⟩) hv_mem
      · exact hpos
    exact ⟨q0, u, v, w, hQe, h0u, h0v, h0w, huv, huw, hvw, h1, huvw,
      by rw [orient_cycle]; exact h2, by rw [orient_cycle, orient_cycle]; exact h3', h3', h2⟩
  -- Check signs of orient q0 a b, orient q0 b c, orient q0 c a
  have hab0 := orient_ne_zero_of_gp hG (hQS hq0) (hQS haQ) (hQS hbQ) hq0a hq0b hab
  have hbc0 := orient_ne_zero_of_gp hG (hQS hq0) (hQS hbQ) (hQS hcQ) hq0b hq0c hbc
  have hca0 := orient_ne_zero_of_gp hG (hQS hq0) (hQS hcQ) (hQS haQ) hq0c hq0a hac.symm
  -- All 3 cannot have the same sign (else q0 ∈ convexHull {a, b, c}!)
  have hnot_pos : ¬ (0 < orient q0 a b ∧ 0 < orient q0 b c ∧ 0 < orient q0 c a) := by
    rintro ⟨h1, h2, h3'⟩
    have h2' : 0 < orient q0 b c := h2
    have h3'' : 0 < orient a q0 c := by rw [orient_cycle, orient_cycle]; exact h3'
    have h1' : 0 < orient a b q0 := by rw [orient_cycle]; exact h1
    have habc : 0 < orient a b c := by
      have := orient_bary_sum a b c q0
      linarith
    have hq0_mem : q0 ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
      mem_convexHull_tri_of_orient_pos habc h2'.le h3''.le h1'.le
    apply hQconv q0 hq0
    exact convexHull_mono (by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [Finset.mem_coe, Finset.mem_erase, hQeq, Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl
      · exact ⟨hq0a.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hq0b.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hq0c.symm, Or.inr (Or.inr (Or.inr rfl))⟩) hq0_mem
  have hnot_neg : ¬ (orient q0 a b < 0 ∧ orient q0 b c < 0 ∧ orient q0 c a < 0) := by
    rintro ⟨h1, h2, h3'⟩
    have h2' : 0 < orient q0 c b := by rw [orient_swap_bc]; linarith
    have h1' : 0 < orient a q0 b := by rw [orient_swap_ab]; linarith
    have h3'' : 0 < orient a c q0 := by rw [orient_swap_ac]; linarith
    have hacb : 0 < orient a c b := by
      have := orient_bary_sum a c b q0
      linarith
    have hq0_mem : q0 ∈ convexHull ℝ ({a, c, b} : Set Plane) :=
      mem_convexHull_tri_of_orient_pos hacb h2'.le h1'.le h3''.le
    apply hQconv q0 hq0
    exact convexHull_mono (by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [Finset.mem_coe, Finset.mem_erase, hQeq, Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl
      · exact ⟨hq0a.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hq0c.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨hq0b.symm, Or.inr (Or.inr (Or.inl rfl))⟩) hq0_mem
  rcases lt_or_gt_of_ne hab0 with hab_n | hab_p <;>
  rcases lt_or_gt_of_ne hbc0 with hbc_n | hbc_p <;>
  rcases lt_or_gt_of_ne hca0 with hca_n | hca_p
  · exact absurd ⟨hab_n, hbc_n, hca_n⟩ hnot_neg
  · exact mk_quad c b a (by rw [hQeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hq0c hq0b hq0a hbc.symm hac.symm hab.symm
      (by rw [orient_swap_bc]; linarith) (by rw [orient_swap_bc]; linarith) hca_p
  · exact mk_quad b a c (by rw [hQeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hq0b hq0a hq0c hab.symm hbc hac
      (by rw [orient_swap_bc]; linarith) (by rw [orient_swap_bc]; linarith) hbc_p
  · exact mk_quad b c a (by rw [hQeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hq0b hq0c hq0a hbc hab.symm hac.symm
      hbc_p hca_p (by rw [orient_swap_bc]; linarith)
  · exact mk_quad a c b (by rw [hQeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hq0a hq0c hq0b hac hab hbc.symm
      (by rw [orient_swap_bc]; linarith) (by rw [orient_swap_bc]; linarith) hab_p
  · exact mk_quad c a b (by rw [hQeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hq0c hq0a hq0b hac.symm hbc.symm hab
      hca_p hab_p (by rw [orient_swap_bc]; linarith)
  · exact mk_quad a b c hQeq hq0a hq0b hq0c hab hac hbc
      hab_p hbc_p (by rw [orient_swap_bc]; linarith)
  · exact absurd ⟨hab_p, hbc_p, hca_p⟩ hnot_pos

lemma quad_edge_nonneg {q0 q1 q2 q3 z : Plane}
    (h012 : 0 < orient q0 q1 q2) (h123 : 0 < orient q1 q2 q3)
    (h230 : 0 < orient q2 q3 q0) (h301 : 0 < orient q3 q0 q1)
    (h013 : 0 < orient q0 q1 q3) (h023 : 0 < orient q0 q2 q3)
    (hz : z ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane)) :
    0 ≤ orient q0 q1 z ∧ 0 ≤ orient q1 q2 z ∧ 0 ≤ orient q2 q3 z ∧ 0 ≤ orient q3 q0 z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (convexHull_min (fun x hx => by
      change 0 ≤ orient q0 q1 x
      rcases hx with rfl | rfl | rfl | rfl
      · rw [orient_self_mid]
      · rw [orient_self_right]
      · exact h012.le
      · exact h013.le) (convex_orient_nonneg q0 q1)) hz
  · exact (convexHull_min (fun x hx => by
      change 0 ≤ orient q1 q2 x
      rcases hx with rfl | rfl | rfl | rfl
      · rw [orient_cycle]; exact h012.le
      · rw [orient_self_mid]
      · rw [orient_self_right]
      · exact h123.le) (convex_orient_nonneg q1 q2)) hz
  · exact (convexHull_min (fun x hx => by
      change 0 ≤ orient q2 q3 x
      rcases hx with rfl | rfl | rfl | rfl
      · exact h230.le
      · rw [orient_cycle]; exact h123.le
      · rw [orient_self_mid]
      · rw [orient_self_right]) (convex_orient_nonneg q2 q3)) hz
  · exact (convexHull_min (fun x hx => by
      change 0 ≤ orient q3 q0 x
      rcases hx with rfl | rfl | rfl | rfl
      · rw [orient_self_right]
      · exact h301.le
      · rw [orient_cycle]; exact h230.le
      · rw [orient_self_mid]) (convex_orient_nonneg q3 q0)) hz

lemma quad_tri_cover_02 {q0 q1 q2 q3 z : Plane}
    (h012 : 0 < orient q0 q1 q2) (h123 : 0 < orient q1 q2 q3)
    (h230 : 0 < orient q2 q3 q0) (h301 : 0 < orient q3 q0 q1)
    (h013 : 0 < orient q0 q1 q3) (h023 : 0 < orient q0 q2 q3)
    (hz : z ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane)) :
    z ∈ convexHull ℝ ({q0, q1, q2} : Set Plane) ∨ z ∈ convexHull ℝ ({q0, q2, q3} : Set Plane) := by
  obtain ⟨e0, e1, e2, e3⟩ := quad_edge_nonneg h012 h123 h230 h301 h013 h023 hz
  rcases le_or_gt 0 (orient q0 q2 z) with hge | hlt
  · right
    exact mem_convexHull_tri_of_orient_pos h023 (by rw [orient_cycle, orient_cycle]; exact e2)
      (by rw [orient_cycle, orient_swap_ab, orient_swap_bc]; linarith [orient_cycle q3 q0 z]) hge
  · left
    exact mem_convexHull_tri_of_orient_pos h012 (by rw [orient_cycle, orient_cycle]; exact e1)
      (by rw [orient_swap_bc]; linarith) e0

lemma sector_partition_quad {S : Finset Plane} (hG : GeneralPosition S)
    {q0 q1 q2 q3 z h : Plane}
    (hq0 : q0 ∈ S) (hq1 : q1 ∈ S) (hq2 : q2 ∈ S) (hq3 : q3 ∈ S) (hz : z ∈ S) (hh : h ∈ S)
    (hz0 : z ≠ q0) (hz1 : z ≠ q1) (hz2 : z ≠ q2) (hz3 : z ≠ q3) (hzh : z ≠ h)
    (hh0 : h ≠ q0) (hh1 : h ≠ q1) (hh2 : h ≠ q2) (hh3 : h ≠ q3)
    (hz_mem : z ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane)) :
    inSector z q0 q1 h ∨ inSector z q1 q2 h ∨ inSector z q2 q3 h ∨ inSector z q3 q0 h := by
  have h0 := orient_ne_zero_of_gp hG hz hq0 hh hz0 hzh hh0.symm
  have h1 := orient_ne_zero_of_gp hG hz hq1 hh hz1 hzh hh1.symm
  have h2 := orient_ne_zero_of_gp hG hz hq2 hh hz2 hzh hh2.symm
  have h3 := orient_ne_zero_of_gp hG hz hq3 hh hz3 hzh hh3.symm
  rcases lt_or_gt_of_ne h0 with s0 | s0 <;>
  rcases lt_or_gt_of_ne h1 with s1 | s1 <;>
  rcases lt_or_gt_of_ne h2 with s2 | s2 <;>
  rcases lt_or_gt_of_ne h3 with s3 | s3
  · exfalso
    have hsub : convexHull ℝ ({q0, q1, q2, q3} : Set Plane) ⊆ {x | 0 < orient z h x} := by
      apply convexHull_min
      · intro x hx; change 0 < orient z h x
        rcases hx with rfl | rfl | rfl | rfl <;> (rw [orient_swap_bc]; linarith)
      · intro x hx y hy t s ht hs hts
        change 0 < orient z h (t • x + s • y)
        change 0 < orient z h x at hx; change 0 < orient z h y at hy
        rw [orient_affine z h x y hts]
        rcases eq_or_lt_of_le ht with rfl | ht'
        · have hs1 : s = 1 := by linarith
          rw [hs1]; linarith
        · nlinarith
    have hz0' : 0 < orient z h z := hsub hz_mem
    rw [orient_self_mid] at hz0'; linarith
  · exact Or.inr (Or.inr (Or.inr ⟨s3, s0⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨s2, s3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s3, s0⟩))
  · exact Or.inr (Or.inl ⟨s1, s2⟩)
  · exact Or.inr (Or.inl ⟨s1, s2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s2, s3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s3, s0⟩))
  · exact Or.inl ⟨s0, s1⟩
  · exact Or.inl ⟨s0, s1⟩
  · exact Or.inl ⟨s0, s1⟩
  · exact Or.inl ⟨s0, s1⟩
  · exact Or.inr (Or.inl ⟨s1, s2⟩)
  · exact Or.inr (Or.inl ⟨s1, s2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s2, s3⟩))
  · exfalso
    have hsub : convexHull ℝ ({q0, q1, q2, q3} : Set Plane) ⊆ {x | orient z h x < 0} := by
      apply convexHull_min
      · intro x hx; change orient z h x < 0
        rcases hx with rfl | rfl | rfl | rfl <;> (rw [orient_swap_bc]; linarith)
      · intro x hx y hy t s ht hs hts
        change orient z h (t • x + s • y) < 0
        change orient z h x < 0 at hx; change orient z h y < 0 at hy
        rw [orient_affine z h x y hts]
        rcases eq_or_lt_of_le ht with rfl | ht'
        · have hs1 : s = 1 := by linarith
          rw [hs1]; linarith
        · nlinarith
    have hz0' : orient z h z < 0 := hsub hz_mem
    rw [orient_self_mid] at hz0'; linarith

set_option maxHeartbeats 1200000 in
/-- Helper for (3, 4, 2) when line `z₁ z₂` splits `H₂` as `(2, 2)` with `q3, q0` on `+` and
`q1, q2` on `-` (so `z₁, z₂` are in opposite quadrants of `H₂`). -/
lemma case_342_split22 {S H₁ : Finset Plane} (hG : GeneralPosition S)
    (hH₁S : H₁ ⊆ S) (hH₁hull : convexHull ℝ (H₁ : Set Plane) = convexHull ℝ (S : Set Plane))
    (hH₁conv : ConvexPosition H₁) (hH₁3 : H₁.card = 3)
    {q0 q1 q2 q3 z₁ z₂ : Plane}
    (hq0S : q0 ∈ S) (hq1S : q1 ∈ S) (hq2S : q2 ∈ S) (hq3S : q3 ∈ S) (hz₁S : z₁ ∈ S) (hz₂S : z₂ ∈ S)
    (hq0H : q0 ∉ H₁) (hq1H : q1 ∉ H₁) (hq2H : q2 ∉ H₁) (hq3H : q3 ∉ H₁) (hz₁H : z₁ ∉ H₁) (hz₂H : z₂ ∉ H₁)
    (h01 : q0 ≠ q1) (_h02 : q0 ≠ q2) (h03 : q0 ≠ q3) (h12 : q1 ≠ q2) (_h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hz12 : z₁ ≠ z₂)
    (hz₁0 : z₁ ≠ q0) (hz₁1 : z₁ ≠ q1) (hz₁2 : z₁ ≠ q2) (hz₁3 : z₁ ≠ q3)
    (hz₂0 : z₂ ≠ q0) (hz₂1 : z₂ ≠ q1) (hz₂2 : z₂ ≠ q2) (hz₂3 : z₂ ≠ q3)
    (h012 : 0 < orient q0 q1 q2) (h123 : 0 < orient q1 q2 q3)
    (h230 : 0 < orient q2 q3 q0) (h301 : 0 < orient q3 q0 q1)
    (h013 : 0 < orient q0 q1 q3) (h023 : 0 < orient q0 q2 q3)
    (hz₁_mem : z₁ ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane))
    (hz₂_mem : z₂ ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane))
    (hsq3 : 0 < orient z₁ z₂ q3) (hsq0 : 0 < orient z₁ z₂ q0)
    (hsq1 : orient z₁ z₂ q1 < 0) (hsq2 : orient z₁ z₂ q2 < 0) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  classical
  -- Edge orientations around z₁ and z₂ are all strictly positive
  obtain ⟨e10, e11, e12, e13⟩ := quad_edge_nonneg h012 h123 h230 h301 h013 h023 hz₁_mem
  obtain ⟨e20, e21, e22, e23⟩ := quad_edge_nonneg h012 h123 h230 h301 h013 h023 hz₂_mem
  have hz₁01 : 0 < orient z₁ q0 q1 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e10 (orient_ne_zero_of_gp hG hq0S hq1S hz₁S h01 hz₁0.symm hz₁1.symm).symm
  have hz₁12 : 0 < orient z₁ q1 q2 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e11 (orient_ne_zero_of_gp hG hq1S hq2S hz₁S h12 hz₁1.symm hz₁2.symm).symm
  have hz₁23 : 0 < orient z₁ q2 q3 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e12 (orient_ne_zero_of_gp hG hq2S hq3S hz₁S h23 hz₁2.symm hz₁3.symm).symm
  have hz₁30 : 0 < orient z₁ q3 q0 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e13 (orient_ne_zero_of_gp hG hq3S hq0S hz₁S h03.symm hz₁3.symm hz₁0.symm).symm
  have hz₂01 : 0 < orient z₂ q0 q1 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e20 (orient_ne_zero_of_gp hG hq0S hq1S hz₂S h01 hz₂0.symm hz₂1.symm).symm
  have hz₂12 : 0 < orient z₂ q1 q2 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e21 (orient_ne_zero_of_gp hG hq1S hq2S hz₂S h12 hz₂1.symm hz₂2.symm).symm
  have hz₂23 : 0 < orient z₂ q2 q3 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e22 (orient_ne_zero_of_gp hG hq2S hq3S hz₂S h23 hz₂2.symm hz₂3.symm).symm
  have hz₂30 : 0 < orient z₂ q3 q0 := by rw [orient_cycle, orient_cycle]; exact lt_of_le_of_ne e23 (orient_ne_zero_of_gp hG hq3S hq0S hz₂S h03.symm hz₂3.symm hz₂0.symm).symm
  -- Check if any of the 8 sectors has >= 2 points of H₁
  let S101 := H₁.filter (fun h => inSector z₁ q0 q1 h)
  let S112 := H₁.filter (fun h => inSector z₁ q1 q2 h)
  let S123 := H₁.filter (fun h => inSector z₁ q2 q3 h)
  let S130 := H₁.filter (fun h => inSector z₁ q3 q0 h)
  let S201 := H₁.filter (fun h => inSector z₂ q0 q1 h)
  let S212 := H₁.filter (fun h => inSector z₂ q1 q2 h)
  let S223 := H₁.filter (fun h => inSector z₂ q2 q3 h)
  let S230 := H₁.filter (fun h => inSector z₂ q3 q0 h)
  by_cases c101 : 2 ≤ S101.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c101
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₁S hq0S hq1S hz₁H hq0H hq1H hz₁0 hz₁1 h01 hz₁01 hx.1 hy.1 hxy hx.2 hy.2
  by_cases c112 : 2 ≤ S112.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c112
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₁S hq1S hq2S hz₁H hq1H hq2H hz₁1 hz₁2 h12 hz₁12 hx.1 hy.1 hxy hx.2 hy.2
  by_cases c123 : 2 ≤ S123.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c123
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₁S hq2S hq3S hz₁H hq2H hq3H hz₁2 hz₁3 h23 hz₁23 hx.1 hy.1 hxy hx.2 hy.2
  by_cases c130 : 2 ≤ S130.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c130
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₁S hq3S hq0S hz₁H hq3H hq0H hz₁3 hz₁0 h03.symm hz₁30 hx.1 hy.1 hxy hx.2 hy.2
  by_cases c201 : 2 ≤ S201.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c201
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₂S hq0S hq1S hz₂H hq0H hq1H hz₂0 hz₂1 h01 hz₂01 hx.1 hy.1 hxy hx.2 hy.2
  by_cases c212 : 2 ≤ S212.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c212
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₂S hq1S hq2S hz₂H hq1H hq2H hz₂1 hz₂2 h12 hz₂12 hx.1 hy.1 hxy hx.2 hy.2
  by_cases c223 : 2 ≤ S223.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c223
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₂S hq2S hq3S hz₂H hq2H hq3H hz₂2 hz₂3 h23 hz₂23 hx.1 hy.1 hxy hx.2 hy.2
  by_cases c230 : 2 ≤ S230.card
  · obtain ⟨P, hP, h2⟩ := Finset.exists_subset_card_eq c230
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hx := Finset.mem_filter.mp (hP (Finset.mem_insert_self x {y}))
    have hy := Finset.mem_filter.mp (hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    exact convex5_of_two_in_sector hH₁S hH₁hull hH₁conv hz₂S hq3S hq0S hz₂H hq3H hq0H hz₂3 hz₂0 h03.symm hz₂30 hx.1 hy.1 hxy hx.2 hy.2
  -- Helper: any h ∈ H₁ cannot lie in convexHull {z₁, z₂, q3} or convexHull {z₂, z₁, q1} or convexHull {z₂, z₁, q2} or convexHull {z₁, z₂, q0}
  have hnot_tri : ∀ (h a b c : Plane), h ∈ H₁ → a ∈ S → b ∈ S → c ∈ S →
      a ∉ H₁ → b ∉ H₁ → c ∉ H₁ → h ∉ convexHull ℝ ({a, b, c} : Set Plane) := by
    intro h a b c hh ha hb hc ha' hb' hc' hm
    exact mem_hull_not_mem_convexHull_erase_S hH₁S hH₁hull hH₁conv hh
      (convexHull_mono (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp only [Finset.mem_coe, Finset.mem_erase]
        rcases hx with rfl | rfl | rfl
        · exact ⟨fun e => ha' (e ▸ hh), ha⟩
        · exact ⟨fun e => hb' (e ▸ hh), hb⟩
        · exact ⟨fun e => hc' (e ▸ hh), hc⟩) hm)
  -- Try edge (q3, q0) on + side first!
  by_cases h30_both : 0 < S130.card ∧ 0 < S230.card
  · obtain ⟨h₁, hh₁m⟩ := Finset.card_pos.mp h30_both.1
    obtain ⟨h₂, hh₂m⟩ := Finset.card_pos.mp h30_both.2
    obtain ⟨hh₁H, hh₁sec⟩ := Finset.mem_filter.mp hh₁m
    obtain ⟨hh₂H, hh₂sec⟩ := Finset.mem_filter.mp hh₂m
    by_cases heq : h₁ = h₂
    · subst heq
      exact convex5_of_same_sector_edge hH₁S hH₁hull hH₁conv hz₁S hz₂S hq3S hq0S hh₁H hz₁H hz₂H hq3H hq0H
        hz12 hz₁3 hz₁0 hz₂3 hz₂0 h03.symm hsq3 hsq0 hz₁30 hz₂30 hh₁sec hh₂sec
    · have hzh₁ : 0 < orient z₁ z₂ h₁ := by
        have hp := orient_plucker z₁ q3 q0 z₂ h₁
        have h1 : 0 < orient z₁ h₁ q0 := by rw [orient_swap_bc]; linarith [hh₁sec.2]
        nlinarith [hh₁sec.1]
      have hzh₂ : 0 < orient z₁ z₂ h₂ := by
        have hp := orient_plucker z₂ q3 q0 z₁ h₂
        have h1 : 0 < orient z₂ h₂ q0 := by rw [orient_swap_bc]; linarith [hh₂sec.2]
        have hneg : orient z₂ z₁ h₂ < 0 := by nlinarith [hh₂sec.1, orient_swap_ab z₁ z₂ q3, orient_swap_ab z₁ z₂ q0]
        rw [orient_swap_ab]; linarith
      by_cases h231 : 0 < orient z₂ q3 h₁
      · exact convex5_of_diff_sector_u hH₁S hH₁hull hH₁conv hz₁S hz₂S hq3S hh₁H hh₂H hz₁H hz₂H hq3H
          hz12 hz₁3 hz₂3 heq hsq3 hzh₁ hzh₂ h231 hh₂sec.1
      by_cases h102 : orient z₁ q0 h₂ < 0
      · exact convex5_of_diff_sector_v hH₁S hH₁hull hH₁conv hz₁S hz₂S hq0S hh₁H hh₂H hz₁H hz₂H hq0H
          hz12 hz₁0 hz₂0 heq hsq0 hzh₁ hzh₂ hh₁sec.2 h102
      -- Both fail: grab the 3rd point h₃ ∈ H₁; it has orient z₁ z₂ h₃ < 0.
      have hrem_card : (H₁ \ ({h₁, h₂} : Finset Plane)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
            hH₁3, Finset.card_pair heq]
      obtain ⟨h₃, hh₃_eq⟩ := Finset.card_eq_one.mp hrem_card
      have hh₃H : h₃ ∈ H₁ := (Finset.mem_sdiff.mp (by rw [hh₃_eq]; simp)).1
      have hH₁_eq : H₁ = {h₁, h₂, h₃} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hx1 : x = h₁; · exact Or.inl hx1
          by_cases hx2 : x = h₂; · exact Or.inr (Or.inl hx2)
          have : x ∈ H₁ \ ({h₁, h₂} : Finset Plane) := Finset.mem_sdiff.mpr ⟨hx, by simp [hx1, hx2]⟩
          rw [hh₃_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | rfl) <;> assumption
      have hzh₃_neg : orient z₁ z₂ h₃ < 0 := by
        by_contra hge; push Not at hge
        have hq1m : q1 ∈ convexHull ℝ (H₁ : Set Plane) := by rw [hH₁hull]; exact subset_convexHull ℝ _ hq1S
        exact not_mem_convexHull_of_sep_pos hsq1 (fun r hr => by
          rw [hH₁_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact hzh₁.le
          · exact hzh₂.le
          · exact hge) hq1m
      -- Check if h₃ ∈ S112 and h₃ ∈ S212 -> convex5_of_same_sector_edge on (z₂, z₁, q1, q2, h₃)!
      by_cases hh₃_12 : inSector z₁ q1 q2 h₃ ∧ inSector z₂ q1 q2 h₃
      · exact convex5_of_same_sector_edge hH₁S hH₁hull hH₁conv hz₂S hz₁S hq1S hq2S hh₃H hz₂H hz₁H hq1H hq2H
          hz12.symm hz₂1 hz₂2 hz₁1 hz₁2 h12 (by rw [orient_swap_ab]; linarith) (by rw [orient_swap_ab]; linarith)
          hz₂12 hz₁12 hh₃_12.2 hh₃_12.1
      · exfalso
        -- Show h₃ ∈ S112 ∪ S123 and h₃ ∈ S201 ∪ S212, and all 3 non-(S112∩S212) combos contradict hnot_tri!
        have hp1 := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hh₃H) hz₁0 hz₁1 hz₁2 hz₁3
          (fun e => hz₁H (e ▸ hh₃H)) (fun e => hq0H (e ▸ hh₃H)) (fun e => hq1H (e ▸ hh₃H))
          (fun e => hq2H (e ▸ hh₃H)) (fun e => hq3H (e ▸ hh₃H)) hz₁_mem
        have hp2 := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hh₃H) hz₂0 hz₂1 hz₂2 hz₂3
          (fun e => hz₂H (e ▸ hh₃H)) (fun e => hq0H (e ▸ hh₃H)) (fun e => hq1H (e ▸ hh₃H))
          (fun e => hq2H (e ▸ hh₃H)) (fun e => hq3H (e ▸ hh₃H)) hz₂_mem
        have h3_n130 : ¬ inSector z₁ q3 q0 h₃ := fun hs => by
          have hp := orient_plucker z₁ q3 q0 z₂ h₃
          have h1 : 0 < orient z₁ h₃ q0 := by rw [orient_swap_bc]; linarith [hs.2]
          nlinarith [hs.1]
        have h3_n230 : ¬ inSector z₂ q3 q0 h₃ := fun hs => by
          have hp := orient_plucker z₂ q3 q0 z₁ h₃
          have h1 : 0 < orient z₂ h₃ q0 := by rw [orient_swap_bc]; linarith [hs.2]
          nlinarith [hs.1, orient_swap_ab z₁ z₂ q3, orient_swap_ab z₁ z₂ q0, orient_swap_ab z₁ z₂ h₃]
        -- Also h₃ ∉ S101 (since h₂ ∈ S101 and S101.card ≤ 1) and h₃ ∉ S223 (since h₁ ∈ S223 and S223.card ≤ 1)
        have h102_pos : 0 < orient z₁ q0 h₂ := lt_of_le_of_ne (by linarith)
          (orient_ne_zero_of_gp hG hz₁S hq0S (hH₁S hh₂H) hz₁0 (fun e => hz₁H (e ▸ hh₂H)) (fun e => hq0H (e ▸ hh₂H))).symm
        have h231_neg : orient z₂ q3 h₁ < 0 := lt_of_le_of_ne (by linarith)
          (orient_ne_zero_of_gp hG hz₂S hq3S (hH₁S hh₁H) hz₂3 (fun e => hz₂H (e ▸ hh₁H)) (fun e => hq3H (e ▸ hh₁H)))
        -- Note: if h₃ ∈ S123 ∧ h₃ ∈ S212 → h₃ ∈ convexHull {z₂, z₁, q2}
        -- if h₃ ∈ S112 ∧ h₃ ∈ S201 → h₃ ∈ convexHull {z₂, z₁, q1}
        -- if h₃ ∈ S123 ∧ h₃ ∈ S201 → orient z₁ q1 h₃ > 0 (via orient_plucker at z₁) → h₃ ∈ convexHull {z₂, z₁, q1}
        -- Wait: what if h₃ ∈ S101? Check if h₃ ∈ S101 is possible with orient z₁ z₂ h₃ < 0:
        -- If h₃ ∈ S101 and h₃ ∈ S201 → orient z₁ q1 h₃ < 0, orient z₂ q1 h₃ < 0...
        -- Actually h₂ ∈ S101! Why? orient z₁ q0 h₂ > 0, and orient z₁ q1 h₂ < 0 (by orient_plucker at z₁ on (q0, q1) or since h₂ ∉ S130, S112, S123)!
        have hh₂_101 : inSector z₁ q0 q1 h₂ := by
          have hp := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hh₂H) hz₁0 hz₁1 hz₁2 hz₁3
            (fun e => hz₁H (e ▸ hh₂H)) (fun e => hq0H (e ▸ hh₂H)) (fun e => hq1H (e ▸ hh₂H))
            (fun e => hq2H (e ▸ hh₂H)) (fun e => hq3H (e ▸ hh₂H)) hz₁_mem
          rcases hp with s01 | s12 | s23 | s30
          · exact s01
          · exfalso; have hp' := orient_plucker z₁ q1 q2 z₂ h₂
            have h1 : 0 < orient z₁ h₂ q2 := by rw [orient_swap_bc]; linarith [s12.2]
            nlinarith [s12.1]
          · exfalso
            -- h₂ ∈ S123 ∧ h₂ ∈ S230 ⇒ h₂ ∈ convexHull {z₁, z₂, q3}!
            exact hnot_tri h₂ z₁ z₂ q3 hh₂H hz₁S hz₂S hq3S hz₁H hz₂H hq3H
              (mem_convexHull_tri_of_orient_pos hsq3 (by rw [orient_cycle, orient_cycle]; exact hh₂sec.1.le)
                (by rw [orient_swap_bc]; linarith [s23.2]) hzh₂.le)
          · exfalso; linarith [s30.2]
        have hh₁_223 : inSector z₂ q2 q3 h₁ := by
          have hp := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hh₁H) hz₂0 hz₂1 hz₂2 hz₂3
            (fun e => hz₂H (e ▸ hh₁H)) (fun e => hq0H (e ▸ hh₁H)) (fun e => hq1H (e ▸ hh₁H))
            (fun e => hq2H (e ▸ hh₁H)) (fun e => hq3H (e ▸ hh₁H)) hz₂_mem
          rcases hp with s01 | s12 | s23 | s30
          · exfalso
            -- h₁ ∈ S130 ∧ h₁ ∈ S201 ⇒ h₁ ∈ convexHull {z₁, z₂, q0}!
            exact hnot_tri h₁ z₁ z₂ q0 hh₁H hz₁S hz₂S hq0S hz₁H hz₂H hq0H
              (mem_convexHull_tri_of_orient_pos hsq0 (by rw [orient_cycle, orient_cycle]; exact s01.1.le)
                (by rw [orient_swap_bc]; linarith [hh₁sec.2]) hzh₁.le)
          · exfalso; have hp' := orient_plucker z₂ q1 q2 z₁ h₁
            have h1 : 0 < orient z₂ h₁ q2 := by rw [orient_swap_bc]; linarith [s12.2]
            nlinarith [s12.1, orient_swap_ab z₁ z₂ q1, orient_swap_ab z₁ z₂ q2, orient_swap_ab z₁ z₂ h₁]
          · exact s23
          · exfalso; linarith [s30.1]
        have h3_n101 : ¬ inSector z₁ q0 q1 h₃ := fun hs => by
          have h2le : 2 ≤ S101.card := by
            have hsub : ({h₂, h₃} : Finset Plane) ⊆ S101 := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [S101, Finset.mem_filter]
              rcases hx with rfl | rfl
              · exact ⟨hh₂H, hh₂_101⟩
              · exact ⟨hh₃H, hs⟩
            have hne23 : h₂ ≠ h₃ := fun e => (Finset.mem_sdiff.mp (show h₃ ∈ H₁ \ ({h₁, h₂} : Finset Plane) by rw [hh₃_eq]; simp)).2 (by simp [e])
            simpa [Finset.card_pair hne23] using Finset.card_le_card hsub
          exact c101 h2le
        have h3_n223 : ¬ inSector z₂ q2 q3 h₃ := fun hs => by
          have h2le : 2 ≤ S223.card := by
            have hsub : ({h₁, h₃} : Finset Plane) ⊆ S223 := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [S223, Finset.mem_filter]
              rcases hx with rfl | rfl
              · exact ⟨hh₁H, hh₁_223⟩
              · exact ⟨hh₃H, hs⟩
            have hne13 : h₁ ≠ h₃ := fun e => (Finset.mem_sdiff.mp (show h₃ ∈ H₁ \ ({h₁, h₂} : Finset Plane) by rw [hh₃_eq]; simp)).2 (by simp [e])
            simpa [Finset.card_pair hne13] using Finset.card_le_card hsub
          exact c223 h2le
        rcases hp1 with s101 | s112 | s123 | s130
        · exact h3_n101 s101
        · rcases hp2 with s201 | s212 | s223 | s230
          · exact hnot_tri h₃ z₂ z₁ q1 hh₃H hz₂S hz₁S hq1S hz₂H hz₁H hq1H
              (mem_convexHull_tri_of_orient_pos (by rw [orient_swap_ab]; linarith)
                (by rw [orient_cycle, orient_cycle]; exact s112.1.le)
                (by rw [orient_swap_bc]; linarith [s201.2]) (by rw [orient_swap_ab]; linarith))
          · exact hh₃_12 ⟨s112, s212⟩
          · exact h3_n223 s223
          · exact h3_n230 s230
        · rcases hp2 with s201 | s212 | s223 | s230
          · -- h₃ ∈ S123 ∧ h₃ ∈ S201 ∧ orient z₁ z₂ h₃ < 0 ⇒ orient z₁ q1 h₃ > 0 ⇒ h₃ ∈ convexHull {z₂, z₁, q1}!
            have h1q1 : 0 < orient z₁ q1 h₃ := by
              have hp' := orient_plucker z₁ q2 z₂ q1 h₃
              have hq1q2 : orient z₁ q1 q2 > 0 := hz₁12
              have hz2q2 : orient z₁ z₂ q2 < 0 := hsq2
              have h1 : 0 < orient z₁ q2 z₂ := by rw [orient_swap_bc]; linarith
              have h3 : orient z₁ q1 z₂ > 0 := by rw [orient_swap_bc]; linarith
              have h2pos : 0 < orient z₁ h₃ z₂ := by rw [orient_swap_bc]; linarith
              nlinarith [s123.1]
            exact hnot_tri h₃ z₂ z₁ q1 hh₃H hz₂S hz₁S hq1S hz₂H hz₁H hq1H
              (mem_convexHull_tri_of_orient_pos (by rw [orient_swap_ab]; linarith)
                (by rw [orient_cycle, orient_cycle]; exact h1q1.le)
                (by rw [orient_swap_bc]; linarith [s201.2]) (by rw [orient_swap_ab]; linarith))
          · exact hnot_tri h₃ z₂ z₁ q2 hh₃H hz₂S hz₁S hq2S hz₂H hz₁H hq2H
              (mem_convexHull_tri_of_orient_pos (by rw [orient_swap_ab]; linarith)
                (by rw [orient_cycle, orient_cycle]; exact s123.1.le)
                (by rw [orient_swap_bc]; linarith [s212.2]) (by rw [orient_swap_ab]; linarith))
          · exact h3_n223 s223
          · exact h3_n230 s230
        · exact h3_n130 s130
  -- If NOT (0 < S130.card ∧ 0 < S230.card): try edge (q1, q2) on - side!
  by_cases h12_both : 0 < S112.card ∧ 0 < S212.card
  · -- Exact symmetric argument with (z₂, z₁) and (q1, q2)!
    obtain ⟨h₁, hh₁m⟩ := Finset.card_pos.mp h12_both.2
    obtain ⟨h₂, hh₂m⟩ := Finset.card_pos.mp h12_both.1
    obtain ⟨hh₁H, hh₁sec⟩ := Finset.mem_filter.mp hh₁m
    obtain ⟨hh₂H, hh₂sec⟩ := Finset.mem_filter.mp hh₂m
    have hsq1' : 0 < orient z₂ z₁ q1 := by rw [orient_swap_ab]; linarith
    have hsq2' : 0 < orient z₂ z₁ q2 := by rw [orient_swap_ab]; linarith
    by_cases heq : h₁ = h₂
    · subst heq
      exact convex5_of_same_sector_edge hH₁S hH₁hull hH₁conv hz₂S hz₁S hq1S hq2S hh₁H hz₂H hz₁H hq1H hq2H
        hz12.symm hz₂1 hz₂2 hz₁1 hz₁2 h12 hsq1' hsq2' hz₂12 hz₁12 hh₁sec hh₂sec
    · have hzh₁ : 0 < orient z₂ z₁ h₁ := by
        have hp := orient_plucker z₂ q1 q2 z₁ h₁
        have h1 : 0 < orient z₂ h₁ q2 := by rw [orient_swap_bc]; linarith [hh₁sec.2]
        nlinarith [hh₁sec.1]
      have hzh₂ : 0 < orient z₂ z₁ h₂ := by
        have hp := orient_plucker z₁ q1 q2 z₂ h₂
        have h1 : 0 < orient z₁ h₂ q2 := by rw [orient_swap_bc]; linarith [hh₂sec.2]
        have hneg : orient z₁ z₂ h₂ < 0 := by nlinarith [hh₂sec.1]
        rw [orient_swap_ab]; linarith
      by_cases h111 : 0 < orient z₁ q1 h₁
      · exact convex5_of_diff_sector_u hH₁S hH₁hull hH₁conv hz₂S hz₁S hq1S hh₁H hh₂H hz₂H hz₁H hq1H
          hz12.symm hz₂1 hz₁1 heq hsq1' hzh₁ hzh₂ h111 hh₂sec.1
      by_cases h222 : orient z₂ q2 h₂ < 0
      · exact convex5_of_diff_sector_v hH₁S hH₁hull hH₁conv hz₂S hz₁S hq2S hh₁H hh₂H hz₂H hz₁H hq2H
          hz12.symm hz₂2 hz₁2 heq hsq2' hzh₁ hzh₂ hh₁sec.2 h222
      -- Both fail: 3rd point h₃ has orient z₁ z₂ h₃ > 0, and by symmetry must be in S130 ∩ S230, contradicting h30_both!
      exfalso
      have hrem_card : (H₁ \ ({h₁, h₂} : Finset Plane)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
            hH₁3, Finset.card_pair heq]
      obtain ⟨h₃, hh₃_eq⟩ := Finset.card_eq_one.mp hrem_card
      have hh₃H : h₃ ∈ H₁ := (Finset.mem_sdiff.mp (by rw [hh₃_eq]; simp)).1
      have hH₁_eq : H₁ = {h₁, h₂, h₃} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hx1 : x = h₁; · exact Or.inl hx1
          by_cases hx2 : x = h₂; · exact Or.inr (Or.inl hx2)
          have : x ∈ H₁ \ ({h₁, h₂} : Finset Plane) := Finset.mem_sdiff.mpr ⟨hx, by simp [hx1, hx2]⟩
          rw [hh₃_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | rfl) <;> assumption
      have hzh₃_pos : 0 < orient z₁ z₂ h₃ := by
        by_contra hle; push Not at hle
        have hq0m : q0 ∈ convexHull ℝ (H₁ : Set Plane) := by rw [hH₁hull]; exact subset_convexHull ℝ _ hq0S
        exact not_mem_convexHull_of_sep_neg hsq0 (fun r hr => by
          rw [hH₁_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · rw [orient_swap_ab] at hzh₁; linarith
          · rw [orient_swap_ab] at hzh₂; linarith
          · exact hle) hq0m
      have h111_neg : orient z₁ q1 h₁ < 0 := lt_of_le_of_ne (by linarith)
        (orient_ne_zero_of_gp hG hz₁S hq1S (hH₁S hh₁H) hz₁1 (fun e => hz₁H (e ▸ hh₁H)) (fun e => hq1H (e ▸ hh₁H)))
      have h222_pos : 0 < orient z₂ q2 h₂ := lt_of_le_of_ne (by linarith)
        (orient_ne_zero_of_gp hG hz₂S hq2S (hH₁S hh₂H) hz₂2 (fun e => hz₂H (e ▸ hh₂H)) (fun e => hq2H (e ▸ hh₂H))).symm
      have hh₂_223 : inSector z₂ q2 q3 h₂ := by
        have hp := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hh₂H) hz₂0 hz₂1 hz₂2 hz₂3
          (fun e => hz₂H (e ▸ hh₂H)) (fun e => hq0H (e ▸ hh₂H)) (fun e => hq1H (e ▸ hh₂H))
          (fun e => hq2H (e ▸ hh₂H)) (fun e => hq3H (e ▸ hh₂H)) hz₂_mem
        rcases hp with s01 | s12 | s23 | s30
        · exfalso
          exact hnot_tri h₂ z₂ z₁ q1 hh₂H hz₂S hz₁S hq1S hz₂H hz₁H hq1H
            (mem_convexHull_tri_of_orient_pos hsq1' (by rw [orient_cycle, orient_cycle]; exact hh₂sec.1.le)
              (by rw [orient_swap_bc]; linarith [s01.2]) hzh₂.le)
        · exfalso; linarith [s12.2]
        · exact s23
        · exfalso; have hp' := orient_plucker z₂ q3 q0 z₁ h₂
          have h1 : 0 < orient z₂ h₂ q0 := by rw [orient_swap_bc]; linarith [s30.2]
          nlinarith [s30.1, orient_swap_ab z₁ z₂ q3, orient_swap_ab z₁ z₂ q0]
      have hh₁_101 : inSector z₁ q0 q1 h₁ := by
        have hp := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hh₁H) hz₁0 hz₁1 hz₁2 hz₁3
          (fun e => hz₁H (e ▸ hh₁H)) (fun e => hq0H (e ▸ hh₁H)) (fun e => hq1H (e ▸ hh₁H))
          (fun e => hq2H (e ▸ hh₁H)) (fun e => hq3H (e ▸ hh₁H)) hz₁_mem
        rcases hp with s01 | s12 | s23 | s30
        · exact s01
        · exfalso; linarith [s12.1]
        · exfalso
          exact hnot_tri h₁ z₂ z₁ q2 hh₁H hz₂S hz₁S hq2S hz₂H hz₁H hq2H
            (mem_convexHull_tri_of_orient_pos hsq2' (by rw [orient_cycle, orient_cycle]; exact s23.1.le)
              (by rw [orient_swap_bc]; linarith [hh₁sec.2]) hzh₁.le)
        · exfalso; have hp' := orient_plucker z₁ q3 q0 z₂ h₁
          have h1 : 0 < orient z₁ h₁ q0 := by rw [orient_swap_bc]; linarith [s30.2]
          nlinarith [s30.1, orient_swap_ab z₁ z₂ h₁]
      have hp1 := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hh₃H) hz₁0 hz₁1 hz₁2 hz₁3
        (fun e => hz₁H (e ▸ hh₃H)) (fun e => hq0H (e ▸ hh₃H)) (fun e => hq1H (e ▸ hh₃H))
        (fun e => hq2H (e ▸ hh₃H)) (fun e => hq3H (e ▸ hh₃H)) hz₁_mem
      have hp2 := sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hh₃H) hz₂0 hz₂1 hz₂2 hz₂3
        (fun e => hz₂H (e ▸ hh₃H)) (fun e => hq0H (e ▸ hh₃H)) (fun e => hq1H (e ▸ hh₃H))
        (fun e => hq2H (e ▸ hh₃H)) (fun e => hq3H (e ▸ hh₃H)) hz₂_mem
      have h3_n112 : ¬ inSector z₁ q1 q2 h₃ := fun hs => by
        have hp' := orient_plucker z₁ q1 q2 z₂ h₃
        have h1 : 0 < orient z₁ h₃ q2 := by rw [orient_swap_bc]; linarith [hs.2]
        nlinarith [hs.1]
      have h3_n212 : ¬ inSector z₂ q1 q2 h₃ := fun hs => by
        have hp' := orient_plucker z₂ q1 q2 z₁ h₃
        have h1 : 0 < orient z₂ h₃ q2 := by rw [orient_swap_bc]; linarith [hs.2]
        nlinarith [hs.1, orient_swap_ab z₁ z₂ q1, orient_swap_ab z₁ z₂ q2, orient_swap_ab z₁ z₂ h₃]
      have h3_n101 : ¬ inSector z₁ q0 q1 h₃ := fun hs => by
        have hne13 : h₁ ≠ h₃ := fun e => (Finset.mem_sdiff.mp (show h₃ ∈ H₁ \ ({h₁, h₂} : Finset Plane) by rw [hh₃_eq]; simp)).2 (by simp [e])
        exact c101 (by simpa [Finset.card_pair hne13] using Finset.card_le_card (show ({h₁, h₃} : Finset Plane) ⊆ S101 from by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S101, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hh₁H, hh₁_101⟩; exact ⟨hh₃H, hs⟩))
      have h3_n223 : ¬ inSector z₂ q2 q3 h₃ := fun hs => by
        have hne23 : h₂ ≠ h₃ := fun e => (Finset.mem_sdiff.mp (show h₃ ∈ H₁ \ ({h₁, h₂} : Finset Plane) by rw [hh₃_eq]; simp)).2 (by simp [e])
        exact c223 (by simpa [Finset.card_pair hne23] using Finset.card_le_card (show ({h₂, h₃} : Finset Plane) ⊆ S223 from by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S223, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hh₂H, hh₂_223⟩; exact ⟨hh₃H, hs⟩))
      rcases hp1 with s101 | s112 | s123 | s130
      · exact h3_n101 s101
      · exact h3_n112 s112
      · rcases hp2 with s201 | s212 | s223 | s230
        · have h2q3 : 0 < orient z₂ q3 h₃ := by
            have hp' := orient_plucker z₂ q0 z₁ q3 h₃
            have h1 : 0 < orient z₂ q0 z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
            have h2 : 0 < orient z₂ h₃ z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
            have h3 : 0 < orient z₂ q3 z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
            nlinarith [s201.1]
          exact hnot_tri h₃ z₁ z₂ q3 hh₃H hz₁S hz₂S hq3S hz₁H hz₂H hq3H
            (mem_convexHull_tri_of_orient_pos hsq3 (by rw [orient_cycle, orient_cycle]; exact h2q3.le)
              (by rw [orient_swap_bc]; linarith [s123.2]) hzh₃_pos.le)
        · exact h3_n212 s212
        · exact h3_n223 s223
        · exact hnot_tri h₃ z₁ z₂ q3 hh₃H hz₁S hz₂S hq3S hz₁H hz₂H hq3H
            (mem_convexHull_tri_of_orient_pos hsq3 (by rw [orient_cycle, orient_cycle]; exact s230.1.le)
              (by rw [orient_swap_bc]; linarith [s123.2]) hzh₃_pos.le)
      · rcases hp2 with s201 | s212 | s223 | s230
        · exact hnot_tri h₃ z₁ z₂ q0 hh₃H hz₁S hz₂S hq0S hz₁H hz₂H hq0H
            (mem_convexHull_tri_of_orient_pos hsq0 (by rw [orient_cycle, orient_cycle]; exact s201.1.le)
              (by rw [orient_swap_bc]; linarith [s130.2]) hzh₃_pos.le)
        · exact h3_n212 s212
        · exact h3_n223 s223
        · exact h30_both ⟨Finset.card_pos.mpr ⟨h₃, Finset.mem_filter.mpr ⟨hh₃H, s130⟩⟩,
                          Finset.card_pos.mpr ⟨h₃, Finset.mem_filter.mpr ⟨hh₃H, s230⟩⟩⟩
  -- Finally: cross-empty is impossible!
  exfalso
  have hcov1 : H₁ ⊆ S101 ∪ S112 ∪ S123 ∪ S130 := by
    intro h hh; simp only [S101, S112, S123, S130, Finset.mem_union, Finset.mem_filter]
    rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hh) hz₁0 hz₁1 hz₁2 hz₁3
        (fun e => hz₁H (e ▸ hh)) (fun e => hq0H (e ▸ hh)) (fun e => hq1H (e ▸ hh))
        (fun e => hq2H (e ▸ hh)) (fun e => hq3H (e ▸ hh)) hz₁_mem with s1 | s2 | s3 | s4
    · exact Or.inl (Or.inl (Or.inl ⟨hh, s1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hh, s2⟩))
    · exact Or.inl (Or.inr ⟨hh, s3⟩)
    · exact Or.inr ⟨hh, s4⟩
  have hcov2 : H₁ ⊆ S201 ∪ S212 ∪ S223 ∪ S230 := by
    intro h hh; simp only [S201, S212, S223, S230, Finset.mem_union, Finset.mem_filter]
    rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hh) hz₂0 hz₂1 hz₂2 hz₂3
        (fun e => hz₂H (e ▸ hh)) (fun e => hq0H (e ▸ hh)) (fun e => hq1H (e ▸ hh))
        (fun e => hq2H (e ▸ hh)) (fun e => hq3H (e ▸ hh)) hz₂_mem with s1 | s2 | s3 | s4
    · exact Or.inl (Or.inl (Or.inl ⟨hh, s1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hh, s2⟩))
    · exact Or.inl (Or.inr ⟨hh, s3⟩)
    · exact Or.inr ⟨hh, s4⟩
  have hsum1 : H₁.card ≤ S101.card + S112.card + S123.card + S130.card :=
    (Finset.card_le_card hcov1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hsum2 : H₁.card ≤ S201.card + S212.card + S223.card + S230.card :=
    (Finset.card_le_card hcov2).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  -- Since each of the 4 sectors has card ≤ 1 and sum ≥ 3, at most 1 sector is 0 for z₁ and for z₂!
  -- Thus either (S130 = 0 ∧ S212 = 0) or (S112 = 0 ∧ S230 = 0)!
  have hcross : (S130.card = 0 ∧ S212.card = 0) ∨ (S112.card = 0 ∧ S230.card = 0) := by omega
  rcases hcross with ⟨hz130_0, hz212_0⟩ | ⟨hz112_0, hz230_0⟩
  · -- S130 = 0 (so S101, S112, S123 all = 1) and S212 = 0 (so S201, S223, S230 all = 1)
    obtain ⟨ha, hha⟩ := Finset.card_pos.mp (by omega : 0 < S230.card)
    obtain ⟨hb, hhb⟩ := Finset.card_pos.mp (by omega : 0 < S112.card)
    obtain ⟨hhaH, hha230⟩ := Finset.mem_filter.mp hha
    obtain ⟨hhbH, hhb112⟩ := Finset.mem_filter.mp hhb
    have hzh_a : 0 < orient z₁ z₂ ha := by
      have hp := orient_plucker z₂ q3 q0 z₁ ha
      have h1 : 0 < orient z₂ ha q0 := by rw [orient_swap_bc]; linarith [hha230.2]
      have hneg : orient z₂ z₁ ha < 0 := by nlinarith [hha230.1, orient_swap_ab z₁ z₂ q3, orient_swap_ab z₁ z₂ q0]
      rw [orient_swap_ab]; linarith
    have hzh_b : orient z₁ z₂ hb < 0 := by
      have hp := orient_plucker z₁ q1 q2 z₂ hb
      have h1 : 0 < orient z₁ hb q2 := by rw [orient_swap_bc]; linarith [hhb112.2]
      nlinarith [hhb112.1]
    have hab_ne : ha ≠ hb := fun e => by subst e; linarith
    -- ha ∈ S101 (cannot be S130=0, S112 wrong side, S123 → tri z₁ z₂ q3)
    have hha101 : inSector z₁ q0 q1 ha := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hhaH) hz₁0 hz₁1 hz₁2 hz₁3
          (fun e => hz₁H (e ▸ hhaH)) (fun e => hq0H (e ▸ hhaH)) (fun e => hq1H (e ▸ hhaH))
          (fun e => hq2H (e ▸ hhaH)) (fun e => hq3H (e ▸ hhaH)) hz₁_mem with s01 | s12 | s23 | s30
      · exact s01
      · exfalso; have hp := orient_plucker z₁ q1 q2 z₂ ha
        have h1 : 0 < orient z₁ ha q2 := by rw [orient_swap_bc]; linarith [s12.2]
        nlinarith [s12.1]
      · exfalso; exact hnot_tri ha z₁ z₂ q3 hhaH hz₁S hz₂S hq3S hz₁H hz₂H hq3H
          (mem_convexHull_tri_of_orient_pos hsq3 (by rw [orient_cycle, orient_cycle]; exact hha230.1.le)
            (by rw [orient_swap_bc]; linarith [s23.2]) hzh_a.le)
      · exfalso; have : 0 < S130.card := Finset.card_pos.mpr ⟨ha, Finset.mem_filter.mpr ⟨hhaH, s30⟩⟩; omega
    -- hb ∈ S223 (cannot be S212=0, S230 wrong side, S201 → tri z₂ z₁ q1)
    have hhb223 : inSector z₂ q2 q3 hb := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hhbH) hz₂0 hz₂1 hz₂2 hz₂3
          (fun e => hz₂H (e ▸ hhbH)) (fun e => hq0H (e ▸ hhbH)) (fun e => hq1H (e ▸ hhbH))
          (fun e => hq2H (e ▸ hhbH)) (fun e => hq3H (e ▸ hhbH)) hz₂_mem with s01 | s12 | s23 | s30
      · exfalso; exact hnot_tri hb z₂ z₁ q1 hhbH hz₂S hz₁S hq1S hz₂H hz₁H hq1H
          (mem_convexHull_tri_of_orient_pos (by rw [orient_swap_ab]; linarith)
            (by rw [orient_cycle, orient_cycle]; exact hhb112.1.le)
            (by rw [orient_swap_bc]; linarith [s01.2]) (by rw [orient_swap_ab]; linarith))
      · exfalso; have : 0 < S212.card := Finset.card_pos.mpr ⟨hb, Finset.mem_filter.mpr ⟨hhbH, s12⟩⟩; omega
      · exact s23
      · exfalso; have hp := orient_plucker z₂ q3 q0 z₁ hb
        have h1 : 0 < orient z₂ hb q0 := by rw [orient_swap_bc]; linarith [s30.2]
        nlinarith [s30.1, orient_swap_ab z₁ z₂ q3, orient_swap_ab z₁ z₂ q0, orient_swap_ab z₁ z₂ hb]
    -- The 3rd point hc ∈ S123 ∩ S201 → impossible!
    have hrem_card : (H₁ \ ({ha, hb} : Finset Plane)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
          hH₁3, Finset.card_pair hab_ne]
    obtain ⟨hc, hhc_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hhc_sd : hc ∈ H₁ \ ({ha, hb} : Finset Plane) := by rw [hhc_eq]; simp
    have hhcH : hc ∈ H₁ := (Finset.mem_sdiff.mp hhc_sd).1
    have hca_ne : hc ≠ ha := fun e => (Finset.mem_sdiff.mp hhc_sd).2 (by simp [e])
    have hcb_ne : hc ≠ hb := fun e => (Finset.mem_sdiff.mp hhc_sd).2 (by simp [e])
    have hhc123 : inSector z₁ q2 q3 hc := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hhcH) hz₁0 hz₁1 hz₁2 hz₁3
          (fun e => hz₁H (e ▸ hhcH)) (fun e => hq0H (e ▸ hhcH)) (fun e => hq1H (e ▸ hhcH))
          (fun e => hq2H (e ▸ hhcH)) (fun e => hq3H (e ▸ hhcH)) hz₁_mem with s01 | s12 | s23 | s30
      · exfalso
        have hsub : ({ha, hc} : Finset Plane) ⊆ S101 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S101, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhaH, hha101⟩; exact ⟨hhcH, s01⟩
        exact c101 (by simpa [Finset.card_pair hca_ne.symm] using Finset.card_le_card hsub)
      · exfalso
        have hsub : ({hb, hc} : Finset Plane) ⊆ S112 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S112, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhbH, hhb112⟩; exact ⟨hhcH, s12⟩
        exact c112 (by simpa [Finset.card_pair hcb_ne.symm] using Finset.card_le_card hsub)
      · exact s23
      · exfalso; have : 0 < S130.card := Finset.card_pos.mpr ⟨hc, Finset.mem_filter.mpr ⟨hhcH, s30⟩⟩; omega
    have hhc201 : inSector z₂ q0 q1 hc := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hhcH) hz₂0 hz₂1 hz₂2 hz₂3
          (fun e => hz₂H (e ▸ hhcH)) (fun e => hq0H (e ▸ hhcH)) (fun e => hq1H (e ▸ hhcH))
          (fun e => hq2H (e ▸ hhcH)) (fun e => hq3H (e ▸ hhcH)) hz₂_mem with s01 | s12 | s23 | s30
      · exact s01
      · exfalso; have : 0 < S212.card := Finset.card_pos.mpr ⟨hc, Finset.mem_filter.mpr ⟨hhcH, s12⟩⟩; omega
      · exfalso
        have hsub : ({hb, hc} : Finset Plane) ⊆ S223 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S223, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhbH, hhb223⟩; exact ⟨hhcH, s23⟩
        exact c223 (by simpa [Finset.card_pair hcb_ne.symm] using Finset.card_le_card hsub)
      · exfalso
        have hsub : ({ha, hc} : Finset Plane) ⊆ S230 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S230, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhaH, hha230⟩; exact ⟨hhcH, s30⟩
        exact c230 (by simpa [Finset.card_pair hca_ne.symm] using Finset.card_le_card hsub)
    have hzh_c0 := orient_ne_zero_of_gp hG hz₁S hz₂S (hH₁S hhcH) hz12 (fun e => hz₁H (e ▸ hhcH)) (fun e => hz₂H (e ▸ hhcH))
    rcases lt_or_gt_of_ne hzh_c0 with hneg | hpos
    · have h1q1 : 0 < orient z₁ q1 hc := by
        have hp' := orient_plucker z₁ q2 z₂ q1 hc
        have h1 : 0 < orient z₁ q2 z₂ := by rw [orient_swap_bc]; linarith
        have h2 : 0 < orient z₁ hc z₂ := by rw [orient_swap_bc]; linarith
        have h3 : 0 < orient z₁ q1 z₂ := by rw [orient_swap_bc]; linarith
        nlinarith [hhc123.1]
      exact hnot_tri hc z₂ z₁ q1 hhcH hz₂S hz₁S hq1S hz₂H hz₁H hq1H
        (mem_convexHull_tri_of_orient_pos (by rw [orient_swap_ab]; linarith)
          (by rw [orient_cycle, orient_cycle]; exact h1q1.le)
          (by rw [orient_swap_bc]; linarith [hhc201.2]) (by rw [orient_swap_ab]; linarith))
    · have h2q3 : 0 < orient z₂ q3 hc := by
        have hp' := orient_plucker z₂ q0 z₁ q3 hc
        have h1 : 0 < orient z₂ q0 z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
        have h2 : 0 < orient z₂ hc z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
        have h3 : 0 < orient z₂ q3 z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
        nlinarith [hhc201.1]
      exact hnot_tri hc z₁ z₂ q3 hhcH hz₁S hz₂S hq3S hz₁H hz₂H hq3H
        (mem_convexHull_tri_of_orient_pos hsq3 (by rw [orient_cycle, orient_cycle]; exact h2q3.le)
          (by rw [orient_swap_bc]; linarith [hhc123.2]) hpos.le)
  · -- Exact symmetric case: S112 = 0 and S230 = 0
    obtain ⟨ha, hha⟩ := Finset.card_pos.mp (by omega : 0 < S130.card)
    obtain ⟨hb, hhb⟩ := Finset.card_pos.mp (by omega : 0 < S212.card)
    obtain ⟨hhaH, hha130⟩ := Finset.mem_filter.mp hha
    obtain ⟨hhbH, hhb212⟩ := Finset.mem_filter.mp hhb
    have hzh_a : 0 < orient z₁ z₂ ha := by
      have hp := orient_plucker z₁ q3 q0 z₂ ha
      have h1 : 0 < orient z₁ ha q0 := by rw [orient_swap_bc]; linarith [hha130.2]
      nlinarith [hha130.1]
    have hzh_b : orient z₁ z₂ hb < 0 := by
      have hp := orient_plucker z₂ q1 q2 z₁ hb
      have h1 : 0 < orient z₂ hb q2 := by rw [orient_swap_bc]; linarith [hhb212.2]
      have hpos : 0 < orient z₂ z₁ hb := by nlinarith [hhb212.1, orient_swap_ab z₁ z₂ q1, orient_swap_ab z₁ z₂ q2]
      rw [orient_swap_ab] at hpos; linarith
    have hab_ne : ha ≠ hb := fun e => by subst e; linarith
    have hha223 : inSector z₂ q2 q3 ha := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hhaH) hz₂0 hz₂1 hz₂2 hz₂3
          (fun e => hz₂H (e ▸ hhaH)) (fun e => hq0H (e ▸ hhaH)) (fun e => hq1H (e ▸ hhaH))
          (fun e => hq2H (e ▸ hhaH)) (fun e => hq3H (e ▸ hhaH)) hz₂_mem with s01 | s12 | s23 | s30
      · exfalso; exact hnot_tri ha z₁ z₂ q0 hhaH hz₁S hz₂S hq0S hz₁H hz₂H hq0H
          (mem_convexHull_tri_of_orient_pos hsq0 (by rw [orient_cycle, orient_cycle]; exact s01.1.le)
            (by rw [orient_swap_bc]; linarith [hha130.2]) hzh_a.le)
      · exfalso; have hp := orient_plucker z₂ q1 q2 z₁ ha
        have h1 : 0 < orient z₂ ha q2 := by rw [orient_swap_bc]; linarith [s12.2]
        nlinarith [s12.1, orient_swap_ab z₁ z₂ q1, orient_swap_ab z₁ z₂ q2, orient_swap_ab z₁ z₂ ha]
      · exact s23
      · exfalso; have : 0 < S230.card := Finset.card_pos.mpr ⟨ha, Finset.mem_filter.mpr ⟨hhaH, s30⟩⟩; omega
    have hhb101 : inSector z₁ q0 q1 hb := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hhbH) hz₁0 hz₁1 hz₁2 hz₁3
          (fun e => hz₁H (e ▸ hhbH)) (fun e => hq0H (e ▸ hhbH)) (fun e => hq1H (e ▸ hhbH))
          (fun e => hq2H (e ▸ hhbH)) (fun e => hq3H (e ▸ hhbH)) hz₁_mem with s01 | s12 | s23 | s30
      · exact s01
      · exfalso; have : 0 < S112.card := Finset.card_pos.mpr ⟨hb, Finset.mem_filter.mpr ⟨hhbH, s12⟩⟩; omega
      · exfalso; exact hnot_tri hb z₂ z₁ q2 hhbH hz₂S hz₁S hq2S hz₂H hz₁H hq2H
          (mem_convexHull_tri_of_orient_pos (by rw [orient_swap_ab]; linarith)
            (by rw [orient_cycle, orient_cycle]; exact s23.1.le)
            (by rw [orient_swap_bc]; linarith [hhb212.2]) (by rw [orient_swap_ab]; linarith))
      · exfalso; have hp := orient_plucker z₁ q3 q0 z₂ hb
        have h1 : 0 < orient z₁ hb q0 := by rw [orient_swap_bc]; linarith [s30.2]
        nlinarith [s30.1]
    have hrem_card : (H₁ \ ({ha, hb} : Finset Plane)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
          hH₁3, Finset.card_pair hab_ne]
    obtain ⟨hc, hhc_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hhc_sd : hc ∈ H₁ \ ({ha, hb} : Finset Plane) := by rw [hhc_eq]; simp
    have hhcH : hc ∈ H₁ := (Finset.mem_sdiff.mp hhc_sd).1
    have hca_ne : hc ≠ ha := fun e => (Finset.mem_sdiff.mp hhc_sd).2 (by simp [e])
    have hcb_ne : hc ≠ hb := fun e => (Finset.mem_sdiff.mp hhc_sd).2 (by simp [e])
    have hhc123 : inSector z₁ q2 q3 hc := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₁S (hH₁S hhcH) hz₁0 hz₁1 hz₁2 hz₁3
          (fun e => hz₁H (e ▸ hhcH)) (fun e => hq0H (e ▸ hhcH)) (fun e => hq1H (e ▸ hhcH))
          (fun e => hq2H (e ▸ hhcH)) (fun e => hq3H (e ▸ hhcH)) hz₁_mem with s01 | s12 | s23 | s30
      · exfalso
        have hsub : ({hb, hc} : Finset Plane) ⊆ S101 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S101, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhbH, hhb101⟩; exact ⟨hhcH, s01⟩
        exact c101 (by simpa [Finset.card_pair hcb_ne.symm] using Finset.card_le_card hsub)
      · exfalso; have : 0 < S112.card := Finset.card_pos.mpr ⟨hc, Finset.mem_filter.mpr ⟨hhcH, s12⟩⟩; omega
      · exact s23
      · exfalso
        have hsub : ({ha, hc} : Finset Plane) ⊆ S130 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S130, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhaH, hha130⟩; exact ⟨hhcH, s30⟩
        exact c130 (by simpa [Finset.card_pair hca_ne.symm] using Finset.card_le_card hsub)
    have hhc201 : inSector z₂ q0 q1 hc := by
      rcases sector_partition_quad hG hq0S hq1S hq2S hq3S hz₂S (hH₁S hhcH) hz₂0 hz₂1 hz₂2 hz₂3
          (fun e => hz₂H (e ▸ hhcH)) (fun e => hq0H (e ▸ hhcH)) (fun e => hq1H (e ▸ hhcH))
          (fun e => hq2H (e ▸ hhcH)) (fun e => hq3H (e ▸ hhcH)) hz₂_mem with s01 | s12 | s23 | s30
      · exact s01
      · exfalso
        have hsub : ({hb, hc} : Finset Plane) ⊆ S212 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S212, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhbH, hhb212⟩; exact ⟨hhcH, s12⟩
        exact c212 (by simpa [Finset.card_pair hcb_ne.symm] using Finset.card_le_card hsub)
      · exfalso
        have hsub : ({ha, hc} : Finset Plane) ⊆ S223 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [S223, Finset.mem_filter]
          rcases hx with rfl | rfl; exact ⟨hhaH, hha223⟩; exact ⟨hhcH, s23⟩
        exact c223 (by simpa [Finset.card_pair hca_ne.symm] using Finset.card_le_card hsub)
      · exfalso; have : 0 < S230.card := Finset.card_pos.mpr ⟨hc, Finset.mem_filter.mpr ⟨hhcH, s30⟩⟩; omega
    have hzh_c0 := orient_ne_zero_of_gp hG hz₁S hz₂S (hH₁S hhcH) hz12 (fun e => hz₁H (e ▸ hhcH)) (fun e => hz₂H (e ▸ hhcH))
    rcases lt_or_gt_of_ne hzh_c0 with hneg | hpos
    · have h1q1 : 0 < orient z₁ q1 hc := by
        have hp' := orient_plucker z₁ q2 z₂ q1 hc
        have h1 : 0 < orient z₁ q2 z₂ := by rw [orient_swap_bc]; linarith
        have h2 : 0 < orient z₁ hc z₂ := by rw [orient_swap_bc]; linarith
        have h3 : 0 < orient z₁ q1 z₂ := by rw [orient_swap_bc]; linarith
        nlinarith [hhc123.1]
      exact hnot_tri hc z₂ z₁ q1 hhcH hz₂S hz₁S hq1S hz₂H hz₁H hq1H
        (mem_convexHull_tri_of_orient_pos (by rw [orient_swap_ab]; linarith)
          (by rw [orient_cycle, orient_cycle]; exact h1q1.le)
          (by rw [orient_swap_bc]; linarith [hhc201.2]) (by rw [orient_swap_ab]; linarith))
    · have h2q3 : 0 < orient z₂ q3 hc := by
        have hp' := orient_plucker z₂ q0 z₁ q3 hc
        have h1 : 0 < orient z₂ q0 z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
        have h2 : 0 < orient z₂ hc z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
        have h3 : 0 < orient z₂ q3 z₁ := by rw [orient_swap_bc, orient_swap_ab]; linarith
        nlinarith [hhc201.1]
      exact hnot_tri hc z₁ z₂ q3 hhcH hz₁S hz₂S hq3S hz₁H hz₂H hq3H
        (mem_convexHull_tri_of_orient_pos hsq3 (by rw [orient_cycle, orient_cycle]; exact h2q3.le)
          (by rw [orient_swap_bc]; linarith [hhc123.2]) hpos.le)

set_option maxHeartbeats 1200000 in
/-- Makai–Turán theorem (1935) / Bonnice (1974): any 9 points in general position contain a convex 5-gon. -/
lemma happy_ending_5 (S : Finset Plane) (hcard : S.card = 9) (hG : GeneralPosition S) :
    ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
  classical
  obtain ⟨H₁, hH₁S, hH₁hull, hH₁conv⟩ := exists_min_hull S
  have hH₁3 : 3 ≤ H₁.card := card_hull_ge_three hG (by omega) hH₁S hH₁hull
  by_cases hH₁5 : 5 ≤ H₁.card
  · obtain ⟨T, hTH, hT5⟩ := Finset.exists_subset_card_eq hH₁5
    exact ⟨T, hTH.trans hH₁S, hT5, convexPosition_subset hTH hH₁conv⟩
  let I₁ := S \ H₁
  have hI₁S : I₁ ⊆ S := Finset.sdiff_subset
  have hI₁card : 5 ≤ I₁.card := by rw [Finset.card_sdiff_of_subset hH₁S]; omega
  have hGI₁ : GeneralPosition I₁ := fun T hT => hG T (hT.trans hI₁S)
  obtain ⟨H₂, hH₂I₁, hH₂hull, hH₂conv⟩ := exists_min_hull I₁
  have hH₂3 : 3 ≤ H₂.card := card_hull_ge_three hGI₁ (by omega) hH₂I₁ hH₂hull
  by_cases hH₂5 : 5 ≤ H₂.card
  · obtain ⟨T, hTH, hT5⟩ := Finset.exists_subset_card_eq hH₂5
    exact ⟨T, hTH.trans (hH₂I₁.trans hI₁S), hT5, convexPosition_subset hTH hH₂conv⟩
  have hH₂S : H₂ ⊆ S := hH₂I₁.trans hI₁S
  have hH₂disj : ∀ x ∈ H₂, x ∉ H₁ := fun x hx => (Finset.mem_sdiff.mp (hH₂I₁ hx)).2
  let I₂ := I₁ \ H₂
  have hI₂I₁ : I₂ ⊆ I₁ := Finset.sdiff_subset
  have hI₂S : I₂ ⊆ S := hI₂I₁.trans hI₁S
  have hI₂disjH₁ : ∀ x ∈ I₂, x ∉ H₁ := fun x hx => (Finset.mem_sdiff.mp (hI₂I₁ hx)).2
  have hI₂disjH₂ : ∀ x ∈ I₂, x ∉ H₂ := fun x hx => (Finset.mem_sdiff.mp hx).2
  -- Case 1: H₁.card = 4 → I₁.card = 5, H₂.card ∈ {3, 4}, I₂.card ≥ 1 → case_431!
  by_cases hH₁4 : H₁.card = 4
  · have hI₂pos : 0 < I₂.card := by rw [Finset.card_sdiff_of_subset hH₂I₁, Finset.card_sdiff_of_subset hH₁S]; omega
    obtain ⟨z, hzI₂⟩ := Finset.card_pos.mp hI₂pos
    have hzH₂hull : z ∈ convexHull ℝ (H₂ : Set Plane) := by
      rw [hH₂hull]; exact subset_convexHull ℝ _ (hI₂I₁ hzI₂)
    by_cases hH₂3' : H₂.card = 3
    · obtain ⟨a, b, c, hab, hac, hbc, hH₂eq⟩ := Finset.card_eq_three.mp hH₂3'
      have haS : a ∈ S := hH₂S (by rw [hH₂eq]; simp)
      have hbS : b ∈ S := hH₂S (by rw [hH₂eq]; simp)
      have hcS : c ∈ S := hH₂S (by rw [hH₂eq]; simp)
      have hne := orient_ne_zero_of_gp hG haS hbS hcS hab hac hbc
      have hza : z ≠ a := fun e => hI₂disjH₂ z hzI₂ (by rw [e, hH₂eq]; simp)
      have hzb : z ≠ b := fun e => hI₂disjH₂ z hzI₂ (by rw [e, hH₂eq]; simp)
      have hzc : z ≠ c := fun e => hI₂disjH₂ z hzI₂ (by rw [e, hH₂eq]; simp)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact case_431 hG hH₁S hH₁hull hH₁conv (by omega) haS hcS hbS (hI₂S hzI₂)
          (hH₂disj a (by rw [hH₂eq]; simp)) (hH₂disj c (by rw [hH₂eq]; simp)) (hH₂disj b (by rw [hH₂eq]; simp))
          (hI₂disjH₁ z hzI₂) hac hab hbc.symm hza hzc hzb (by rw [orient_swap_bc]; linarith)
          (by rw [hH₂eq] at hzH₂hull; convert hzH₂hull using 2; ext x; simp; tauto)
      · exact case_431 hG hH₁S hH₁hull hH₁conv (by omega) haS hbS hcS (hI₂S hzI₂)
          (hH₂disj a (by rw [hH₂eq]; simp)) (hH₂disj b (by rw [hH₂eq]; simp)) (hH₂disj c (by rw [hH₂eq]; simp))
          (hI₂disjH₁ z hzI₂) hab hac hbc hza hzb hzc hpos
          (by rw [hH₂eq] at hzH₂hull; simpa using hzH₂hull)
    · have hH₂4 : H₂.card = 4 := by omega
      obtain ⟨q0, q1, q2, q3, hQeq, h01, h02, h03, h12, h13, h23, h012, h123, h230, h301, h013, h023⟩ :=
        ordered_quad hG hH₂S hH₂4 hH₂conv
      have hzQ : z ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane) := by
        rw [hQeq] at hzH₂hull; simpa using hzH₂hull
      rcases quad_tri_cover_02 h012 h123 h230 h301 h013 h023 hzQ with ht1 | ht2
      · exact case_431 hG hH₁S hH₁hull hH₁conv (by omega)
          (hH₂S (by rw [hQeq]; simp)) (hH₂S (by rw [hQeq]; simp)) (hH₂S (by rw [hQeq]; simp)) (hI₂S hzI₂)
          (hH₂disj q0 (by rw [hQeq]; simp)) (hH₂disj q1 (by rw [hQeq]; simp)) (hH₂disj q2 (by rw [hQeq]; simp))
          (hI₂disjH₁ z hzI₂) h01 h02 h12
          (fun e => hI₂disjH₂ z hzI₂ (by rw [e, hQeq]; simp))
          (fun e => hI₂disjH₂ z hzI₂ (by rw [e, hQeq]; simp))
          (fun e => hI₂disjH₂ z hzI₂ (by rw [e, hQeq]; simp)) h012 ht1
      · exact case_431 hG hH₁S hH₁hull hH₁conv (by omega)
          (hH₂S (by rw [hQeq]; simp)) (hH₂S (by rw [hQeq]; simp)) (hH₂S (by rw [hQeq]; simp)) (hI₂S hzI₂)
          (hH₂disj q0 (by rw [hQeq]; simp)) (hH₂disj q2 (by rw [hQeq]; simp)) (hH₂disj q3 (by rw [hQeq]; simp))
          (hI₂disjH₁ z hzI₂) h02 h03 h23
          (fun e => hI₂disjH₂ z hzI₂ (by rw [e, hQeq]; simp))
          (fun e => hI₂disjH₂ z hzI₂ (by rw [e, hQeq]; simp))
          (fun e => hI₂disjH₂ z hzI₂ (by rw [e, hQeq]; simp)) h023 ht2
  -- Case 2: H₁.card = 3 → I₁.card = 6, H₂.card ∈ {3, 4}, I₂.card ≥ 2!
  have hH₁3' : H₁.card = 3 := by omega
  have hI₂2 : 2 ≤ I₂.card := by rw [Finset.card_sdiff_of_subset hH₂I₁, Finset.card_sdiff_of_subset hH₁S]; omega
  obtain ⟨Z, hZI₂, hZ2⟩ := Finset.exists_subset_card_eq hI₂2
  obtain ⟨z₁, z₂, hz12, rfl⟩ := Finset.card_eq_two.mp hZ2
  have hz₁I₂ : z₁ ∈ I₂ := hZI₂ (Finset.mem_insert_self z₁ {z₂})
  have hz₂I₂ : z₂ ∈ I₂ := hZI₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
  have hz₁H₂hull : z₁ ∈ convexHull ℝ (H₂ : Set Plane) := by rw [hH₂hull]; exact subset_convexHull ℝ _ (hI₂I₁ hz₁I₂)
  have hz₂H₂hull : z₂ ∈ convexHull ℝ (H₂ : Set Plane) := by rw [hH₂hull]; exact subset_convexHull ℝ _ (hI₂I₁ hz₂I₂)
  by_cases hH₂3' : H₂.card = 3
  · obtain ⟨a, b, c, hab, hac, hbc, hH₂eq⟩ := Finset.card_eq_three.mp hH₂3'
    have haS : a ∈ S := hH₂S (by rw [hH₂eq]; simp)
    have hbS : b ∈ S := hH₂S (by rw [hH₂eq]; simp)
    have hcS : c ∈ S := hH₂S (by rw [hH₂eq]; simp)
    have hne := orient_ne_zero_of_gp hG haS hbS hcS hab hac hbc
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact case_332 hG hH₁S hH₁hull hH₁conv hH₁3' haS hcS hbS (hI₂S hz₁I₂) (hI₂S hz₂I₂)
        (hH₂disj a (by rw [hH₂eq]; simp)) (hH₂disj c (by rw [hH₂eq]; simp)) (hH₂disj b (by rw [hH₂eq]; simp))
        (hI₂disjH₁ z₁ hz₁I₂) (hI₂disjH₁ z₂ hz₂I₂) hac hab hbc.symm hz12
        (fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hH₂eq]; simp))
        (by rw [orient_swap_bc]; linarith)
        (by rw [hH₂eq] at hz₁H₂hull; convert hz₁H₂hull using 2; ext x; simp; tauto)
        (by rw [hH₂eq] at hz₂H₂hull; convert hz₂H₂hull using 2; ext x; simp; tauto)
    · exact case_332 hG hH₁S hH₁hull hH₁conv hH₁3' haS hbS hcS (hI₂S hz₁I₂) (hI₂S hz₂I₂)
        (hH₂disj a (by rw [hH₂eq]; simp)) (hH₂disj b (by rw [hH₂eq]; simp)) (hH₂disj c (by rw [hH₂eq]; simp))
        (hI₂disjH₁ z₁ hz₁I₂) (hI₂disjH₁ z₂ hz₂I₂) hab hac hbc hz12
        (fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hH₂eq]; simp))
        (fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hH₂eq]; simp))
        hpos (by rw [hH₂eq] at hz₁H₂hull; simpa using hz₁H₂hull)
        (by rw [hH₂eq] at hz₂H₂hull; simpa using hz₂H₂hull)
  · -- Case (3, 4, 2)!
    have hH₂4 : H₂.card = 4 := by omega
    obtain ⟨q0, q1, q2, q3, hQeq, h01, h02, h03, h12, h13, h23, h012, h123, h230, h301, h013, h023⟩ :=
      ordered_quad hG hH₂S hH₂4 hH₂conv
    have hq0S : q0 ∈ S := hH₂S (by rw [hQeq]; simp)
    have hq1S : q1 ∈ S := hH₂S (by rw [hQeq]; simp)
    have hq2S : q2 ∈ S := hH₂S (by rw [hQeq]; simp)
    have hq3S : q3 ∈ S := hH₂S (by rw [hQeq]; simp)
    have hq0H : q0 ∉ H₁ := hH₂disj q0 (by rw [hQeq]; simp)
    have hq1H : q1 ∉ H₁ := hH₂disj q1 (by rw [hQeq]; simp)
    have hq2H : q2 ∉ H₁ := hH₂disj q2 (by rw [hQeq]; simp)
    have hq3H : q3 ∉ H₁ := hH₂disj q3 (by rw [hQeq]; simp)
    have hz₁0 : z₁ ≠ q0 := fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hQeq]; simp)
    have hz₁1 : z₁ ≠ q1 := fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hQeq]; simp)
    have hz₁2 : z₁ ≠ q2 := fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hQeq]; simp)
    have hz₁3 : z₁ ≠ q3 := fun e => hI₂disjH₂ z₁ hz₁I₂ (by rw [e, hQeq]; simp)
    have hz₂0 : z₂ ≠ q0 := fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hQeq]; simp)
    have hz₂1 : z₂ ≠ q1 := fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hQeq]; simp)
    have hz₂2 : z₂ ≠ q2 := fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hQeq]; simp)
    have hz₂3 : z₂ ≠ q3 := fun e => hI₂disjH₂ z₂ hz₂I₂ (by rw [e, hQeq]; simp)
    have hz₁Q : z₁ ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane) := by rw [hQeq] at hz₁H₂hull; simpa using hz₁H₂hull
    have hz₂Q : z₂ ∈ convexHull ℝ ({q0, q1, q2, q3} : Set Plane) := by rw [hQeq] at hz₂H₂hull; simpa using hz₂H₂hull
    -- Check if line z₁ z₂ splits H₂ as (3, 1) -> 3 vertices of H₂ + {z₁, z₂} is a convex 5-gon!
    let H₂pos := H₂.filter (fun q => 0 < orient z₁ z₂ q)
    let H₂neg := H₂.filter (fun q => orient z₁ z₂ q < 0)
    have hmk31 : ∀ (a b c : Plane), a ∈ H₂ → b ∈ H₂ → c ∈ H₂ → a ≠ b → a ≠ c → b ≠ c →
        ((0 < orient z₁ z₂ a ∧ 0 < orient z₁ z₂ b ∧ 0 < orient z₁ z₂ c) ∨
         (orient z₁ z₂ a < 0 ∧ orient z₁ z₂ b < 0 ∧ orient z₁ z₂ c < 0)) →
        ∃ T ⊆ S, T.card = 5 ∧ ConvexPosition T := by
      intro a b c ha hb hc hab hac hbc hsign
      have ha1 : a ≠ z₁ := fun e => hI₂disjH₂ z₁ hz₁I₂ (e ▸ ha)
      have ha2 : a ≠ z₂ := fun e => hI₂disjH₂ z₂ hz₂I₂ (e ▸ ha)
      have hb1 : b ≠ z₁ := fun e => hI₂disjH₂ z₁ hz₁I₂ (e ▸ hb)
      have hb2 : b ≠ z₂ := fun e => hI₂disjH₂ z₂ hz₂I₂ (e ▸ hb)
      have hc1 : c ≠ z₁ := fun e => hI₂disjH₂ z₁ hz₁I₂ (e ▸ hc)
      have hc2 : c ≠ z₂ := fun e => hI₂disjH₂ z₂ hz₂I₂ (e ▸ hc)
      refine ⟨{a, b, c, z₁, z₂}, ?_, ?_, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hH₂S ha
        · exact hH₂S hb
        · exact hH₂S hc
        · exact hI₂S hz₁I₂
        · exact hI₂S hz₂I₂
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hz12]
        · simp [hc1, hc2]
        · simp [hbc, hb1, hb2]
        · simp [hab, hac, ha1, ha2]
      · intro p hp hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact mem_hull_not_mem_convexHull_erase_S hH₂I₁ hH₂hull hH₂conv ha
            (convexHull_mono (by
              intro x hx; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              refine ⟨hx.1, ?_⟩
              rcases hx.2 with rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hx.1
              · exact hH₂I₁ hb
              · exact hH₂I₁ hc
              · exact hI₂I₁ hz₁I₂
              · exact hI₂I₁ hz₂I₂) hmem)
        · exact mem_hull_not_mem_convexHull_erase_S hH₂I₁ hH₂hull hH₂conv hb
            (convexHull_mono (by
              intro x hx; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              refine ⟨hx.1, ?_⟩
              rcases hx.2 with rfl | rfl | rfl | rfl | rfl
              · exact hH₂I₁ ha
              · exact absurd rfl hx.1
              · exact hH₂I₁ hc
              · exact hI₂I₁ hz₁I₂
              · exact hI₂I₁ hz₂I₂) hmem)
        · exact mem_hull_not_mem_convexHull_erase_S hH₂I₁ hH₂hull hH₂conv hc
            (convexHull_mono (by
              intro x hx; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              refine ⟨hx.1, ?_⟩
              rcases hx.2 with rfl | rfl | rfl | rfl | rfl
              · exact hH₂I₁ ha
              · exact hH₂I₁ hb
              · exact absurd rfl hx.1
              · exact hI₂I₁ hz₁I₂
              · exact hI₂I₁ hz₂I₂) hmem)
        · rcases hsign with ⟨sa, sb, sc⟩ | ⟨sa, sb, sc⟩
          · exact not_mem_convexHull_of_strict_pos hz12 (fun r hr => by
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr.2 with rfl | rfl | rfl | rfl | rfl
              · exact Or.inr sa
              · exact Or.inr sb
              · exact Or.inr sc
              · exact absurd rfl hr.1
              · exact Or.inl rfl) hmem
          · exact not_mem_convexHull_of_strict_neg hz12 (fun r hr => by
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr.2 with rfl | rfl | rfl | rfl | rfl
              · exact Or.inr sa
              · exact Or.inr sb
              · exact Or.inr sc
              · exact absurd rfl hr.1
              · exact Or.inl rfl) hmem
        · rcases hsign with ⟨sa, sb, sc⟩ | ⟨sa, sb, sc⟩
          · exact not_mem_convexHull_of_strict_neg hz12.symm (fun r hr => by
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr.2 with rfl | rfl | rfl | rfl | rfl
              · exact Or.inr (by rw [orient_swap_ab]; linarith)
              · exact Or.inr (by rw [orient_swap_ab]; linarith)
              · exact Or.inr (by rw [orient_swap_ab]; linarith)
              · exact Or.inl rfl
              · exact absurd rfl hr.1) hmem
          · exact not_mem_convexHull_of_strict_pos hz12.symm (fun r hr => by
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr.2 with rfl | rfl | rfl | rfl | rfl
              · exact Or.inr (by rw [orient_swap_ab]; linarith)
              · exact Or.inr (by rw [orient_swap_ab]; linarith)
              · exact Or.inr (by rw [orient_swap_ab]; linarith)
              · exact Or.inl rfl
              · exact absurd rfl hr.1) hmem
    have hdiag_int : ∃ x, x ∈ convexHull ℝ ({q0, q2} : Set Plane) ∧ x ∈ convexHull ℝ ({q1, q3} : Set Plane) := by
      have hD : 0 < orient q0 q1 q2 + orient q0 q2 q3 := by linarith
      set t := orient q0 q1 q2 / (orient q0 q1 q2 + orient q0 q2 q3)
      have ht0 : 0 ≤ t := div_nonneg h012.le hD.le
      have ht1 : t ≤ 1 := (div_le_one hD).mpr (by linarith)
      set x := (1 - t) • q1 + t • q3
      have hx13 : x ∈ convexHull ℝ ({q1, q3} : Set Plane) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (by linarith) ht0 (by linarith)
      have h130 : 0 < orient q1 q3 q0 := by rw [orient_cycle]; exact h013
      have h132 : orient q1 q3 q2 < 0 := by rw [orient_swap_bc]; linarith
      have hD2 : 0 < orient q1 q3 q0 - orient q1 q3 q2 := by linarith
      set s := (-orient q1 q3 q2) / (orient q1 q3 q0 - orient q1 q3 q2)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hD2.le
      have hs1 : s ≤ 1 := (div_le_one hD2).mpr (by linarith)
      have hx_eq : x = (1 - s) • q2 + s • q0 := by
        have hpl : orient q0 q1 q2 + orient q0 q2 q3 = orient q1 q3 q0 - orient q1 q3 q2 := by unfold orient; ring
        apply plane_ext <;>
        · simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [t, s]; rw [← hpl]; field_simp [hD.ne']; unfold orient; ring
      have hx02 : x ∈ convexHull ℝ ({q0, q2} : Set Plane) := by
        rw [hx_eq]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (by linarith) hs0 (by linarith)
      exact ⟨x, hx02, hx13⟩
    have hrot3012 : ({q3, q0, q1, q2} : Set Plane) = {q0, q1, q2, q3} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hrot2301 : ({q2, q3, q0, q1} : Set Plane) = {q0, q1, q2, q3} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hrot1230 : ({q1, q2, q3, q0} : Set Plane) = {q0, q1, q2, q3} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have s0 := orient_ne_zero_of_gp hG (hI₂S hz₁I₂) (hI₂S hz₂I₂) hq0S hz12 hz₁0 hz₂0
    have s1 := orient_ne_zero_of_gp hG (hI₂S hz₁I₂) (hI₂S hz₂I₂) hq1S hz12 hz₁1 hz₂1
    have s2 := orient_ne_zero_of_gp hG (hI₂S hz₁I₂) (hI₂S hz₂I₂) hq2S hz12 hz₁2 hz₂2
    have s3 := orient_ne_zero_of_gp hG (hI₂S hz₁I₂) (hI₂S hz₂I₂) hq3S hz12 hz₁3 hz₂3
    rcases lt_or_gt_of_ne s0 with s0n | s0p <;>
    rcases lt_or_gt_of_ne s1 with s1n | s1p <;>
    rcases lt_or_gt_of_ne s2 with s2n | s2p <;>
    rcases lt_or_gt_of_ne s3 with s3n | s3p
    · exact hmk31 q0 q1 q2 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h01 h02 h12 (Or.inr ⟨s0n, s1n, s2n⟩)
    · exact hmk31 q0 q1 q2 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h01 h02 h12 (Or.inr ⟨s0n, s1n, s2n⟩)
    · exact hmk31 q0 q1 q3 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h01 h03 h13 (Or.inr ⟨s0n, s1n, s3n⟩)
    · exact case_342_split22 hG hH₁S hH₁hull hH₁conv hH₁3' hq3S hq0S hq1S hq2S (hI₂S hz₁I₂) (hI₂S hz₂I₂)
        hq3H hq0H hq1H hq2H (hI₂disjH₁ z₁ hz₁I₂) (hI₂disjH₁ z₂ hz₂I₂)
        h03.symm h13.symm h23.symm h01 h02 h12 hz12 hz₁3 hz₁0 hz₁1 hz₁2 hz₂3 hz₂0 hz₂1 hz₂2
        h301 h012 h123 h230 (by rw [orient_cycle]; exact h230) (by rw [orient_cycle, orient_cycle]; exact h123)
        (by rwa [hrot3012]) (by rwa [hrot3012]) s2p s3p s0n s1n
    · exact hmk31 q0 q2 q3 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h02 h03 h23 (Or.inr ⟨s0n, s2n, s3n⟩)
    · exfalso
      obtain ⟨x, hx02, hx13⟩ := hdiag_int
      have hx_neg : orient z₁ z₂ x ≤ 0 :=
        (convexHull_min (fun p hp => by
          change orient z₁ z₂ p ≤ 0; rcases hp with rfl | rfl; exact s0n.le; exact s2n.le) (convex_orient_nonpos z₁ z₂)) hx02
      have hx_pos : 0 < orient z₁ z₂ x := by
        have hsub : convexHull ℝ ({q1, q3} : Set Plane) ⊆ {p | 0 < orient z₁ z₂ p} := by
          apply convexHull_min
          · intro p hp; change 0 < orient z₁ z₂ p; rcases hp with rfl | rfl; exact s1p; exact s3p
          · intro u hu v hv a b ha hb hab'
            change 0 < orient z₁ z₂ (a • u + b • v); change 0 < orient z₁ z₂ u at hu; change 0 < orient z₁ z₂ v at hv
            rw [orient_affine z₁ z₂ u v hab']
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              rw [hb1]; linarith
            · nlinarith
        exact hsub hx13
      linarith
    · exact case_342_split22 hG hH₁S hH₁hull hH₁conv hH₁3' hq2S hq3S hq0S hq1S (hI₂S hz₁I₂) (hI₂S hz₂I₂)
        hq2H hq3H hq0H hq1H (hI₂disjH₁ z₁ hz₁I₂) (hI₂disjH₁ z₂ hz₂I₂)
        h23 h02.symm h12.symm h03.symm h13.symm h01 hz12 hz₁2 hz₁3 hz₁0 hz₁1 hz₂2 hz₂3 hz₂0 hz₂1
        h230 h301 h012 h123 (by rw [orient_cycle]; exact h123) (by rw [orient_cycle, orient_cycle]; exact h012)
        (by rwa [hrot2301]) (by rwa [hrot2301]) s1p s2p s3n s0n
    · exact hmk31 q1 q2 q3 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h12 h13 h23 (Or.inl ⟨s1p, s2p, s3p⟩)
    · exact hmk31 q1 q2 q3 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h12 h13 h23 (Or.inr ⟨s1n, s2n, s3n⟩)
    · exact case_342_split22 hG hH₁S hH₁hull hH₁conv hH₁3' hq0S hq1S hq2S hq3S (hI₂S hz₁I₂) (hI₂S hz₂I₂)
        hq0H hq1H hq2H hq3H (hI₂disjH₁ z₁ hz₁I₂) (hI₂disjH₁ z₂ hz₂I₂)
        h01 h02 h03 h12 h13 h23 hz12 hz₁0 hz₁1 hz₁2 hz₁3 hz₂0 hz₂1 hz₂2 hz₂3
        h012 h123 h230 h301 h013 h023 hz₁Q hz₂Q s3p s0p s1n s2n
    · exfalso
      obtain ⟨x, hx02, hx13⟩ := hdiag_int
      have hx_neg : orient z₁ z₂ x ≤ 0 :=
        (convexHull_min (fun p hp => by
          change orient z₁ z₂ p ≤ 0; rcases hp with rfl | rfl; exact s1n.le; exact s3n.le) (convex_orient_nonpos z₁ z₂)) hx13
      have hx_pos : 0 < orient z₁ z₂ x := by
        have hsub : convexHull ℝ ({q0, q2} : Set Plane) ⊆ {p | 0 < orient z₁ z₂ p} := by
          apply convexHull_min
          · intro p hp; change 0 < orient z₁ z₂ p; rcases hp with rfl | rfl; exact s0p; exact s2p
          · intro u hu v hv a b ha hb hab'
            change 0 < orient z₁ z₂ (a • u + b • v); change 0 < orient z₁ z₂ u at hu; change 0 < orient z₁ z₂ v at hv
            rw [orient_affine z₁ z₂ u v hab']
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              rw [hb1]; linarith
            · nlinarith
        exact hsub hx02
      linarith
    · exact hmk31 q0 q2 q3 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h02 h03 h23 (Or.inl ⟨s0p, s2p, s3p⟩)
    · exact case_342_split22 hG hH₁S hH₁hull hH₁conv hH₁3' hq1S hq2S hq3S hq0S (hI₂S hz₁I₂) (hI₂S hz₂I₂)
        hq1H hq2H hq3H hq0H (hI₂disjH₁ z₁ hz₁I₂) (hI₂disjH₁ z₂ hz₂I₂)
        h12 h13 h01.symm h23 h02.symm h03.symm hz12 hz₁1 hz₁2 hz₁3 hz₁0 hz₂1 hz₂2 hz₂3 hz₂0
        h123 h230 h301 h012 (by rw [orient_cycle]; exact h012) (by rw [orient_cycle, orient_cycle]; exact h301)
        (by rwa [hrot1230]) (by rwa [hrot1230]) s0p s1p s2n s3n
    · exact hmk31 q0 q1 q3 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h01 h03 h13 (Or.inl ⟨s0p, s1p, s3p⟩)
    · exact hmk31 q0 q1 q2 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h01 h02 h12 (Or.inl ⟨s0p, s1p, s2p⟩)
    · exact hmk31 q0 q1 q2 (by rw [hQeq]; simp) (by rw [hQeq]; simp) (by rw [hQeq]; simp) h01 h02 h12 (Or.inl ⟨s0p, s1p, s2p⟩)

end OMA.HappyEnding45

theorem OMA.solution : OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1.H1 := by
  intro N hN S hcard hG
  rcases hN with rfl | rfl
  · norm_num at hcard
    exact OMA.HappyEnding45.happy_ending_4 S hcard hG
  · norm_num at hcard
    exact OMA.HappyEnding45.happy_ending_5 S hcard hG
